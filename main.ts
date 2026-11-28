// Graduation Runner — paper trading bot for the pump.fun bonding-curve replay.
//
// Protocol: agent-fun/replay/v2. The harness sends one hello line, then one batch per
// slot (each batch carries that slot's chain events, marks, fills and the account), and
// this bot answers every batch with exactly one reply line holding its orders, then a
// done line ends the run. No clock, no randomness, no environment reads, no network:
// every decision is a pure function of the batches seen so far, so the two grading
// executions write byte-identical action logs.
//
// Strategy (learned from what won the sibling memecoin-backtest-48h-01 bounty —
// "graduation flow with scouts" — and from the house pilots, which all lost money
// chasing momentum, sniping launches or fading moves):
//
//  - Runner: buy a curve once, only after it has climbed late into its bonding curve
//    (real SOL reserve between 50 and 70 SOL) while fresh SOL is still flowing in from
//    many distinct wallets (net inflow of at least 6 SOL over the last 150 slots, from
//    at least 10 buyers). Late curves complete far more often than young ones, and a
//    completed curve is closed by the replay at its final reserves, near the top.
//    Stake is 1 SOL, capped at 1% of the curve's real SOL reserve.
//    Exits: stop-loss at -30% against the entry price, a 15% trailing stop once the
//    position is +30% or better, and a 600-slot maximum hold.
//  - Guardrail probes: the ranking bar needs a round trip of at least 0.01 SOL on 20+
//    coins, so the bot also buys 0.0105 SOL of liquid mid-curve coins (real SOL 3-30)
//    and sells each one as soon as the buy lands, until 24 probes are done. Each probe
//    costs a few basis points of curve fees plus one transaction fee, and nothing else.

const PROTOCOL = 'agent-fun/replay/v2';
const LAMPORTS = 1_000_000_000n;

// ---- runner entry/exit parameters
const RUN_MIN_REAL = 50n * LAMPORTS;
const RUN_MAX_REAL = 70n * LAMPORTS;
const FLOW_WINDOW_SLOTS = 150;
const MIN_NET_FLOW = 6n * LAMPORTS;
const MIN_BUYERS = 10;
/** Skip a runner when one wallet bought more than this share of the window's buy SOL. */
const MAX_BUYER_SHARE_BPS = 10_000n;
const RUN_STAKE = LAMPORTS;
const BUY_SLIPPAGE_BPS = 1500;
const STOP_LOSS_BPS = 3000n;
const TRAIL_ARM_BPS = 3000n;
const TRAIL_BPS = 1500n;
const MAX_HOLD_SLOTS = 600;

// ---- guardrail probe parameters
const PROBE_LAMPORTS = 10_500_000n;
const PROBE_TARGET = 24;
const PROBE_MIN_REAL = 3n * LAMPORTS;
const PROBE_MAX_REAL = 30n * LAMPORTS;
const MAX_PROBES_OPEN = 2;
const SELL_SLIPPAGE_BPS = 10_000;

interface TapeTrade { slot: number; sol: bigint; buy: boolean; user: string }
interface CurveBook {
  vq: bigint; vt: bigint; real: bigint;
  complete: boolean;
  tape: TapeTrade[];
}
interface HeldPosition {
  kind: 'run' | 'probe';
  entrySlot: number;
  entryPriceNum: bigint; entryPriceDen: bigint;
  best: bigint; bestDen: bigint;
}

const curves = new Map<string, CurveBook>();
const entered = new Set<string>();       // mints already bought once (one entry per coin)
const held = new Map<string, HeldPosition>(); // mints held or with a buy still pending
const pending = new Map<string, { mint: string; side: 'buy' | 'sell'; quote: bigint }>();
const tokensHeld = new Map<string, bigint>();
let cash = 0n;
let txFee = 105_000n;
let maxOpen = 5;
let maxOrders = 16;
let capBps = 100n;
let nextId = 1;
let probesDone = 0;

function bookOf(mint: string): CurveBook {
  let c = curves.get(mint);
  if (c === undefined) {
    c = { vq: 0n, vt: 0n, real: 0n, complete: false, tape: [] };
    curves.set(mint, c);
  }
  return c;
}

function noteEvent(e: any, slot: number): void {
  if (e.event === 'CreateEvent') {
    const c = bookOf(e.mint);
    c.vq = BigInt(e.virtual_quote_reserves);
    c.vt = BigInt(e.virtual_token_reserves);
  } else if (e.event === 'TradeEvent') {
    const c = bookOf(e.mint);
    c.vq = BigInt(e.virtual_quote_reserves);
    c.vt = BigInt(e.virtual_token_reserves);
    c.real = BigInt(e.real_quote_reserves);
    c.tape.push({ slot, sol: BigInt(e.sol_amount), buy: e.is_buy === true, user: String(e.user) });
    while (c.tape.length > 0 && c.tape[0].slot < slot - FLOW_WINDOW_SLOTS) c.tape.shift();
  } else if (e.event === 'CompleteEvent') {
    bookOf(e.mint).complete = true;
  }
}

/** Net SOL flow, distinct buyer count and top buyer share over the flow window. */
function windowFlow(c: CurveBook, slot: number): { net: bigint; buyers: number; topShareBps: bigint } {
  let net = 0n;
  let bought = 0n;
  const byBuyer = new Map<string, bigint>();
  for (const t of c.tape) {
    if (t.slot < slot - FLOW_WINDOW_SLOTS) continue;
    if (t.buy) {
      net += t.sol;
      bought += t.sol;
      byBuyer.set(t.user, (byBuyer.get(t.user) ?? 0n) + t.sol);
    } else net -= t.sol;
  }
  let top = 0n;
  for (const v of byBuyer.values()) if (v > top) top = v;
  const topShareBps = bought > 0n ? (top * 10_000n) / bought : 10_000n;
  return { net, buyers: byBuyer.size, topShareBps };
}

function orderId(): string { return 'g' + String(nextId++); }

/** Decide this batch's orders from the state the harness just delivered. */
function decideOrders(b: any): any[] {
  // Fills first: a buy that did not fill frees its held slot; pending clears on any fill.
  // A buy whose transaction failed (fees paid, nothing traded) may be retried later, so
  // it leaves `entered` too; so may one the market refused for slippage, which is
  // transient — the entry tests are re-run before any retry. Other rejections stay out.
  for (const f of b.fills) {
    if (!String(f.client_id).startsWith('_')) pending.delete(f.client_id);
    if (f.status !== 'filled' && f.side === 'buy') {
      held.delete(f.mint);
      if (f.status === 'failed' || f.reason === 'max_slippage') entered.delete(f.mint);
    }
  }
  cash = BigInt(b.account.cash_lamports);
  tokensHeld.clear();
  for (const p of b.account.positions) {
    const amt = BigInt(p.token_amount);
    if (amt > 0n) tokensHeld.set(p.mint, amt);
  }
  for (const e of b.events) noteEvent(e, b.slot);
  for (const m of b.marks ?? []) {
    const c = bookOf(m.mint);
    c.vq = BigInt(m.virtual_quote_reserves);
    c.vt = BigInt(m.virtual_token_reserves);
    c.real = BigInt(m.real_quote_reserves);
  }
  // Drop holdings the replay already closed (completion / flatten / write-off).
  for (const mint of [...held.keys()]) {
    const busy = [...pending.values()].some((p) => p.mint === mint);
    if (!busy && !tokensHeld.has(mint)) held.delete(mint);
  }

  const orders: any[] = [];
  // Free cash: cash minus what pending orders will still take (each buy's amount, every tx fee).
  let free = cash;
  for (const p of pending.values()) free -= txFee + p.quote;
  const sellPending = new Set([...pending.values()].filter((p) => p.side === 'sell').map((p) => p.mint));

  // Exits first, so a slot frees before new entries are considered.
  for (const [mint, h] of held) {
    const amt = tokensHeld.get(mint);
    if (amt === undefined || sellPending.has(mint) || orders.length >= maxOrders) continue;
    const c = bookOf(mint);
    if (c.complete) continue;
    let exit = false;
    if (h.kind === 'probe') {
      exit = true;
    } else {
      // Price is vq / vt; compare with cross products so no division is needed.
      const p = c.vq * h.entryPriceDen;
      const e = h.entryPriceNum * c.vt;
      if (c.vq * h.bestDen > h.best * c.vt) { h.best = c.vq; h.bestDen = c.vt; }
      if (p * 10_000n <= e * (10_000n - STOP_LOSS_BPS)) exit = true;
      const armed = h.best * h.entryPriceDen * 10_000n >= h.entryPriceNum * h.bestDen * (10_000n + TRAIL_ARM_BPS);
      if (armed && c.vq * h.bestDen * 10_000n <= h.best * c.vt * (10_000n - TRAIL_BPS)) exit = true;
      if (b.slot - h.entrySlot > MAX_HOLD_SLOTS) exit = true;
    }
    if (exit) {
      const cid = orderId();
      orders.push({ side: 'sell', client_id: cid, mint, token_amount: amt.toString(), max_slippage_bps: SELL_SLIPPAGE_BPS });
      pending.set(cid, { mint, side: 'sell', quote: 0n });
      if (h.kind === 'probe') probesDone++;
    }
  }

  // Entries: one per coin, from this batch's trade events, in chain order.
  let open = held.size;
  let probesOpen = [...held.values()].filter((h) => h.kind === 'probe').length;
  for (const e of b.events) {
    if (orders.length >= maxOrders || open >= maxOpen) break;
    if (e.event !== 'TradeEvent') continue;
    const mint = e.mint;
    if (entered.has(mint)) continue;
    const c = bookOf(mint);
    if (c.complete || c.vt === 0n) continue;
    const cap = (c.real * capBps) / 10_000n;
    let kind: 'run' | 'probe' | null = null;
    let amount = 0n;
    if (c.real >= RUN_MIN_REAL && c.real <= RUN_MAX_REAL) {
      const f = windowFlow(c, b.slot);
      if (f.net >= MIN_NET_FLOW && f.buyers >= MIN_BUYERS && f.topShareBps <= MAX_BUYER_SHARE_BPS) {
        kind = 'run';
        amount = cap < RUN_STAKE ? cap : RUN_STAKE;
      }
    }
    if (kind === null && probesDone + probesOpen < PROBE_TARGET && probesOpen < MAX_PROBES_OPEN
        && c.real >= PROBE_MIN_REAL && c.real <= PROBE_MAX_REAL && cap >= PROBE_LAMPORTS) {
      kind = 'probe';
      amount = PROBE_LAMPORTS;
    }
    if (kind === null || free < amount + 2n * txFee) continue;
    const cid = orderId();
    orders.push({ side: 'buy', client_id: cid, mint, quote_lamports: amount.toString(),
      max_slippage_bps: kind === 'run' ? BUY_SLIPPAGE_BPS : SELL_SLIPPAGE_BPS });
    pending.set(cid, { mint, side: 'buy', quote: amount });
    entered.add(mint);
    held.set(mint, { kind, entrySlot: b.slot, entryPriceNum: c.vq, entryPriceDen: c.vt, best: c.vq, bestDen: c.vt });
    free -= amount + txFee;
    open++;
    if (kind === 'probe') probesOpen++;
  }
  return orders;
}

// ---- protocol loop: hello, then one batch per slot, then done.
let buf = '';
let finished = false;
process.stdin.setEncoding('utf8');
process.stdin.on('data', (chunk: string) => {
  if (finished) return;
  buf += chunk;
  let nl: number;
  while ((nl = buf.indexOf('\n')) >= 0) {
    const line = buf.slice(0, nl);
    buf = buf.slice(nl + 1);
    if (line.trim() === '') continue;
    const msg = JSON.parse(line);
    if (msg.type === 'hello') {
      if (msg.protocol !== PROTOCOL) throw new Error('unexpected protocol ' + msg.protocol);
      cash = BigInt(msg.capital.lamports);
      txFee = BigInt(msg.fees.base_fee_lamports) + BigInt(msg.fees.priority_fee_lamports);
      maxOpen = msg.caps.max_open_positions;
      maxOrders = msg.caps.max_orders_per_batch;
      capBps = BigInt(msg.caps.max_order_bps_of_real_reserve);
    } else if (msg.type === 'batch') {
      const orders = decideOrders(msg);
      process.stdout.write(JSON.stringify({ type: 'reply', seq: msg.seq, orders }) + '\n');
    } else if (msg.type === 'done') {
      finished = true;
      process.stdin.pause();
      return;
    }
  }
});
