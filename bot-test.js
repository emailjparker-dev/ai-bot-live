const http = require("http");
const https = require("https");
const crypto = require("crypto");
const { URL } = require("url");

const PORT = process.env.PORT || 3004;

// ===== LIVE API SETTINGS =====
// Leave these empty for PAPER mode only.
// To arm live trading later, set these in your environment.
const BINANCE_API_KEY = process.env.BINANCE_API_KEY || "";
const BINANCE_API_SECRET = process.env.BINANCE_API_SECRET || "";
const ENABLE_LIVE_TRADING = String(process.env.ENABLE_LIVE_TRADING || "").toLowerCase() === "true";
const USE_REAL_ORDERS = String(process.env.USE_REAL_ORDERS || "").toLowerCase() === "true";

// ===== CORE =====
let running = true;
let automationEnabled = true;
let liveReady = true;
let riskLocked = false;
let modeIndex = 0;
let executionMode = "PAPER"; // PAPER | LIVE

const ACCOUNT_SIZE = 100;
const RISK_PER_TRADE_PCT = 0.01; // 1%
const MAX_DAILY_LOSS_PCT = 0.03; // 3%
const DAILY_LOSS_LIMIT = -(ACCOUNT_SIZE * MAX_DAILY_LOSS_PCT);
const MAX_LOSING_STREAK = 3;
const MAX_OPEN_TRADES = 1;
const MAX_TRADES_PER_HOUR = 6;
const LOSS_COOLDOWN_MS = 10 * 60 * 1000; // 10 mins
const MAX_TRADE_DURATION_MS = 10 * 60 * 1000; // 10 mins
const HISTORY_LIMIT = 80;
const SCORE_HISTORY_LIMIT = 80;

const MODES = [
"SAFE",
"BALANCED",
"SCALP",
"SWING",
"SNIPER",
"BREAKOUT",
"SHIELD",
"MANUAL",
"AUTO AI",
"TURBO"
];

const SETTINGS = {
SAFE: { scoreNeed: 84, tp: 0.0010, sl: 0.0004, cooldownMs: 8000, minMove: 0.15 },
BALANCED: { scoreNeed: 78, tp: 0.0012, sl: 0.0006, cooldownMs: 6000, minMove: 0.20 },
SCALP: { scoreNeed: 80, tp: 0.0010, sl: 0.0004, cooldownMs: 5000, minMove: 0.18 },
SWING: { scoreNeed: 94, tp: 0.0035, sl: 0.0012, cooldownMs: 18000, minMove: 0.80 },
SNIPER: { scoreNeed: 97, tp: 0.0028, sl: 0.0008, cooldownMs: 22000, minMove: 0.95 },
BREAKOUT: { scoreNeed: 95, tp: 0.0032, sl: 0.0010, cooldownMs: 17000, minMove: 0.85 },
SHIELD: { scoreNeed: 96, tp: 0.0015, sl: 0.0005, cooldownMs: 24000, minMove: 0.90 },
MANUAL: { scoreNeed: 999, tp: 0.0020, sl: 0.0010, cooldownMs: 10000, minMove: 999 },
"AUTO AI": { scoreNeed: 92, tp: 0.0022, sl: 0.0008, cooldownMs: 12000, minMove: 0.55 },
TURBO: { scoreNeed: 88, tp: 0.0013, sl: 0.0006, cooldownMs: 5000, minMove: 0.45 }
};

const SYMBOLS = ["BTCUSDT", "ETHUSDT", "SOLUSDT", "XRPUSDT", "ADAUSDT", "DOGEUSDT"];
const PAIRS = ["BTC", "ETH", "SOL", "XRP", "ADA", "DOGE"];
const PAIR_BIAS = { BTC: 8, ETH: 7, SOL: 6, XRP: 4, ADA: 3, DOGE: 2 };
const RADAR_ANGLES = { BTC: 330, ETH: 145, SOL: 45, XRP: 0, ADA: 210, DOGE: 285 };

const state = {
signalCount: 0,
openTrades: [],
closedTrades: [],
realizedPnL: 0,
dailyPnL: 0,
wins: 0,
losses: 0,
losingStreak: 0,
trend: "NEUTRAL",
lastTrendUpdate: 0,
lastLossTime: 0,
tradesThisHour: [],
pausedUntil: 0,
marketState: "WAIT",
regime: "NEUTRAL",
radarAngle: 0,
lastTradeTime: 0,
bestTrade: 0,
worstTrade: 0,
totalDurationMs: 0,
latestPrices: { BTC: 0, ETH: 0, SOL: 0, XRP: 0, ADA: 0, DOGE: 0 },
latestPct: { BTC: 0, ETH: 0, SOL: 0, XRP: 0, ADA: 0, DOGE: 0 },
history: { BTC: [], ETH: [], SOL: [], XRP: [], ADA: [], DOGE: [] },
priceSeries: { BTC: [], ETH: [], SOL: [], XRP: [], ADA: [], DOGE: [] },
scoreSeries: { BTC: [], ETH: [], SOL: [], XRP: [], ADA: [], DOGE: [] },
pairStats: {
BTC: { wins: 0, losses: 0, pnl: 0 },
ETH: { wins: 0, losses: 0, pnl: 0 },
SOL: { wins: 0, losses: 0, pnl: 0 },
XRP: { wins: 0, losses: 0, pnl: 0 },
ADA: { wins: 0, losses: 0, pnl: 0 },
DOGE: { wins: 0, losses: 0, pnl: 0 }
},
alerts: [],
feed: []
};

// ===== HELPERS =====
function currentMode() { return MODES[modeIndex]; }
function currentSettings() { return SETTINGS[currentMode()]; }
function avg(arr) { return arr.length ? arr.reduce((a, b) => a + b, 0) / arr.length : 0; }
function clamp(n, min, max) { return Math.max(min, Math.min(max, n)); }

function addFeed(text, type = "hold") {
state.feed.unshift({ time: new Date().toLocaleTimeString(), text, type });
if (state.feed.length > 60) state.feed.pop();
}

function addAlert(text) {
state.alerts.unshift({ time: new Date().toLocaleTimeString(), text });
if (state.alerts.length > 20) state.alerts.pop();
}

function calcWinRate() {
const total = state.wins + state.losses;
return total ? Math.round((state.wins / total) * 100) : 0;
}

function calcAvgWin() {
const wins = state.closedTrades.filter(t => t.pnl >= 0).map(t => t.pnl);
return wins.length ? avg(wins) : 0;
}

function calcAvgLoss() {
const losses = state.closedTrades.filter(t => t.pnl < 0).map(t => Math.abs(t.pnl));
return losses.length ? avg(losses) : 0;
}

function calcExpectancy() {
const total = state.wins + state.losses;
if (!total) return 0;
const wr = state.wins / total;
const lr = state.losses / total;
return (wr * calcAvgWin()) - (lr * calcAvgLoss());
}

function calcAvgDurationSec() {
const total = state.wins + state.losses;
return total ? Math.round(state.totalDurationMs / total / 1000) : 0;
}

function bestPairName() {
let best = "--";
let bestVal = -Infinity;
for (const pair of PAIRS) {
const pnl = state.pairStats[pair].pnl;
if (pnl > bestVal) {
bestVal = pnl;
best = pair;
}
}
return best;
}

function worstPairName() {
let worst = "--";
let worstVal = Infinity;
for (const pair of PAIRS) {
const pnl = state.pairStats[pair].pnl;
if (pnl < worstVal) {
worstVal = pnl;
worst = pair;
}
}
return worst;
}

function pairWinRate(pair) {
const s = state.pairStats[pair];
const total = s.wins + s.losses;
return total ? Math.round((s.wins / total) * 100) : 0;
}

function pairDominance(pair) {
return state.scoreSeries[pair].length ? Math.round(avg(state.scoreSeries[pair].slice(-12))) : 0;
}

function getHourUtc() {
return new Date().getUTCHours();
}

function sessionQuality() {
const h = getHourUtc();
if ((h >= 12 && h <= 16) || (h >= 18 && h <= 21)) return "HIGH";
if ((h >= 8 && h < 12) || (h > 21 && h <= 23)) return "MEDIUM";
return "LOW";
}

function sessionScoreBoost() {
const q = sessionQuality();
if (q === "HIGH") return 10;
if (q === "MEDIUM") return 4;
return -8;
}

function detectRegime() {
const allPcts = PAIRS.map(p => state.latestPct[p]).filter(v => typeof v === "number");
if (!allPcts.length) return "NEUTRAL";
const absAvg = avg(allPcts.map(v => Math.abs(v)));
const directional = avg(allPcts);
if (absAvg < 0.45) return "QUIET";
if (absAvg > 1.25 && Math.abs(directional) < 0.18) return "VOLATILE";
if (directional > 0.28) return "TRENDING UP";
if (directional < -0.28) return "TRENDING DOWN";
return "MIXED";
}

function updateRiskLock() {
const wasLocked = riskLocked;
if (state.dailyPnL <= DAILY_LOSS_LIMIT) riskLocked = true;
if (state.losingStreak >= MAX_LOSING_STREAK) riskLocked = true;
if (!wasLocked && riskLocked) addAlert("Risk lock triggered");
}

function autoAiModeAdjust() {
if (currentMode() !== "AUTO AI") return;
const regime = detectRegime();
state.regime = regime;
if (regime === "QUIET") state.marketState = "NO-TRADE";
else if (regime === "TRENDING UP" || regime === "TRENDING DOWN") state.marketState = "TREND READY";
else if (regime === "VOLATILE") state.marketState = "BREAKOUT READY";
else state.marketState = "SCANNING";
}

function getTrend(prices) {
if (!prices || prices.length < 20) return "NEUTRAL";
const shortAvg = prices.slice(-5).reduce((a, b) => a + b, 0) / 5;
const longAvg = prices.slice(-20).reduce((a, b) => a + b, 0) / 20;
if (shortAvg > longAvg) return "UP";
if (shortAvg < longAvg) return "DOWN";
return "NEUTRAL";
}

function getPaperBalance() {
return Math.max(5, ACCOUNT_SIZE + state.realizedPnL);
}

function getDynamicPaperQty(price, stopLossPct) {
if (!price || !stopLossPct || stopLossPct <= 0) return 1;
const balance = getPaperBalance();
const riskAmount = balance * RISK_PER_TRADE_PCT;
const riskPerUnit = price * stopLossPct;
const qty = riskAmount / riskPerUnit;
return Math.max(0.0001, Number(qty.toFixed(6)));
}

function canOpenTrade() {
const now = Date.now();
const cfg = currentSettings();

state.tradesThisHour = state.tradesThisHour.filter(t => now - t < 60 * 60 * 1000);

if (!running) return false;
if (!automationEnabled) return false;
if (riskLocked) return false;
if (state.pausedUntil && now < state.pausedUntil) return false;
if (state.openTrades.length >= MAX_OPEN_TRADES) return false;
if (state.losingStreak >= MAX_LOSING_STREAK) return false;
if (state.dailyPnL <= DAILY_LOSS_LIMIT) return false;
if ((now - state.lastTradeTime) < cfg.cooldownMs) return false;
if ((now - state.lastLossTime) < LOSS_COOLDOWN_MS) return false;
if (state.tradesThisHour.length >= MAX_TRADES_PER_HOUR) return false;
if (!liveReady && currentMode() !== "MANUAL") return false;

return true;
}

// ===== LIVE BINANCE =====
function signQuery(query) {
return crypto.createHmac("sha256", BINANCE_API_SECRET).update(query).digest("hex");
}

function httpsRequest(method, urlString, headers = {}, body = "") {
return new Promise((resolve, reject) => {
const urlObj = new URL(urlString);
const req = https.request({
method,
hostname: urlObj.hostname,
path: urlObj.pathname + urlObj.search,
headers
}, (res) => {
let data = "";
res.on("data", chunk => { data += chunk; });
res.on("end", () => {
try {
const json = data ? JSON.parse(data) : {};
if (res.statusCode >= 200 && res.statusCode < 300) resolve(json);
else reject(new Error(JSON.stringify(json)));
} catch {
reject(new Error(data || "Request failed"));
}
});
});
req.on("error", reject);
if (body) req.write(body);
req.end();
});
}

async function placeLiveOrder(pair, side, price) {
if (!ENABLE_LIVE_TRADING || !BINANCE_API_KEY || !BINANCE_API_SECRET) {
addAlert("LIVE blocked: add API env vars first");
addFeed("LIVE blocked: API not armed", "sell");
return false;
}

const symbol = pair + "USDT";
const quoteOrderQty = "10";
const timestamp = Date.now();
const params = new URLSearchParams({
symbol,
side,
type: "MARKET",
quoteOrderQty,
timestamp: String(timestamp),
recvWindow: "5000"
});

const signature = signQuery(params.toString());
params.append("signature", signature);

const endpoint = USE_REAL_ORDERS
? "https://api.binance.com/api/v3/order"
: "https://api.binance.com/api/v3/order/test";

try {
await httpsRequest("POST", `${endpoint}?${params.toString()}`, {
"X-MBX-APIKEY": BINANCE_API_KEY
});
addAlert(`${USE_REAL_ORDERS ? "LIVE order sent" : "LIVE order validated"}: ${symbol} ${side}`);
addFeed(`${symbol} ${side} ${USE_REAL_ORDERS ? "sent" : "validated"} on Binance`, side === "BUY" ? "buy" : "sell");
return true;
} catch (err) {
addAlert("LIVE order failed");
addFeed(String(err.message || err), "sell");
return false;
}
}

// ===== SIGNAL ENGINE =====
function scoreSignal(pair, pct) {
const hist = state.history[pair];
const series = state.priceSeries[pair];
const trend3 = hist.length >= 3 ? avg(hist.slice(-3)) : pct;
const trend5 = hist.length >= 5 ? avg(hist.slice(-5)) : trend3;
const trend8 = hist.length >= 8 ? avg(hist.slice(-8)) : trend5;
const momentum = hist.length >= 2 ? hist[hist.length - 1] - hist[hist.length - 2] : 0;
const abs = Math.abs(pct);
const cfg = currentSettings();

let score = 34 + (PAIR_BIAS[pair] || 0);
let signal = "HOLD";
let noTrade = false;

if (pct > 0.65 && trend3 > 0.18) signal = "BUY";
if (pct < -0.65 && trend3 < -0.18) signal = "SELL";

if (abs > 0.45) score += 8;
if (abs > 0.75) score += 10;
if (abs > 1.05) score += 12;
if (Math.abs(trend3 - trend5) < 0.08) score += 10;
if (Math.abs(trend5 - trend8) < 0.10) score += 10;
if (Math.abs(trend3) > 0.24 && Math.abs(trend5) > 0.22) score += 10;
if (Math.abs(momentum) > 0.05) score += 8;
score += sessionScoreBoost();

if (currentMode() === "SNIPER" && abs > 1.0) score += 8;
if (currentMode() === "BREAKOUT" && abs > 0.95) score += 8;
if (currentMode() === "TURBO" && abs > 0.70) score += 6;

if (abs < 0.55) score -= 16;
if (Math.abs(trend3) < 0.18 && Math.abs(trend5) < 0.16) score -= 16;
if ((trend3 > 0 && momentum < -0.03) || (trend3 < 0 && momentum > 0.03)) score -= 18;

const directionAgrees =
(pct > 0 && trend3 > 0 && trend5 > 0) ||
(pct < 0 && trend3 < 0 && trend5 < 0);

if (!directionAgrees) noTrade = true;
if (Math.abs(momentum) < 0.035) noTrade = true;
if (Math.abs(pct) < cfg.minMove) noTrade = true;

if (currentMode() === "SWING" && Math.abs(trend5) < 0.22) noTrade = true;
if (currentMode() === "BREAKOUT" && abs < 0.90) noTrade = true;
if (currentMode() === "SHIELD" && abs < 0.85) noTrade = true;
if (currentMode() === "AUTO AI" && state.regime === "QUIET") noTrade = true;
if (currentMode() === "SNIPER" && !(abs > 1.0 && Math.abs(momentum) > 0.05 && Math.abs(trend3) > 0.25)) noTrade = true;

const trendDir = getTrend(series || []);
state.trend = trendDir;
state.lastTrendUpdate = Date.now();

if (trendDir === "NEUTRAL") noTrade = true;
if (trendDir === "UP" && signal === "SELL") noTrade = true;
if (trendDir === "DOWN" && signal === "BUY") noTrade = true;

score = clamp(Math.round(score), 0, 99);

if (!noTrade && directionAgrees && score >= cfg.scoreNeed && Math.abs(momentum) > 0.05) {
// signal stays BUY/SELL
} else {
signal = "HOLD";
}

return { signal, score, trend3, trend5, trend8, momentum, noTrade };
}

// ===== TRADE ENGINE =====
function openTrade(pair, side, price, score) {
if (!canOpenTrade()) return false;
if (!price || price <= 0) return false;
if (side !== "BUY" && side !== "SELL") return false;

const cfg = currentSettings();
const now = Date.now();
const takeProfit = side === "BUY" ? price * (1 + cfg.tp) : price * (1 - cfg.tp);
const stopLoss = side === "BUY" ? price * (1 - cfg.sl) : price * (1 + cfg.sl);
const qty = getDynamicPaperQty(price, cfg.sl);

if (executionMode === "LIVE") {
placeLiveOrder(pair, side, price).catch(() => {});
}

state.openTrades.push({
pair,
side,
entry: price,
takeProfit,
stopLoss,
score,
mode: currentMode(),
qty,
openedAt: now,
executionMode
});

state.signalCount += 1;
state.lastTradeTime = now;
state.tradesThisHour.push(now);
addFeed(`${pair} ${side} opened @ ${price.toFixed(6)} | Score ${score} | ${executionMode}`, side === "BUY" ? "buy" : "sell");
addAlert(`${pair} ${side} signal armed`);
return true;
}

function closeTrade(trade, exitPrice, reason) {
const pnl = trade.side === "BUY"
? (exitPrice - trade.entry) * trade.qty
: (trade.entry - exitPrice) * trade.qty;

state.realizedPnL += pnl;
state.dailyPnL += pnl;
state.totalDurationMs += (Date.now() - trade.openedAt);

if (state.closedTrades.length === 0) {
state.bestTrade = pnl;
state.worstTrade = pnl;
} else {
if (pnl > state.bestTrade) state.bestTrade = pnl;
if (pnl < state.worstTrade) state.worstTrade = pnl;
}

if (pnl >= 0) {
state.wins += 1;
state.pairStats[trade.pair].wins += 1;
state.losingStreak = 0;
} else {
state.losses += 1;
state.pairStats[trade.pair].losses += 1;
state.losingStreak += 1;
state.lastLossTime = Date.now();

if (state.losingStreak >= MAX_LOSING_STREAK) {
riskLocked = true;
state.pausedUntil = Date.now() + LOSS_COOLDOWN_MS;
addAlert("Bot paused after losing streak");
}
}

state.pairStats[trade.pair].pnl += pnl;

state.closedTrades.unshift({
pair: trade.pair,
side: trade.side,
entry: trade.entry,
exit: exitPrice,
pnl,
reason,
durationSec: Math.round((Date.now() - trade.openedAt) / 1000),
score: trade.score,
mode: trade.mode,
executionMode: trade.executionMode
});

if (state.closedTrades.length > 24) state.closedTrades.pop();

addFeed(`${trade.pair} ${trade.side} closed @ ${exitPrice.toFixed(6)} | ${reason} | ${pnl.toFixed(4)} | ${trade.executionMode}`, pnl >= 0 ? "buy" : "sell");
addAlert(`${trade.pair} ${reason} ${pnl.toFixed(4)}`);
updateRiskLock();
}

function manageOpenTrades() {
if (riskLocked && state.pausedUntil && Date.now() > state.pausedUntil) {
riskLocked = false;
state.losingStreak = 0;
addAlert("Bot resumed after cooldown");
}

if (!state.openTrades.length) return;

const remaining = [];

for (const trade of state.openTrades) {
const current = state.latestPrices[trade.pair];
if (!current) {
remaining.push(trade);
continue;
}

if (Date.now() - trade.openedAt > MAX_TRADE_DURATION_MS) {
closeTrade(trade, current, "Time Exit");
continue;
}

if (trade.side === "BUY") {
if (current >= trade.takeProfit) {
closeTrade(trade, current, "Take Profit");
continue;
}
if (current <= trade.stopLoss) {
closeTrade(trade, current, "Stop Loss");
continue;
}
} else {
if (current <= trade.takeProfit) {
closeTrade(trade, current, "Take Profit");
continue;
}
if (current >= trade.stopLoss) {
closeTrade(trade, current, "Stop Loss");
continue;
}
}

remaining.push(trade);
}

state.openTrades = remaining;
}

// ===== MARKET DATA =====
function fetchPrices(callback) {
const symbols = encodeURIComponent(JSON.stringify(SYMBOLS));
const target = `https://api.binance.com/api/v3/ticker/24hr?symbols=${symbols}`;

https.get(target, (apiRes) => {
let data = "";
apiRes.on("data", chunk => { data += chunk; });
apiRes.on("end", () => {
try {
callback(null, JSON.parse(data));
} catch (err) {
callback(err);
}
});
}).on("error", err => callback(err));
}

function refreshMarket() {
fetchPrices((err, data) => {
if (err || !Array.isArray(data)) {
addFeed("Price fetch failed", "sell");
return;
}

const candidates = [];

data.forEach(item => {
const pair = item.symbol.replace("USDT", "");
const pct = parseFloat(item.priceChangePercent);
const price = parseFloat(item.lastPrice);

if (!PAIRS.includes(pair)) return;

state.latestPrices[pair] = price;
state.latestPct[pair] = pct;

state.history[pair].push(pct);
if (state.history[pair].length > 10) state.history[pair].shift();

state.priceSeries[pair].push(price);
if (state.priceSeries[pair].length > HISTORY_LIMIT) state.priceSeries[pair].shift();
});

state.regime = detectRegime();
autoAiModeAdjust();

for (const pair of PAIRS) {
const scored = scoreSignal(pair, state.latestPct[pair] || 0);
state.scoreSeries[pair].push(scored.score);
if (state.scoreSeries[pair].length > SCORE_HISTORY_LIMIT) state.scoreSeries[pair].shift();

if (
running &&
currentMode() !== "MANUAL" &&
automationEnabled &&
scored.signal !== "HOLD" &&
!scored.noTrade
) {
candidates.push({
pair,
signal: scored.signal,
score: scored.score,
price: state.latestPrices[pair]
});
}
}

candidates.sort((a, b) => b.score - a.score);

if (canOpenTrade() && candidates.length) {
openTrade(candidates[0].pair, candidates[0].signal, candidates[0].price, candidates[0].score);
}

manageOpenTrades();
});
}

function resetSession() {
running = false;
automationEnabled = true;
liveReady = true;
riskLocked = false;
executionMode = "PAPER";

state.signalCount = 0;
state.openTrades = [];
state.closedTrades = [];
state.realizedPnL = 0;
state.dailyPnL = 0;
state.wins = 0;
state.losses = 0;
state.losingStreak = 0;
state.marketState = "WAIT";
state.regime = "NEUTRAL";
state.radarAngle = 0;
state.lastTradeTime = 0;
state.bestTrade = 0;
state.worstTrade = 0;
state.totalDurationMs = 0;
state.trend = "NEUTRAL";
state.lastTrendUpdate = 0;
state.lastLossTime = 0;
state.tradesThisHour = [];
state.pausedUntil = 0;
state.alerts = [];

for (const pair of PAIRS) {
state.history[pair] = [];
state.priceSeries[pair] = [];
state.scoreSeries[pair] = [];
state.pairStats[pair] = { wins: 0, losses: 0, pnl: 0 };
}

state.feed = [];
addFeed("Session reset completed", "hold");
}

// ===== TIMERS =====
setInterval(() => { state.radarAngle = (state.radarAngle + 3) % 360; }, 30);
setInterval(() => { refreshMarket(); }, 5000);

// ===== UI =====
function renderPage() {
return `<!DOCTYPE html>
<html>
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1.0">
<title>BOT V41 PRO</title>
<style>
:root{--bg:#06101c;--panel:#0f1a2a;--muted:#8ea3c7;--line:rgba(255,255,255,0.08);--green:#6effb8;--yellow:#ffd76b;--red:#ff8c8c;--cyan:#86e6ff;--shadow:0 18px 40px rgba(0,0,0,0.28)}
*{box-sizing:border-box}
body{margin:0;font-family:Inter,Arial,sans-serif;background:linear-gradient(180deg,#06101c 0%,#091425 100%);color:#fff}
.wrap{max-width:1700px;margin:0 auto;padding:18px}
.top,.panel,.stat{background:rgba(16,26,42,0.88);border:1px solid var(--line);border-radius:20px;box-shadow:var(--shadow)}
.top{display:flex;justify-content:space-between;align-items:center;padding:18px 20px;margin-bottom:16px}
.title{font-size:34px;font-weight:900}
.sub{font-size:12px;color:var(--muted);margin-top:6px}
.clock{font-size:18px;font-weight:800;color:var(--cyan)}
.stats{display:grid;grid-template-columns:repeat(12,1fr);gap:12px;margin-bottom:16px}
.stat{padding:14px 16px}
.label{font-size:11px;color:var(--muted);margin-bottom:8px;text-transform:uppercase}
.value{font-size:20px;font-weight:900}
.grid{display:grid;grid-template-columns:1.06fr 0.94fr;gap:16px}
.panel{padding:18px}
.section-title{font-size:18px;font-weight:900;margin:0 0 12px}
.section-sub{font-size:12px;color:var(--muted);margin:-4px 0 14px}
.buttons{display:flex;gap:10px;flex-wrap:wrap;margin-bottom:14px}
button{border:none;border-radius:14px;padding:11px 15px;font-weight:900;cursor:pointer}
.start{background:#63ffbc}.stop{background:#ffcb74}.test{background:#7fddff}.mode{background:#dccfff}.trade{background:#ffd6e6}.reset{background:#d9dcff}.auto{background:#b9ffeb}.switch{background:#ffde8b}
.statusbar{display:flex;gap:10px;flex-wrap:wrap;margin:8px 0 16px}
.pill{padding:8px 12px;border-radius:999px;background:#0c1423;border:1px solid var(--line);font-size:12px;font-weight:800;color:#d8e3ff}
.summary-grid{display:grid;grid-template-columns:repeat(4,1fr);gap:10px;margin-bottom:16px}
.card{background:#0c1423;border:1px solid var(--line);border-radius:16px;padding:12px;min-height:78px}
.card .small{font-size:11px;color:var(--muted);margin-bottom:6px;text-transform:uppercase}
.card .big{font-size:18px;font-weight:900}
.chart-panel{background:#0c1423;border:1px solid var(--line);border-radius:18px;padding:14px;margin-bottom:16px}
.chart-head{display:flex;justify-content:space-between;align-items:center;gap:10px;margin-bottom:8px}
.pair-tabs{display:flex;gap:8px;flex-wrap:wrap}
.tab{padding:8px 11px;border-radius:12px;border:1px solid var(--line);background:#121c2d;color:#d6e2ff;font-weight:800;cursor:pointer}
.tab.active{background:#1a2942}
svg{width:100%;height:240px;display:block}
.radar{width:100%;max-width:560px;aspect-ratio:1/1;margin:0 auto;border-radius:50%;position:relative;overflow:hidden;background:radial-gradient(circle at center, rgba(57,255,20,0.24) 0%, rgba(7,16,29,0.9) 45%, rgba(7,16,29,1) 76%),#07101d;border:2px solid rgba(61,255,52,0.54)}
.ring{position:absolute;border:1px solid rgba(61,255,52,0.18);border-radius:50%}
.r1{inset:7%}.r2{inset:23%}.r3{inset:39%}.r4{inset:1.5%}
.cross-v,.cross-h{position:absolute;background:rgba(61,255,52,0.12)}
.cross-v{top:0;bottom:0;left:50%;width:1px;transform:translateX(-50%)}
.cross-h{left:0;right:0;top:50%;height:1px;transform:translateY(-50%)}
.sweep{position:absolute;left:50%;top:50%;width:50%;height:3px;transform-origin:0% 50%;background:linear-gradient(90deg, rgba(73,255,59,1), rgba(73,255,59,0))}
.core{position:absolute;width:14px;height:14px;left:50%;top:50%;transform:translate(-50%,-50%);border-radius:50%;background:#8bff7d;box-shadow:0 0 18px #8bff7d}
.dot{position:absolute;width:16px;height:16px;border-radius:50%;border:2px solid rgba(255,255,255,0.68);transform:translate(-50%,-50%)}
.active{box-shadow:0 0 22px currentColor,0 0 42px currentColor}
.btc{left:63%;top:24%;background:#f7931a;color:#f7931a}.eth{left:27%;top:68%;background:#627eea;color:#627eea}.sol{left:74%;top:76%;background:#14f195;color:#14f195}.xrp{left:77%;top:45%;background:#dfe5eb;color:#dfe5eb}.ada{left:18%;top:44%;background:#3cc8ff;color:#3cc8ff}.doge{left:41%;top:16%;background:#c2a633;color:#c2a633}
.stack{display:grid;gap:8px}
.scroll{max-height:240px;overflow:auto}
.row,.price-card{background:#0c1423;border:1px solid var(--line);border-radius:14px;padding:11px}
.prices{display:grid;grid-template-columns:repeat(2,1fr);gap:10px}
.price-pair{color:var(--muted);margin-bottom:6px;font-size:12px}
.price-value{font-size:18px;font-weight:900}
.buy{color:var(--green)}.sell{color:var(--red)}.hold{color:var(--yellow)}
.mini{font-size:12px;color:#a9dfff;margin-top:6px}
@media (max-width:1250px){.stats{grid-template-columns:repeat(6,1fr)}.grid{grid-template-columns:1fr}}
@media (max-width:760px){.stats{grid-template-columns:repeat(2,1fr)}.summary-grid{grid-template-columns:repeat(2,1fr)}.prices{grid-template-columns:1fr}}
</style>
</head>
<body>
<div class="wrap">
<div class="top">
<div>
<div class="title">BOT V41 PRO</div>
<div class="sub">Paper / Live toggle, trend filter, forced exits, cooldown after losses, hourly trade cap, stronger risk controls.</div>
</div>
<div class="clock" id="clock">--:--:--</div>
</div>

<div class="stats">
<div class="stat"><div class="label">Bot Status</div><div class="value" id="botStatus">${running ? "Running" : "Stopped"}</div></div>
<div class="stat"><div class="label">Mode</div><div class="value" id="modeValue">${currentMode()}</div></div>
<div class="stat"><div class="label">Automation</div><div class="value" id="automationValue">${automationEnabled ? "ON" : "OFF"}</div></div>
<div class="stat"><div class="label">Signals</div><div class="value" id="signalsValue">${state.signalCount}</div></div>
<div class="stat"><div class="label">Open Trades</div><div class="value" id="openTradesValue">${state.openTrades.length}</div></div>
<div class="stat"><div class="label">Closed Trades</div><div class="value" id="closedTradesValue">${state.closedTrades.length}</div></div>
<div class="stat"><div class="label">P/L</div><div class="value" id="pnlValue">${state.realizedPnL.toFixed(4)}</div></div>
<div class="stat"><div class="label">Daily P/L</div><div class="value" id="dailyPnlValue">${state.dailyPnL.toFixed(4)}</div></div>
<div class="stat"><div class="label">Win Rate</div><div class="value" id="winRateValue">${calcWinRate()}%</div></div>
<div class="stat"><div class="label">Risk Lock</div><div class="value" id="riskLockValue">${riskLocked ? "ON" : "OFF"}</div></div>
<div class="stat"><div class="label">Execution</div><div class="value" id="executionModeValue">${executionMode}</div></div>
<div class="stat"><div class="label">Regime</div><div class="value" id="regimeValue">${state.regime}</div></div>
</div>

<div class="grid">
<div class="panel">
<div class="section-title">Command Center</div>
<div class="section-sub">Safer controls and paper/live switch ready.</div>
<div class="buttons">
<button class="start" onclick="sendAction('/start')">START</button>
<button class="stop" onclick="sendAction('/stop')">STOP</button>
<button class="test" onclick="sendAction('/test')">TEST SIGNAL</button>
<button class="mode" onclick="sendAction('/mode')">SWITCH MODE</button>
<button class="trade" onclick="sendAction('/live')">LIVE READY</button>
<button class="auto" onclick="sendAction('/automation')">AUTOMATION</button>
<button class="switch" onclick="sendAction('/execution-mode')">PAPER / LIVE</button>
<button class="reset" onclick="sendAction('/reset')">RESET SESSION</button>
</div>

<div class="statusbar">
<div class="pill">Market State: <span id="marketStateValue">${state.marketState}</span></div>
<div class="pill">Live Ready: <span id="liveReadyValue">${liveReady ? "ARMED" : "OFF"}</span></div>
<div class="pill">Session Quality: <span id="sessionQualityValue">${sessionQuality()}</span></div>
<div class="pill">Best Pair: <span id="bestPairValue">${bestPairName()}</span></div>
<div class="pill">Trend: <span id="trendValue">${state.trend}</span></div>
<div class="pill">Hourly Trades: <span id="tradesHourValue">${state.tradesThisHour.length}</span></div>
</div>

<div class="summary-grid">
<div class="card"><div class="small">Average Win</div><div class="big buy" id="avgWinValue">${calcAvgWin().toFixed(4)}</div></div>
<div class="card"><div class="small">Average Loss</div><div class="big sell" id="avgLossValue">${calcAvgLoss().toFixed(4)}</div></div>
<div class="card"><div class="small">Best Trade</div><div class="big buy" id="bestTradeValue">${state.bestTrade.toFixed(4)}</div></div>
<div class="card"><div class="small">Worst Trade</div><div class="big sell" id="worstTradeValue">${state.worstTrade.toFixed(4)}</div></div>
</div>

<div class="chart-panel">
<div class="chart-head">
<div>
<div class="section-title" style="margin:0">Live Pair Chart</div>
<div class="section-sub" style="margin:4px 0 0">Price series, pair win rate and dominance</div>
</div>
<div class="pair-tabs" id="pairTabs"></div>
</div>
<svg id="chartSvg" viewBox="0 0 760 240" preserveAspectRatio="none"></svg>
<div class="summary-grid" style="margin-top:12px;margin-bottom:0">
<div class="card"><div class="small">Selected Pair</div><div class="big" id="selectedPairValue">BTC</div></div>
<div class="card"><div class="small">Pair Win Rate</div><div class="big" id="selectedPairWinRate">0%</div></div>
<div class="card"><div class="small">Pair P/L</div><div class="big" id="selectedPairPnl">0.0000</div></div>
<div class="card"><div class="small">Dominance</div><div class="big" id="selectedPairDom">0</div></div>
</div>
</div>

<div class="radar">
<div class="ring r4"></div><div class="ring r1"></div><div class="ring r2"></div><div class="ring r3"></div>
<div class="cross-v"></div><div class="cross-h"></div>
<div class="sweep" id="sweep"></div>
<div class="dot btc" data-pair="BTC"></div>
<div class="dot eth" data-pair="ETH"></div>
<div class="dot sol" data-pair="SOL"></div>
<div class="dot xrp" data-pair="XRP"></div>
<div class="dot ada" data-pair="ADA"></div>
<div class="dot doge" data-pair="DOGE"></div>
<div class="core"></div>
</div>
</div>

<div class="panel">
<div class="section-title">Live Market + Activity</div>
<div class="section-sub">Prices, alerts, feed, open trades and closed trades.</div>
<div class="section-title" style="margin-top:0">Live Prices</div>
<div class="prices" id="pricesBox"></div>
<div class="section-title">Alerts</div>
<div class="stack scroll" id="alertsBox"></div>
<div class="section-title">Trade Feed</div>
<div class="stack scroll" id="feedBox"></div>
<div class="section-title">Open Trades</div>
<div class="stack scroll" id="openBox"></div>
<div class="section-title">Closed Trades</div>
<div class="stack scroll" id="closedBox"></div>
</div>
</div>
</div>

<script>
let selectedPair='BTC';
const allPairs=['BTC','ETH','SOL','XRP','ADA','DOGE'];

async function sendAction(path){ await fetch(path,{method:'POST'}); }

function flashDot(pair){
const dot=document.querySelector('[data-pair="'+pair+'"]');
if(!dot)return;
dot.classList.add('active');
setTimeout(()=>dot.classList.remove('active'),140);
}

function renderPairTabs(){
const box=document.getElementById('pairTabs');
box.innerHTML=allPairs.map(pair=>'<button class="tab '+(pair===selectedPair?'active':'')+'" onclick="selectPair(\\''+pair+'\\')">'+pair+'</button>').join('');
}
function selectPair(pair){ selectedPair=pair; renderPairTabs(); }

function renderPrices(data){
const box=document.getElementById('pricesBox');
box.innerHTML=allPairs.map(pair=>{
const p=data.latestPrices[pair];
const pct=data.latestPct[pair];
const sig=data.scored[pair]?data.scored[pair].signal:'HOLD';
const score=data.scored[pair]?data.scored[pair].score:0;
const cls=sig==='BUY'?'buy':(sig==='SELL'?'sell':'hold');
return '<div class="price-card"><div class="price-pair">'+pair+'</div><div class="price-value">'+(typeof p==='number'?p.toFixed(6):'--')+'</div><div>'+(typeof pct==='number'?pct.toFixed(2)+'%':'--')+'</div><div class="'+cls+'">'+sig+'</div><div class="mini">Score: '+score+'</div></div>';
}).join('');
}
function renderAlerts(data){
const box=document.getElementById('alertsBox');
box.innerHTML=data.alerts.length?data.alerts.map(a=>'<div class="row"><strong>'+a.time+'</strong><br>'+a.text+'</div>').join(''):'<div class="row">No alerts yet</div>';
}
function renderFeed(data){
const box=document.getElementById('feedBox');
box.innerHTML=data.feed.length?data.feed.map(item=>'<div class="row '+item.type+'"><strong>'+item.time+'</strong><br>'+item.text+'</div>').join(''):'<div class="row">No feed yet</div>';
}
function renderOpen(data){
const box=document.getElementById('openBox');
box.innerHTML=data.openTrades.length?data.openTrades.map(t=>'<div class="row"><strong>'+t.pair+' '+t.side+'</strong><br>Entry: '+t.entry.toFixed(6)+'<br>TP: '+t.takeProfit.toFixed(6)+'<br>SL: '+t.stopLoss.toFixed(6)+'<br>Qty: '+t.qty.toFixed(6)+'<br>Score: '+t.score+'<br>Mode: '+t.mode+' | '+t.executionMode+'</div>').join(''):'<div class="row">No open trades</div>';
}
function renderClosed(data){
const box=document.getElementById('closedBox');
box.innerHTML=data.closedTrades.length?data.closedTrades.map(t=>'<div class="row"><strong>'+t.pair+' '+t.side+'</strong><br>Entry: '+t.entry.toFixed(6)+' | Exit: '+t.exit.toFixed(6)+'<br>P/L: <span class="'+(t.pnl>=0?'buy':'sell')+'">'+t.pnl.toFixed(4)+'</span><br>Reason: '+t.reason+'<br>Mode: '+t.mode+' | '+(t.executionMode||'PAPER')+'</div>').join(''):'<div class="row">No closed trades</div>';
}
function renderChart(data){
const series=data.priceSeries[selectedPair]||[];
const svg=document.getElementById('chartSvg');
document.getElementById('selectedPairValue').textContent=selectedPair;
document.getElementById('selectedPairWinRate').textContent=data.selectedPairStats[selectedPair].winRate+'%';
document.getElementById('selectedPairPnl').textContent=data.selectedPairStats[selectedPair].pnl.toFixed(4);
document.getElementById('selectedPairDom').textContent=data.selectedPairStats[selectedPair].dominance;
if(!series.length){
svg.innerHTML='<rect x="0" y="0" width="760" height="240" fill="transparent"></rect><text x="380" y="120" text-anchor="middle" fill="#8ea3c7" font-size="16">Waiting for price history...</text>';
return;
}
const min=Math.min.apply(null,series);
const max=Math.max.apply(null,series);
const range=(max-min)||1;
let points='';
series.forEach((v,i)=>{
const x=20+(i*(720/Math.max(1,series.length-1)));
const y=210-((v-min)/range)*170;
points+=(i===0?'M':'L')+x.toFixed(2)+' '+y.toFixed(2)+' ';
});
const latest=series[series.length-1];
svg.innerHTML='<rect x="0" y="0" width="760" height="240" fill="transparent"></rect><line x1="20" y1="210" x2="740" y2="210" stroke="rgba(255,255,255,0.10)"></line><line x1="20" y1="40" x2="740" y2="40" stroke="rgba(255,255,255,0.06)"></line><path d="'+points+' L740 210 L20 210 Z" fill="rgba(134,230,255,0.15)"></path><path d="'+points+'" fill="none" stroke="#86e6ff" stroke-width="3" stroke-linecap="round"></path><text x="20" y="20" fill="#8ea3c7" font-size="13">High: '+max.toFixed(6)+'</text><text x="620" y="20" fill="#8ea3c7" font-size="13">Low: '+min.toFixed(6)+'</text><text x="20" y="232" fill="#8ea3c7" font-size="13">Latest: '+latest.toFixed(6)+'</text>';
}
async function poll(){
try{
const res=await fetch('/state');
const data=await res.json();
document.getElementById('botStatus').textContent=data.running?'Running':'Stopped';
document.getElementById('modeValue').textContent=data.mode;
document.getElementById('automationValue').textContent=data.automationEnabled?'ON':'OFF';
document.getElementById('signalsValue').textContent=data.signalCount;
document.getElementById('openTradesValue').textContent=data.openTrades.length;
document.getElementById('closedTradesValue').textContent=data.closedTrades.length;
document.getElementById('pnlValue').textContent=data.realizedPnL.toFixed(4);
document.getElementById('dailyPnlValue').textContent=data.dailyPnL.toFixed(4);
document.getElementById('winRateValue').textContent=data.winRate+'%';
document.getElementById('riskLockValue').textContent=data.riskLocked?'ON':'OFF';
document.getElementById('executionModeValue').textContent=data.executionMode;
document.getElementById('regimeValue').textContent=data.regime;
document.getElementById('marketStateValue').textContent=data.marketState;
document.getElementById('liveReadyValue').textContent=data.liveReady?'ARMED':'OFF';
document.getElementById('sessionQualityValue').textContent=data.sessionQuality;
document.getElementById('bestPairValue').textContent=data.bestPair;
document.getElementById('trendValue').textContent=data.trend;
document.getElementById('tradesHourValue').textContent=data.tradesThisHourCount;
document.getElementById('avgWinValue').textContent=data.avgWin.toFixed(4);
document.getElementById('avgLossValue').textContent=data.avgLoss.toFixed(4);
document.getElementById('bestTradeValue').textContent=data.bestTrade.toFixed(4);
document.getElementById('worstTradeValue').textContent=data.worstTrade.toFixed(4);
renderPrices(data); renderAlerts(data); renderFeed(data); renderOpen(data); renderClosed(data); renderChart(data); renderPairTabs();
}catch(e){}
}
let a=0;
const angles={"BTC":330,"ETH":145,"SOL":45,"XRP":0,"ADA":210,"DOGE":285};
setInterval(()=>{
a=(a+3)%360;
const s=document.getElementById('sweep');
if(s)s.style.transform='translateY(-50%) rotate('+a+'deg)';
Object.keys(angles).forEach(pair=>{
const diff=Math.abs(((a-angles[pair]+540)%360)-180);
if(diff<2.2)flashDot(pair);
});
},30);
setInterval(()=>{
const c=document.getElementById('clock');
if(c)c.textContent=new Date().toLocaleTimeString();
},1000);
setInterval(poll,2000);
poll();
</script>
</body>
</html>`;
}

// ===== ROUTES =====
const server = http.createServer((req, res) => {
const parsed = new URL(req.url, `http://localhost:${PORT}`);
const path = parsed.pathname;

if (req.method === "POST" && path === "/start") {
if (!riskLocked) {
running = true;
addFeed("Bot started", "buy");
}
res.writeHead(204);
res.end();
return;
}

if (req.method === "POST" && path === "/stop") {
running = false;
addFeed("Bot stopped", "hold");
res.writeHead(204);
res.end();
return;
}

if (req.method === "POST" && path === "/mode") {
modeIndex = (modeIndex + 1) % MODES.length;
addFeed("Mode switched to " + currentMode(), "hold");
res.writeHead(204);
res.end();
return;
}

if (req.method === "POST" && path === "/live") {
liveReady = !liveReady;
addFeed("Live ready toggled to " + (liveReady ? "ARMED" : "OFF"), liveReady ? "buy" : "hold");
res.writeHead(204);
res.end();
return;
}

if (req.method === "POST" && path === "/automation") {
automationEnabled = !automationEnabled;
addFeed("Automation " + (automationEnabled ? "enabled" : "disabled"), automationEnabled ? "buy" : "sell");
res.writeHead(204);
res.end();
return;
}

if (req.method === "POST" && path === "/execution-mode") {
executionMode = executionMode === "PAPER" ? "LIVE" : "PAPER";
addAlert(`Execution mode switched to ${executionMode}`);
addFeed(`Execution mode switched to ${executionMode}`, "hold");
res.writeHead(204);
res.end();
return;
}

if (req.method === "POST" && path === "/reset") {
resetSession();
res.writeHead(204);
res.end();
return;
}

if (req.method === "POST" && path === "/test") {
state.signalCount += 1;
state.closedTrades.unshift({
pair: "BTC",
side: "BUY",
entry: 1,
exit: 2.4,
pnl: 1.4,
reason: "TEST SIGNAL",
durationSec: 1,
score: 100,
mode: currentMode(),
executionMode
});
if (state.closedTrades.length > 24) state.closedTrades.pop();
state.realizedPnL += 1.4;
state.dailyPnL += 1.4;
state.wins += 1;
state.marketState = "TEST SIGNAL";
state.pairStats.BTC.wins += 1;
state.pairStats.BTC.pnl += 1.4;
if (state.closedTrades.length === 1) {
state.bestTrade = 1.4;
state.worstTrade = 1.4;
} else {
if (1.4 > state.bestTrade) state.bestTrade = 1.4;
if (1.4 < state.worstTrade) state.worstTrade = 1.4;
}
addFeed("BTC BUY test signal fired", "buy");
addAlert("Test signal fired");
res.writeHead(204);
res.end();
return;
}

if (req.method === "GET" && path === "/state") {
const scored = {};
for (const pair of PAIRS) scored[pair] = scoreSignal(pair, state.latestPct[pair] || 0);

const selectedPairStats = {};
for (const pair of PAIRS) {
selectedPairStats[pair] = {
winRate: pairWinRate(pair),
pnl: state.pairStats[pair].pnl,
dominance: pairDominance(pair)
};
}

res.writeHead(200, { "Content-Type": "application/json" });
res.end(JSON.stringify({
running,
automationEnabled,
liveReady,
riskLocked,
executionMode,
mode: currentMode(),
signalCount: state.signalCount,
openTrades: state.openTrades,
closedTrades: state.closedTrades,
realizedPnL: state.realizedPnL,
dailyPnL: state.dailyPnL,
winRate: calcWinRate(),
expectancy: calcExpectancy(),
avgWin: calcAvgWin(),
avgLoss: calcAvgLoss(),
avgDurationSec: calcAvgDurationSec(),
bestPair: bestPairName(),
worstPair: worstPairName(),
bestTrade: state.bestTrade,
worstTrade: state.worstTrade,
losingStreak: state.losingStreak,
marketState: state.marketState,
regime: state.regime,
trend: state.trend,
latestPrices: state.latestPrices,
latestPct: state.latestPct,
priceSeries: state.priceSeries,
alerts: state.alerts,
feed: state.feed,
scored,
sessionQuality: sessionQuality(),
selectedPairStats,
tradesThisHourCount: state.tradesThisHour.length
}));
return;
}

if (req.method === "GET" && path === "/") {
res.writeHead(200, { "Content-Type": "text/html; charset=utf-8" });
res.end(renderPage());
return;
}

res.writeHead(404, { "Content-Type": "text/plain" });
res.end("Not found");
});

server.listen(PORT, () => {
console.log("Running -> http://localhost:" + PORT);
addFeed("V41 PRO loaded", "buy");
refreshMarket();
});