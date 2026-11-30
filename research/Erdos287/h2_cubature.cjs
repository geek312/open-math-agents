// Standalone Node.js certificate for the four- and five-factor H2 integrals.
'use strict';
const assert = require('node:assert/strict');

function gcd(a, b) {
  while (b !== 0n) [a, b] = [b, a % b];
  return a;
}
function fraction(n, d) {
  const g = gcd(n, d);
  return [n / g, d / g];
}
function add([a, b], [c, d]) {
  const g = gcd(b, d);
  return fraction(a * (d / g) + c * (b / g), b * (d / g));
}
function multiply([a, b], [c, d]) { return fraction(a * c, b * d); }
function sum(terms) {
  if (terms.length === 0) return [0n, 1n];
  while (terms.length > 1) {
    const sums = [];
    for (let i = 0; i < terms.length; i += 2)
      sums.push(i + 1 === terms.length ? terms[i] : add(terms[i], terms[i + 1]));
    terms = sums;
  }
  return terms[0];
}
function factorial(n) {
  let f = 1n;
  for (let i = 2n; i <= n; i++) f *= i;
  return f;
}
function less([a, b], [c, d]) { return a * d < c * b; }
function directedSixDigits([a, b], upper) {
  const n = (a * 1000000n + (upper ? b - 1n : 0n)) / b;
  return (n / 1000000n) + '.' + String(n % 1000000n).padStart(6, '0');
}

function simplexIntegral(k, depth, upper) {
  const K = BigInt(k), Q = 360n * (2n ** BigInt(depth));
  const points = Array.from({length: k}, (_, j) =>
    Array.from({length: k}, (_, i) => i < k - 1 - j ? Q / 6n :
      Q / 6n + ((6n - K) * Q) / (6n * BigInt(j + 1))));
  const samples = new Map();
  function record(point) {
    const key = point.join(',');
    const entry = samples.get(key);
    if (entry) entry.count++;
    else samples.set(key, {point, count: 1n});
  }
  function split(vertices, remaining) {
    if (remaining === 0) {
      if (upper) vertices.forEach(record);
      else record(vertices[0].map((_, j) => vertices.reduce((s, v) => s + v[j], 0n)));
      return;
    }
    let longest = -1n, a, b;
    for (let i = 0; i < k; i++) for (let j = i + 1; j < k; j++) {
      const distance = vertices[i].reduce((s, p, t) => s + (p - vertices[j][t]) ** 2n, 0n);
      if (distance > longest) { longest = distance; a = i; b = j; }
    }
    const midpoint = vertices[a].map((p, t) => {
      const doubled = p + vertices[b][t];
      assert.equal(doubled % 2n, 0n);
      return doubled / 2n;
    });
    split(vertices.map((v, i) => i === a ? midpoint : v), remaining - 1);
    split(vertices.map((v, i) => i === b ? midpoint : v), remaining - 1);
  }
  split(points, depth);
  const scale = upper ? Q : K * Q;
  const numerator = scale ** (K + 1n);
  const terms = Array.from(samples.values(), ({point, count}) => {
    assert.equal(point.reduce((a, b) => a + b), scale);
    const denominator = point.reduce((a, b) => a * b) * point[k - 1];
    return fraction(count * numerator, denominator);
  });
  const volume = fraction((6n - K) ** (K - 1n),
    6n ** (K - 1n) * factorial(K - 1n) * factorial(K));
  const divisor = (upper ? K : 1n) * (2n ** BigInt(depth));
  return multiply(sum(terms), multiply(volume, [1n, divisor]));
}

function twinConstantBounds(limit) {
  let a = 1n, b = 1n;
  for (let p = 3; p <= limit; p += 2) {
    let prime = true;
    for (let d = 3; d * d <= p; d += 2) if (p % d === 0) { prime = false; break; }
    if (prime) {
      const m = BigInt(p - 1) ** 2n;
      a *= m - 1n; b *= m;
    }
  }
  const upper = fraction(a, b);
  const lower = multiply(upper, [BigInt(limit - 1), BigInt(limit)]);
  return [lower, upper];
}

const [cLower, cUpper] = twinConstantBounds(10000);
const lowerTerms = [], upperTerms = [];
for (const [k, upperDepth, lowerDepth] of [[4, 16, 10], [5, 12, 8]]) {
  const lo = multiply([8n, 1n], multiply(cLower, simplexIntegral(k, lowerDepth, false)));
  const hi = multiply([8n, 1n], multiply(cUpper, simplexIntegral(k, upperDepth, true)));
  assert(less(lo, hi));
  lowerTerms.push(lo); upperTerms.push(hi);
  console.log('k=' + k + ' integral constant lies in [' +
    directedSixDigits(lo, false) + ', ' + directedSixDigits(hi, true) + ']');
}
const lower = sum(lowerTerms), upper = sum(upperTerms);
assert(less(upperTerms[0], [1168038n, 1000000n]));
assert(less(upperTerms[1], [19122n, 1000000n]));
assert(less([1186544n, 1000000n], lower));
assert(less(upper, [1187159n, 1000000n]));
console.log('summed integral constant lies in [' + directedSixDigits(lower, false) +
  ', ' + directedSixDigits(upper, true) + ']');
