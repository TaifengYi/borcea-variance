// Propose a mesh for the certified polynomial integration in SexticFastQuadrature.
// The returned mesh size is the entire witness. Lean reconstructs the integrals.
const upperRoot = x => Math.sqrt(Math.max(0, x)) + 2 ** -40;

function squareIntegral(l, u, c, b, a) {
  const moment = j => (u ** j - l ** j) / j;
  return c * c * moment(2) + 2 * c * b * moment(3)
    + (b * b + 2 * c * a) * moment(4) + 2 * b * a * moment(5) + a * a * moment(6);
}

function sexticMesh(box, V, H, margin = 1e-9) {
  const [al, ah, , rh, sl, sh, , M] = box;
  const K = Math.min(upperRoot(V * sh), upperRoot(1 - H));
  const endpoint = K ** 5 + 5 / 6 * M * rh * upperRoot(sh) ** 5;
  if (endpoint >= 1 - margin) return 0;

  const A = al * al * sl;
  const B = -H - A;
  const E = K - 1;
  const cb = Math.min(upperRoot(sh), (5 / 4) ** 2 * sh);
  const cl = Math.min(1, (5 / 4) ** 4 * sh);

  function side(l, u, before) {
    const c = before ? 1 : 5 / 4;
    const b = before ? (5 * B + 2 * ah) / 4 : 5 * B / 4;
    const a = before ? (5 * A - ah * ah) / 4 : 5 * A / 4;
    const f = before ? (5 * E + ah) / 4 : 5 * E / 4;
    return 5 * Math.min(
      cb * squareIntegral(l, u, 1, B, A),
      cl * squareIntegral(l, u, 1, 2 * E, E * E),
      sh * squareIntegral(l, u, c, b, a),
      sh * squareIntegral(l, u, c * c, 2 * c * f, f * f)
    );
  }

  for (const N of [1, 2, 4, 8, 16, 32, 64]) {
    let value = endpoint;
    for (let j = 0; j < N && value < 1 - margin; j++) {
      const l = j / N, u = (j + 1) / N;
      const panel = ah * l >= 1 ? side(l, u, false)
        : ah * u <= 1 ? side(l, u, true)
        : side(l, 1 / ah, true) + side(1 / ah, u, false);
      value += ah * ah * panel;
    }
    if (value < 1 - margin) return N;
  }
  return 0;
}

module.exports = {sexticMesh};
