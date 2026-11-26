import Borcea.SmallPanelReplay

namespace Borcea.LowDegreeCover.Staged

open FiniteCells FiniteExclusions

private def unsignedUp (q : ℚ) : ℕ := ⌈q*2^40⌉.toNat

private def encodeInt : ℤ → ℕ
  | .ofNat n => 2*n
  | .negSucc n => 2*n+1

private def encodeGrid (g : SmallGrid.Coefficients) : Option ℕ :=
  let words := [encodeInt g.quadraticLinear,encodeInt g.quadraticSquare,encodeInt g.linear,
    g.distance,g.betaWeight,g.linearWeight,g.retainedWeight]
  if words.all (· < 2^64) then some (words.foldr (fun x y => x+(y <<< 64)) 0) else none

private def choosePanels (m : ℕ) (b : Cell) (H K E : ℚ) (N : ℕ) : ℕ → Option (ℕ × ℕ)
  | 0 => none
  | k+1 =>
    let g := SmallGrid.coefficients m N b.box.sh H b.box.betaAA K b.box.ah
    let bits := SmallGrid.bestBits g m N
    match encodeGrid g with
    | some payload =>
      if SmallGrid.check g m N bits b H K E then some (N,bits+((payload+1) <<< (2*N)))
      else choosePanels m b H K E (2*N) k
    | none => none

/-- Propose dyadic witnesses and profile indices. The exported natural number
is accepted separately by the theorem-producing checker in SmallPanelReplay. -/
def candidate {m : ℕ} (tbl : SmallTables (m+1)) (ord : OrdinaryTable (m+1))
    (crit : CriticalBank) (h : Hint) (b : Cell) : Option ℕ := Id.run do
  if h.rule = 14 then
    if let some v := bounds? tbl ord crit h b then
      let a := unsignedUp v.variance
      let z := ⌊v.curvature*2^40⌋
      let H := (z:ℚ)/2^40
      let k := unsignedUp (smallFactor m b.box (dyadic a) H (proposalFactor tbl h))
      let e := unsignedUp (EndpointTerms.derivativeEnd m b)
      if h.code < 2^144 && a < 2^64 && encodeInt z < 2^64 && k < 2^64 && e < 2^64 then
        let first := max 1 (h.code/32%128/2)
        if let some (N,bits) := choosePanels m b H (dyadic k) (dyadic e) first 4 then
          if N < 512 then
            let out := h.code + (a <<< 144) + ((encodeInt z) <<< 208) +
              (k <<< 272) + (e <<< 336) + (N <<< 400) + (bits <<< 409)
            return some (2*out+1)
  if smallFiniteChecks tbl ord crit h b then return some (2*h.code)
  return none

end Borcea.LowDegreeCover.Staged
