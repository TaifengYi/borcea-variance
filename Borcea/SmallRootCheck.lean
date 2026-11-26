import Borcea.FiniteCenteredTest
import Mathlib.Data.Nat.Sqrt

namespace Borcea.FiniteExclusions

/-- Certify a proposed value of the outward dyadic square root by comparing
    the two neighboring integer squares. -/
def rootWitness (x y : ℚ) : Bool :=
  let s : ℕ := 2^40
  let k := ⌊y*(s:ℚ)⌋₊-1
  let t := ⌊x*(s:ℚ)^2⌋₊
  decide (k*k≤t ∧ t<(k+1)*(k+1) ∧ ((k+1:ℕ):ℚ)/(s:ℚ)=y ∧ 0≤y ∧ x≤y^2)

theorem rootWitness_sound {x y : ℚ} (h : rootWitness x y=true) : upperRoot x=y := by
  unfold rootWitness at h
  dsimp only at h
  obtain ⟨lo,hi,q,hy,hx⟩ := of_decide_eq_true h
  have hk := Nat.eq_sqrt.mpr ⟨lo,hi⟩
  unfold upperRoot
  dsimp only
  rw [←hk,q,if_pos ⟨hy,hx⟩]

end Borcea.FiniteExclusions
