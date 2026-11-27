import Borcea.EndpointMedianEnergy
import Borcea.EndpointMiddleScaledAlternative

namespace Borcea
open BorceaVariance MeasureTheory

/-- The sharp median energy controls the full product at the origin,
including its reciprocal determinant gain. -/
theorem EndpointViolation.sharp_derivative_product_cap {m : ℕ} (hm : 6≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    let q := reciprocalFamily a ζ
    ‖originProduct q a 1‖*Real.sqrt ((m:ℝ)+1) ≤ (Real.sqrt (secondMoment q))^m := by
  intro q
  let n := (m:ℝ)+1
  let B := ‖originProduct q a 1‖
  let D := ‖(rootPoly z).derivative.eval (z i)‖
  have np : 0<n := by dsimp [n];positivity
  have dp : 0<D := norm_pos_iff.mpr v.simple
  have pp := median_energy_normalized (by omega : 7≤m+1) z v.total v.median
  simp only [Nat.cast_add,Nat.cast_one] at pp
  change _ + _/n ≤ 1 at pp
  have ed : ‖(rootPoly z).derivative.eval 0‖ ≤ Real.sqrt n := by
    apply (Real.le_sqrt (norm_nonneg _) np.le).mpr
    apply (div_le_one np).mp
    linarith only [pp,sq_nonneg ‖(rootPoly z).eval 0‖]
  have he := v.derivative_product_at_shift ζ hζ a 1
  rw [mul_one,sub_self,Complex.ofReal_zero] at he
  rw [he,norm_mul] at ed
  change D*B≤Real.sqrt n at ed
  have f : B*Real.sqrt n≤n/D := (le_div_iff₀ dp).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_right ed (Real.sqrt_nonneg n),Real.sq_sqrt np.le])
  exact f.trans (v.reciprocal_determinant_gain (by omega) ζ hζ)

end Borcea
