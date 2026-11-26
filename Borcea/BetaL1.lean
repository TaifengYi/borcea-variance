import Borcea.FiniteBeta

/-! A rational coefficient alternative to checking the winding of a beta
polynomial. Multiplication by an arbitrary rational test polynomial converts
the entire closed disk to an absolute coefficient inequality. -/

namespace Borcea

open Polynomial

noncomputable def betaScaledRow (H p l : ℕ) (R : ℚ) : ℚ[X] :=
  ∑ j ∈ Finset.range (p+1), monomial j (betaRadialCoeff H p l j*R^j)

def rationalCoeffNorm (P : ℚ[X]) : ℚ :=
  ∑ j ∈ Finset.range (P.natDegree+1), |P.coeff j|

private lemma coeff_norm_nonneg (P : ℚ[X]) : 0 ≤ rationalCoeffNorm P :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem rational_eval_bound (P : ℚ[X]) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖P.eval₂ (Rat.castHom ℂ) u‖ ≤ (rationalCoeffNorm P:ℝ) := by
  rw [eval₂_eq_sum_range]
  apply (norm_sum_le _ _).trans
  simp only [rationalCoeffNorm,Rat.cast_sum,Rat.cast_abs]
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul,norm_pow,show (Rat.castHom ℂ) (P.coeff j)=(P.coeff j:ℂ) by rfl,Complex.norm_ratCast]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hu)

private theorem betaScaledRow_eval (H p l : ℕ) {R : ℚ} (hR : 0 < R) (u : ℂ) :
    (betaScaledRow H p l R).eval₂ (Rat.castHom ℂ) (-u/(R:ℂ)) =
      ∑ j ∈ Finset.range (p+1), (betaRadialCoeff H p l j:ℂ)*(-u)^j := by
  simp only [betaScaledRow,eval₂_finsetSum,eval₂_monomial,map_mul,map_pow]
  apply Finset.sum_congr rfl
  intro j _
  change ((betaRadialCoeff H p l j:ℂ)*(R:ℂ)^j)*(-u/(R:ℂ))^j=_
  rw [mul_assoc,← mul_pow,mul_div_cancel₀' _ (by exact_mod_cast hR.ne')]

theorem beta_multiplier_exclusion (H p : ℕ) (b : Fin H → ℂ) (u : ℂ)
    (G : ℚ[X]) {R x θ : ℚ} (hR : 0 < R) (hu : ‖u‖ ≤ R)
    (hx : 0 ≤ x) (hθ : 0 ≤ θ) (hb : (∑ j, ‖b j‖)/(H:ℝ) ≤ x)
    (hcost : rationalCoeffNorm (G * betaScaledRow H p 0 R-1) +
        (∑ l ∈ Finset.range H, x^(l+1)*rationalCoeffNorm (G * betaScaledRow H p (l+1) R)) +
          θ*rationalCoeffNorm G < 1) :
    (θ:ℝ) < ‖∑ l ∈ Finset.range (H+1), (betaSymmetric b l/(H.choose l:ℂ))*
        ∑ j ∈ Finset.range (p+1), (betaRadialCoeff H p l j:ℂ)*(-u)^j‖ := by
  let z := -u/(R:ℂ)
  let E (P : ℚ[X]) := P.eval₂ (Rat.castHom ℂ) z
  let P (l : ℕ) := betaScaledRow H p l R
  let c (l : ℕ) := betaSymmetric b l/(H.choose l:ℂ)
  let V := ∑ l ∈ Finset.range (H+1), c l * E (P l)
  have hzr : ‖z‖ ≤ 1 := by
    rw [show z=_ from rfl,norm_div,norm_neg,Complex.norm_ratCast,
      abs_of_pos (by exact_mod_cast hR : 0 < (R:ℝ)),div_le_one (by exact_mod_cast hR)]
    exact hu
  have hE (A : ℚ[X]) : ‖E A‖ ≤ (rationalCoeffNorm A:ℝ) := rational_eval_bound A hzr
  have hc (l : ℕ) (hl : l ≤ H) : ‖c l‖ ≤ (x:ℝ)^l := by
    dsimp [c]
    rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast Nat.choose_pos hl)]
    have hbound := (beta_coefficient_abs b l).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hb l) (Nat.cast_nonneg _))
    simpa [betaSymmetric,mul_comm] using hbound
  have hc0 : c 0=1 := by simp [c,betaSymmetric]
  have hident : E G*V-1 = E (G*P 0-1) +
      ∑ l ∈ Finset.range H, c (l+1)*E (G*P (l+1)) := by
    simp only [V,Finset.sum_range_succ',hc0,one_mul,mul_add,Finset.mul_sum,E,
      eval₂_sub,eval₂_mul,eval₂_one]
    rw [show (∑ l ∈ Finset.range H, _ * (c (l+1) * E (P (l+1)))) =
        ∑ l ∈ Finset.range H, c (l+1)*(E G*E (P (l+1))) by
      apply Finset.sum_congr rfl; intro j _; ring]
    ring
  have herr : ‖E G*V-1‖ ≤ (rationalCoeffNorm (G*P 0-1):ℝ)+
      ∑ l ∈ Finset.range H, (x:ℝ)^(l+1)*(rationalCoeffNorm (G*P (l+1)):ℝ) := by
    rw [hident]
    apply (norm_add_le _ _).trans (add_le_add (hE _) ((norm_sum_le _ _).trans _))
    apply Finset.sum_le_sum
    intro l hl
    rw [norm_mul]
    exact mul_le_mul (hc _ (by simpa using hl)) (hE _) (norm_nonneg _)
      (pow_nonneg (by exact_mod_cast hx) _)
  have hcast : (rationalCoeffNorm (G*P 0-1):ℝ) +
        (∑ l ∈ Finset.range H, (x:ℝ)^(l+1)*(rationalCoeffNorm (G*P (l+1)):ℝ)) +
        (θ:ℝ)*(rationalCoeffNorm G:ℝ) < 1 := by exact_mod_cast hcost
  have hV : (θ:ℝ) < ‖V‖ := by
    by_contra! hv
    have ht : 1 ≤ ‖E G*V-1‖ + ‖E G*V‖ := by
      simpa using norm_sub_le_norm_sub_add_norm_sub (1:ℂ) (E G*V) (0:ℂ)
    rw [norm_mul] at ht
    nlinarith only [ht,herr,hcast,mul_le_mul (hE G) hv (norm_nonneg _)
      (by exact_mod_cast coeff_norm_nonneg G)]
  simpa only [V,P,E,c,z,betaScaledRow_eval _ _ _ hR] using hV

end Borcea
