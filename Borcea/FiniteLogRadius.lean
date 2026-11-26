import BorceaVariance.ReciprocalAlgebra
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The elementary logarithmic lower bound for the reciprocal mean used in
test 7 of the common-exponent certificates. -/

namespace Borcea.FiniteExclusions

open BorceaVariance

private noncomputable def slack (x : ℝ) := (x^2-1)/12 + 11/6*Real.log x - (x-x⁻¹)

private theorem slack_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt slack ((x-1)*(x-2)*(x-3)/(6*x^2)) x := by
  unfold slack
  convert! (((((hasDerivAt_id x).pow 2).sub_const 1).div_const 12).add
    ((Real.hasDerivAt_log hx.ne').const_mul (11/6))).sub
    ((hasDerivAt_id x).sub ((hasDerivAt_id x).inv hx.ne')) using 1
  simp only [id_eq]
  field_simp [hx.ne']
  ring

/-- The sharp local minima needed by the logarithmic envelope are at 1 and 3. -/
theorem radial_inv_log_envelope {x : ℝ} (hx : 1 ≤ x) :
    x-x⁻¹ ≤ (x^2-1)/12 + 11/6 * Real.log x := by
  have hbase : slack 1 = 0 := by norm_num [slack]
  have hthree : 0 ≤ slack 3 := by unfold slack; linarith [Real.log_three_gt_d9]
  have hcont {D : Set ℝ} (hpos : ∀ t ∈ D, 0 < t) : ContinuousOn slack D :=
    fun t ht => (slack_deriv (hpos t ht)).continuousAt.continuousWithinAt
  have hdiff {D : Set ℝ} (hpos : ∀ t ∈ D, 0 < t) : DifferentiableOn ℝ slack (interior D) :=
    fun t ht => (slack_deriv (hpos t (interior_subset ht))).differentiableAt.differentiableWithinAt
  apply sub_nonneg.mp
  change 0 ≤ slack x
  by_cases h2 : x ≤ 2
  · have hm : MonotoneOn slack (Set.Icc 1 2) := by
      have hpos : ∀ t ∈ Set.Icc (1:ℝ) 2, 0 < t := fun t ht => by linarith [ht.1]
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hcont hpos) (hdiff hpos)
      intro t ht
      have h := interior_subset ht
      rw [(slack_deriv (by linarith [h.1])).deriv]
      exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (by linarith [h.1]) (by linarith [h.2]))
        (by linarith [h.2])) (by positivity)
    exact hbase ▸ hm (by norm_num) ⟨hx,h2⟩ hx
  by_cases h3 : x ≤ 3
  · have hm : AntitoneOn slack (Set.Icc 2 3) := by
      have hpos : ∀ t ∈ Set.Icc (2:ℝ) 3, 0 < t := fun t ht => by linarith [ht.1]
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hcont hpos) (hdiff hpos)
      intro t ht
      have h := interior_subset ht
      rw [(slack_deriv (by linarith [h.1])).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by linarith [h.1]) (by linarith [h.1])) (by linarith [h.2])) (by positivity)
    exact hthree.trans (hm ⟨by linarith,h3⟩ (by norm_num) h3)
  · have hm : MonotoneOn slack (Set.Ici 3) := by
      have hpos : ∀ t ∈ Set.Ici (3:ℝ), 0 < t := fun t ht => by linarith [Set.mem_Ici.mp ht]
      apply monotoneOn_of_deriv_nonneg (convex_Ici _) (hcont hpos) (hdiff hpos)
      intro t ht
      have h := Set.mem_Ici.mp (interior_subset ht)
      rw [(slack_deriv (by linarith)).deriv]
      exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by positivity)
    exact hthree.trans (hm (by simp) (by simpa using le_of_not_ge h3) (le_of_not_ge h3))

/-- The physical mean of the critical reciprocals obeys the first lower bound
in rule 7. V is any upper bound on the critical energy and J bounds the
average logarithm of the critical distances from the mark. -/
theorem critical_log_real {m : ℕ} (hm : 0 < m) (a : ℝ) (ζ : Fin m → ℂ)
    (hc : ∑ j, ζ j = 0) (hf : ∀ j, 1 ≤ ‖(a:ℂ)-ζ j‖)
    {V J : ℝ} (hV : secondMoment ζ ≤ V)
    (hJ : (∑ j, Real.log ‖(a:ℂ)-ζ j‖) / (m:ℝ) ≤ J) :
    a - (a^2+V-1)/12 - 11/6*J ≤ (mean (reciprocalFamily a ζ)).re := by
  let q := reciprocalFamily a ζ
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hne (j : Fin m) : (a:ℂ)-ζ j ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (hf j))
  have hi (j : Fin m) : a - (ζ j).re - (q j).re ≤
      (‖(a:ℂ)-ζ j‖^2-1)/12 + 11/6*Real.log ‖(a:ℂ)-ζ j‖ := by
    let x := ‖(a:ℂ)-ζ j‖
    have hx : 1 ≤ x := hf j
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    have hrec := congrArg Complex.re (reciprocal_conjugate_formula a ζ hne j)
    change (q j).re = _ at hrec
    simp only [Complex.mul_re,Complex.sub_re,Complex.ofReal_re,Complex.conj_re,
      Complex.ofReal_im,mul_zero,sub_zero,reciprocalFamily,norm_inv] at hrec
    change (q j).re = (a-(ζ j).re)*(x⁻¹)^2 at hrec
    have hb : a-(ζ j).re ≤ x := by simpa [x] using Complex.re_le_norm ((a:ℂ)-ζ j)
    have hinv : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
    have hsc := mul_le_mul_of_nonneg_right hb (show 0 ≤ 1-(x⁻¹)^2 by
      nlinarith [inv_pos.mpr hx0, mul_nonneg (inv_nonneg.mpr hx0.le) (sub_nonneg.mpr hinv)])
    have hxeq : x*(1-(x⁻¹)^2) = x-x⁻¹ := by field_simp
    apply le_trans _ (radial_inv_log_envelope hx)
    linarith [hrec,hsc.trans_eq hxeq]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hi j)
  have hcenter := congrArg Complex.re hc
  rw [Complex.re_sum] at hcenter
  have hmean := congrArg Complex.re (sum_eq_card_mul_mean hm q)
  simp only [Complex.re_sum, Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero] at hmean
  have hshift := QuadraticTangZhang.centered_sum_norm_sq ζ hc (a:ℂ) 1
  simp only [Complex.ofReal_one,one_mul,one_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hshift
  rw [sum_sq_eq_card_mul_secondMoment hm ζ] at hshift
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, hcenter, Complex.zero_re, sub_zero, hmean] at hsum
  have hJ' := (div_le_iff₀ hmR).mp hJ
  have hV' := mul_le_mul_of_nonneg_left hV hmR.le
  change a - (a^2+V-1)/12 - 11/6*J ≤ (mean q).re
  apply (mul_le_mul_iff_right₀ hmR).mp
  linarith [hsum,hshift,hJ',hV']

/-- The norm version used by the radius-only certificate. -/
theorem critical_log_radius {m : ℕ} (hm : 0 < m) (a : ℝ) (ζ : Fin m → ℂ)
    (hc : ∑ j, ζ j = 0) (hf : ∀ j, 1 ≤ ‖(a:ℂ)-ζ j‖)
    {V J : ℝ} (hV : secondMoment ζ ≤ V)
    (hJ : (∑ j, Real.log ‖(a:ℂ)-ζ j‖) / (m:ℝ) ≤ J) :
    a - (a^2+V-1)/12 - 11/6*J ≤ ‖mean (reciprocalFamily a ζ)‖ :=
  (critical_log_real hm a ζ hc hf hV hJ).trans (Complex.re_le_norm _)

end Borcea.FiniteExclusions
