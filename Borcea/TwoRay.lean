import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-! The radial replacement in the centered moment argument. This is the
two-ray step of the manuscript's `background/centroid_interpolation.tex`.
-/

namespace Borcea.MomentCertificate

/-- Weight of the positive ray for a point with radial coordinate `r` and
axial coordinate `t`. At the origin both weights are one half. -/
noncomputable def positiveRay (r t : ℝ) : ℝ := (1 + t / r) / 2

theorem positiveRay_props {r t : ℝ} (h : |t| ≤ r) :
    0 ≤ positiveRay r t ∧ positiveRay r t ≤ 1 ∧
    positiveRay r t * r - (1 - positiveRay r t) * r = t := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  rcases eq_or_lt_of_le ((abs_nonneg t).trans h) with hr | hr
  · have ht : t = 0 := by linarith
    simp [positiveRay, ← hr, ht]
    norm_num
  · have lo : -1 ≤ t / r := (le_div_iff₀ hr).2 (by linarith)
    have hi : t / r ≤ 1 := (div_le_iff₀ hr).2 (by linarith)
    unfold positiveRay
    refine ⟨by linarith, by linarith, ?_⟩
    field_simp
    ring

/-- Splitting a complex point between the two real points at the same radius
and with the same average real part weakly decreases its cost about a real center. -/
theorem twoRay_cost (z : ℂ) (c : ℝ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₂ : p ≤ 2) :
    positiveRay ‖z‖ z.re * |‖z‖ - c| ^ p +
      (1 - positiveRay ‖z‖ z.re) * |(-‖z‖) - c| ^ p ≤ ‖z - (c : ℂ)‖ ^ p := by
  let a := positiveRay ‖z‖ z.re
  obtain ⟨ha, hb, hm⟩ := positiveRay_props (Complex.abs_re_le_norm z)
  change 0 ≤ a at ha
  change a ≤ 1 at hb
  change a * ‖z‖ - (1-a) * ‖z‖ = z.re at hm
  have hsq : a * (‖z‖ - c)^2 + (1-a) * (-‖z‖ - c)^2 = ‖z - (c : ℂ)‖^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
    simp only [Complex.normSq_eq_norm_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
    rw [← hm]
    ring
  have power (x : ℝ) (hx : 0 ≤ x) : (x ^ (2:ℕ)) ^ (p/2) = x ^ p := by
    rw [← Real.rpow_natCast_mul hx]
    congr 1
    push_cast
    ring
  have hc := (Real.concaveOn_rpow (by linarith : 0 ≤ p/2) (by linarith : p/2 ≤ 1)).2
    (show (‖z‖ - c)^2 ∈ Set.Ici (0:ℝ) by simpa only [Set.mem_Ici] using sq_nonneg (‖z‖ - c))
    (show (-‖z‖ - c)^2 ∈ Set.Ici (0:ℝ) by simpa only [Set.mem_Ici] using sq_nonneg (-‖z‖ - c))
    ha (sub_nonneg.mpr hb) (by ring : a + (1-a) = 1)
  simp only [smul_eq_mul] at hc
  rw [hsq, power _ (norm_nonneg _), ← sq_abs (‖z‖ - c), ← sq_abs (-‖z‖ - c),
    power _ (abs_nonneg _), power _ (abs_nonneg _)] at hc
  exact hc

end Borcea.MomentCertificate
