import Borcea.MedianMajorant
import Borcea.LargeDegree
import Borcea.MedianDirection

namespace Borcea

/-- Multiplying the pointwise bounds cancels the affine exponents exactly. -/
theorem median_product_from_moments {ι : Type*} (s : Finset ι)
    (r x : ι → ℝ) {b v : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 6/25) (hv : |v| ≤ 1/100)
    (hr : ∀ j ∈ s, 0 ≤ r j) (hx : ∀ j ∈ s, |x j| ≤ 1)
    (hrsum : ∑ j ∈ s, r j = s.card) (hxsum : ∑ j ∈ s, x j = s.card*v) :
    ∏ j ∈ s, (r j^2 + b^2 - 2*b*r j*x j) ≤ (1+b^2-2*b*v)^s.card := by
  let K := 1+b^2-2*b*v
  let e (j : ι) := 2 * (((1-b*v)*(r j-1) - b*(x j-v))/K)
  have hsum : ∑ j ∈ s, e j = 0 := by
    simp [e, div_eq_mul_inv, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_sub_distrib,
      hrsum, hxsum, nsmul_eq_mul]
  calc
    _ ≤ ∏ j ∈ s, (K * Real.exp (e j)) := by
      refine Finset.prod_le_prod (fun j hj => ?_) (fun j hj => ?_)
      · have := (abs_le.mp (hx j hj)).2
        nlinarith [sq_nonneg (r j-b), mul_nonneg (mul_nonneg hb (hr j hj)) (sub_nonneg.mpr this)]
      · exact median_product_majorant hb hb' hv (hr j hj) (hx j hj)
    _ = _ := by rw [Finset.prod_mul_distrib, ← Real.exp_sum, hsum]; simp [K]

/-- Product bound at a nonnegative real mark in centered complex coordinates.
At zero sites the product `‖z j‖ * x j` imposes no direction. -/
theorem median_product_real_mark {ι : Type*} (s : Finset ι) (z : ι → ℂ) (x : ι → ℝ)
    {a t v : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : a/t ≤ 6/25) (hv : |v| ≤ 1/100)
    (hx : ∀ j ∈ s, |x j| ≤ 1) (hproj : ∀ j ∈ s, ‖z j‖ * x j = (z j).re)
    (hrsum : ∑ j ∈ s, ‖z j‖ = s.card*t) (hxsum : ∑ j ∈ s, x j = s.card*v) :
    (∏ j ∈ s, dist (a : ℂ) (z j))^2 ≤ (t^2+a^2-2*t*a*v)^s.card := by
  let r (j : ι) := ‖z j‖ / t
  let b := a/t
  let D (j : ι) := r j^2 + b^2 - 2*b*r j*x j
  have hbound : ∏ j ∈ s, D j ≤ (1+b^2-2*b*v)^s.card := by
    apply median_product_from_moments s r x (div_nonneg ha ht.le) hb hv
      (fun j _ => div_nonneg (norm_nonneg _) ht.le) hx _ hxsum
    simp [r, div_eq_mul_inv, ← Finset.sum_mul, hrsum, ht.ne']
  have hdist (j : ι) (hj : j ∈ s) : dist (a : ℂ) (z j)^2 = t^2*D j := by
    rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
    simp only [Complex.normSq_ofReal, Complex.normSq_eq_norm_sq (z j), Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.conj_re]
    rw [← hproj j hj]
    dsimp [D,r,b]
    field_simp
    ring
  calc
    _ = ∏ j ∈ s, (t^2 * D j) := by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl hdist
    _ ≤ (t^2)^s.card * (1+b^2-2*b*v)^s.card := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      exact mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by rw [← mul_pow]; congr 1; dsimp [b]; field_simp

/-- The degree-149 scalar certificate on actual complex roots in normalized
median coordinates, including its closed right endpoint. -/
theorem degree149_median_product_normalized (z : Fin 149 → ℂ) (i : Fin 149) {a : ℝ}
    (ha : 0 ≤ a) (hb : a ≤ 237/1000) (hmark : z i = (a : ℂ))
    (hsum : ∑ j, ‖z j‖ = 149)
    (hm : ∀ c : ℂ, (∑ j, ‖z j‖) ≤ ∑ j, dist (z j) c) :
    (∏ j ∈ Finset.univ.erase i, dist (z i) (z j))^2 < (149 : ℝ)^2 := by
  classical
  let S := Finset.univ.erase i
  let t := (149-a)/148
  have hcard : S.card = 148 := by simp [S]
  have ht : 1 ≤ t := by dsimp [t]; linarith
  have htpos : 0 < t := by linarith
  obtain ⟨x,hx,hproj,hxsum⟩ := median_directions z (by simpa [dist_eq_norm] using hm)
  let v := -(x i)/148
  have hv : |v| ≤ 1/100 := by
    dsimp [v]; rw [abs_div, abs_neg]; norm_num; linarith [hx i]
  have hzsum := Finset.sum_erase_add Finset.univ (fun j => ‖z j‖) (Finset.mem_univ i)
  rw [hsum,hmark,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha] at hzsum
  change (∑ j ∈ S, ‖z j‖) + a = 149 at hzsum
  have hxs := Finset.sum_erase_add Finset.univ x (Finset.mem_univ i)
  rw [hxsum] at hxs
  change (∑ j ∈ S, x j) + x i = 0 at hxs
  have hp := median_product_real_mark S z x htpos ha
    (by rw [div_le_iff₀ htpos]; linarith) hv (fun j _ => hx j)
    (fun j _ => by
      by_cases hj : z j = 0
      · simp [hj]
      · rw [hproj j hj, mul_comm, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hj)])
    (by rw [hcard]; change (∑ j ∈ S, ‖z j‖) = 148*((149-a)/148); linarith only [hzsum])
    (by rw [hcard]; change (∑ j ∈ S, x j) = 148*(-(x i)/148); linarith only [hxs])
  rw [hcard] at hp
  change (∏ j ∈ S, dist (z i) (z j))^2 < _
  rw [hmark]
  apply hp.trans_lt
  apply lt_of_le_of_lt _ (degree149_scalar_envelope ha hb)
  have hbase : t^2+a^2-2*t*a*v ≤ t^2+a^2+2*t*a/148 := by
    have hxi := (abs_le.mp (hx i)).2
    dsimp [v]
    nlinarith only [mul_nonneg (mul_nonneg htpos.le ha) (sub_nonneg.mpr hxi)]
  have hbasepos : 0 ≤ t^2+a^2-2*t*a*v := by
    have hv1 := (abs_le.mp hv).2
    nlinarith only [sq_nonneg (t-a), mul_nonneg (mul_nonneg htpos.le ha)
      (show 0 ≤ 1-v by linarith only [hv1])]
  refine pow_le_pow_left₀ hbasepos (hbase.trans_eq ?_) 148
  dsimp only [t]
  ring

end Borcea
