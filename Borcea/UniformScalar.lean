import Borcea.MedianProduct
import Borcea.Monotonicity
import Borcea.Normalization

namespace Borcea

/-- The product estimate on the unmarked sites in an arbitrary rotation.
The point of evaluation `a` can differ from the marked site. -/
theorem largeDegree_scalar_quadratic {n : ℕ} (hn : 149 ≤ n) (z : Fin n → ℂ) (i : Fin n)
    {a : ℝ} (ha : 0 ≤ a) (hamax : a ≤ 6/25)
    (hrsum : (∑ j ∈ Finset.univ.erase i, ‖z j‖) + a = n)
    (hm : ∀ d : ℂ, (∑ j, ‖z j‖) ≤ ∑ j, dist (z j) d) :
    (∏ j ∈ Finset.univ.erase i, dist (a : ℂ) (z j)) ^ 2 ≤
      (((n : ℝ)^2 + (((n : ℝ)-1)^2-1)*a^2) / ((n : ℝ)-1)^2)^(n-1) := by
  classical
  let S := (Finset.univ : Finset (Fin n)).erase i
  let m : ℝ := S.card
  have hmdeg : m = (n : ℝ)-1 := by
    dsimp [m,S]; rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, Nat.cast_sub (by omega), Nat.cast_one]
  have hn' : (149 : ℝ) ≤ n := by exact_mod_cast hn
  have hmge : 148 ≤ m := by linarith
  have hmp : 0 < m := by linarith
  let t := ((n : ℝ)-a)/m
  have ht : 1 ≤ t := by
    change 1 ≤ ((n : ℝ)-a)/m; rw [le_div_iff₀ hmp]; linarith
  have htpos : 0 < t := by linarith
  obtain ⟨x,hx,hxproj,hxs⟩ := median_directions z (by simpa [dist_eq_norm] using hm)
  let v := -(x i)/m
  have hv : |v| ≤ 1/100 := by
    dsimp [v]; rw [abs_div, abs_neg, abs_of_pos hmp, div_le_iff₀ hmp]; linarith [hx i]
  have hxtot := Finset.sum_erase_add Finset.univ x (Finset.mem_univ i)
  rw [hxs] at hxtot
  have hb := median_product_real_mark S z x htpos ha
    (by rw [div_le_iff₀ htpos]; linarith) hv (fun j _ => hx j)
    (fun j _ => by
      by_cases hj : z j = 0
      · simp [hj]
      · rw [hxproj j hj, mul_comm, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hj)])
    (by change (∑ j ∈ S, ‖z j‖) = m * (((n : ℝ)-a)/m)
        rw [mul_comm m, div_mul_cancel₀ _ hmp.ne']
        dsimp [S]; linarith)
    (by change (∑ j ∈ S, x j) = m * (-x i/m)
        rw [mul_comm m, div_mul_cancel₀ _ hmp.ne']
        dsimp [S]; linarith)
  have hbpos : 0 ≤ t^2+a^2-2*t*a*v := by
    have hv1 := (abs_le.mp hv).2
    nlinarith [sq_nonneg (t-a), mul_nonneg (mul_nonneg htpos.le ha) (show 0 ≤ 1-v by linarith)]
  have hup : t^2+a^2-2*t*a*v ≤ t^2+a^2+2*t*a/m := by
    dsimp [v]
    have hxi := mul_le_mul_of_nonneg_left (abs_le.mp (hx i)).2
      (show 0 ≤ 2*t*a/m by positivity)
    linarith only [show 2*t*a/m*(x i) = -(2*t*a*(-x i/m)) by ring, hxi]
  have hnorm : t^2+a^2+2*t*a/m = ((n : ℝ)^2 + (m^2-1)*a^2)/m^2 := by
    dsimp [t]
    field_simp; ring
  have hc : S.card = n - 1 := by simp [S]
  rw [← hmdeg, ← hc]
  exact hb.trans (pow_le_pow_left₀ hbpos (hup.trans_eq hnorm) _)

/-- A degree-independent cap on the above quadratic envelope on the uniform
scalar disk, also used on the boundary in the maximum-modulus argument. -/
theorem largeDegree_scalar_product_bound {n : ℕ} (hn : 149 ≤ n) (z : Fin n → ℂ) (i : Fin n)
    {a : ℝ} (ha : 0 ≤ a) (har : ((n : ℝ)-1)*a^2 ≤ 7)
    (hrsum : (∑ j ∈ Finset.univ.erase i, ‖z j‖) + a = n)
    (hm : ∀ d : ℂ, (∑ j, ‖z j‖) ≤ ∑ j, dist (z j) d) :
    (∏ j ∈ Finset.univ.erase i, dist (a : ℂ) (z j)) ^ 2 ≤ (Real.exp 5)^2 := by
  let m : ℝ := n-1
  have hn' : (149 : ℝ) ≤ n := by exact_mod_cast hn
  have hmge : 148 ≤ m := by dsimp [m]; linarith
  have hmp : 0 < m := by linarith
  have hma : m*a^2 ≤ 7 := har
  have hamax : a ≤ 6/25 := by
    have hsq : 148*a^2 ≤ 7 := (mul_le_mul_of_nonneg_right hmge (sq_nonneg _)).trans hma
    by_contra! h
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6/25) h.le 2]
  have hb := largeDegree_scalar_quadratic hn z i ha hamax hrsum hm
  have hbasepos : 0 ≤ ((n : ℝ)^2 + (m^2-1)*a^2)/m^2 := by
    exact div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (by nlinarith [sq_nonneg (m-1)])
      (sq_nonneg _))) (sq_nonneg _)
  have hnorm : ((n : ℝ)^2 + (m^2-1)*a^2)/m^2 = 1+2/m+(1/m)^2+a^2-(a/m)^2 := by
    rw [show (n : ℝ) = m+1 by dsimp [m]; ring]; field_simp; ring
  have hone : (1/m)^2 ≤ 1/m := by
    have h := (div_le_one hmp).mpr (show 1 ≤ m by linarith)
    nlinarith [mul_nonneg (show 0 ≤ 1/m by positivity) (sub_nonneg.mpr h)]
  have hma' : a^2 ≤ 7/m := (le_div_iff₀ hmp).mpr (by linarith)
  have hall : ((n : ℝ)^2 + (m^2-1)*a^2)/m^2 ≤ 1+10/m := by
    rw [hnorm]
    rw [show (10 : ℝ)/m = 2/m + 1/m + 7/m by ring]
    linarith [sq_nonneg (a/m)]
  calc
    _ ≤ _ := hb
    _ ≤ (1+10/m)^(n-1) := pow_le_pow_left₀ hbasepos hall _
    _ ≤ (Real.exp (10/m))^(n-1) := pow_le_pow_left₀ (by positivity)
      (by linarith [Real.add_one_le_exp (10/m)]) _
    _ = (Real.exp 5)^2 := by
      rw [← Real.exp_nat_mul, Nat.cast_sub (by omega), Nat.cast_one]
      change Real.exp (m * (10/m)) = (Real.exp 5)^2
      rw [mul_comm m, div_mul_cancel₀ _ hmp.ne', show (10:ℝ)=5+5 by norm_num, Real.exp_add, sq]

theorem exp_five_lt_149 : Real.exp 5 < 149 := by
  have h := pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_d9.le 5
  rw [← Real.exp_nat_mul] at h
  norm_num at h ⊢; linarith

/-- A scalar inner disk in every degree from 149. The radius condition is
`(n-1) a² ≤ 7` in the normalized median coordinates of the manuscript. -/
theorem largeDegree_scalar_product {n : ℕ} (hn : 149 ≤ n) (z : Fin n → ℂ) (i : Fin n)
    {a : ℝ} (ha : 0 ≤ a) (har : ((n : ℝ)-1)*a^2 ≤ 7) (hmark : z i = (a : ℂ))
    (hsum : (∑ j, ‖z j‖) = n)
    (hm : ∀ d : ℂ, (∑ j, ‖z j‖) ≤ ∑ j, dist (z j) d) :
    (∏ j ∈ Finset.univ.erase i, dist (z i) (z j)) ^ 2 < (n : ℝ)^2 := by
  have hrsum := Finset.sum_erase_add Finset.univ (fun j => ‖z j‖) (Finset.mem_univ i)
  rw [hsum, hmark, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha] at hrsum
  rw [hmark]
  exact (largeDegree_scalar_product_bound hn z i ha har hrsum hm).trans_lt
    (pow_lt_pow_left₀ (exp_five_lt_149.trans_le (by exact_mod_cast hn)) (Real.exp_nonneg _) (by decide))

/-- The uniform inner-disk result in the original coordinates for all p ≥ 1. -/
theorem largeDegree_scalar_markedBound {n : ℕ} (hn : 149 ≤ n)
    (z : Fin n → ℂ) (i : Fin n) (c : ℂ)
    (hm : ∀ d : ℂ, (∑ j, dist (z j) c) ≤ ∑ j, dist (z j) d)
    (hnear : ((n : ℝ)-1) * dist (z i) c ^ 2 ≤ 7 * ((∑ j, dist (z j) c) / n) ^ 2)
    {p : ℝ} (hp : 1 ≤ p) : MarkedBound p z i := by
  apply MarkedBound.mono (p := 1) _ (by norm_num) hp
  let r := (∑ j, dist (z j) c) / n
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hn' : (149 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hrs : (∑ j, dist (z j) c) = (n : ℝ)*r := by
    dsimp [r]; field_simp
  change ((n : ℝ)-1)*dist (z i) c ^ 2 ≤ 7*r^2 at hnear
  rcases hr.eq_or_lt with hzero | hpos
  · have hδ : dist (z i) c = 0 := by
      by_contra hd
      have hh := mul_pos (show 0 < (n : ℝ)-1 by linarith) (sq_pos_of_ne_zero hd)
      nlinarith [hnear]
    apply markedBound_of_near_median hn z i c hm
    rw [hδ,mul_zero]
    exact mul_nonneg (by norm_num) hr
  · obtain ⟨y,hy,hsum,hmedian,hdist⟩ := normalize_at_mark z i c hpos hrs hm
    have hdisk : ((n : ℝ)-1)*(dist (z i) c/r)^2 ≤ 7 := by
      rw [div_pow, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hpos)]
      exact hnear
    exact markedBound_of_normalized_product (by omega) z y i c hpos hrs hm hdist
      (largeDegree_scalar_product hn y i (div_nonneg dist_nonneg hr) hdisk hy hsum hmedian).le

end Borcea
