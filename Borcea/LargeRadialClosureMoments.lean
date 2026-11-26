import Borcea.ExteriorPositive

namespace Borcea

/-- Tangent to the weighted square at 39/40, applied to one critical point.
Clearing the radius denominators permits direct summation. -/
private theorem radial_moment_tangent {a : ℝ} (ha : 6 ≤ a) (w : ℂ)
    (hd : 1 ≤ ‖(a:ℂ)-w‖) :
    let q := ((a:ℂ)-w)⁻¹
    2*(39/40)*a*(1-a*q.re) ≤ a^2*‖q‖^2 + 1 + (1+a*(39/40)^2)*‖w‖ := by
  let q := ((a:ℂ)-w)⁻¹
  let D := ‖(a:ℂ)-w‖
  have hD : 1 ≤ D := hd
  have hp : 0 < D := by linarith
  have hden : (a:ℂ)-w ≠ 0 := norm_ne_zero_iff.mp hp.ne'
  have hq : ‖q‖ = D⁻¹ := norm_inv _
  have hq1 : ‖q‖≤1 := hq ▸ inv_le_one_of_one_le₀ hD
  have hqd : D*‖q‖=1 := by rw [hq,mul_inv_cancel₀ hp.ne']
  have hcomp : 1-(a:ℂ)*q = -(w*q) := by dsimp [q]; field_simp; ring
  have hlin := Complex.re_le_norm (1-(a:ℂ)*q)
  rw [hcomp,norm_neg,norm_mul] at hlin
  have hre : (1-(a:ℂ)*q).re = 1-a*q.re := by simp [Complex.mul_re]
  rw [← hcomp,hre] at hlin
  have hac : ‖(a:ℂ)‖ = a := by simp [abs_of_nonneg (by linarith : 0≤a)]
  have ht : ‖w‖ ≤ a+D := by
    have h := norm_sub_le (a:ℂ) ((a:ℂ)-w)
    simpa only [sub_sub_cancel,hac,D] using h
  have h : a ≤ D+‖w‖ := by
    have hh := norm_sub_norm_le (a:ℂ) w
    rw [hac] at hh
    change a ≤ ‖(a:ℂ)-w‖+‖w‖; linarith
  have hsecond : ‖w‖*‖q‖^2 ≤ a*‖q‖^2+‖q‖ := by
    nlinarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg ‖q‖),
      congrArg (fun x => x*‖q‖) hqd]
  have hfirst : a*‖q‖ ≤ 1+‖w‖ := by
    nlinarith only [mul_le_mul_of_nonneg_right h (norm_nonneg q),hqd,
      mul_le_mul_of_nonneg_left hq1 (norm_nonneg w)]
  have htangent : 2*(39/40)*(1-a*q.re) ≤
      a*‖q‖^2 + ‖q‖ +(39/40)^2*‖w‖ := by
    nlinarith only [mul_nonneg (norm_nonneg w) (sq_nonneg (‖q‖-39/40)),hsecond,hlin]
  dsimp only
  change 2*(39/40)*a*(1-a*q.re) ≤ a^2*‖q‖^2 + 1 + (1+a*(39/40)^2)*‖w‖
  nlinarith only [mul_le_mul_of_nonneg_left htangent (by linarith : 0≤a),hfirst]

private theorem radial_moment_sum {a : ℝ} (ha : 6 ≤ a) (s : Multiset ℂ)
    (hsep : ∀ w ∈ s, 1 ≤ ‖(a:ℂ)-w‖) :
    let q := fun w : ℂ => ((a:ℂ)-w)⁻¹
    2*(39/40)*a*((s.card:ℝ)-a*(s.map (fun w => (q w).re)).sum) ≤
      a^2*(s.map (fun w => ‖q w‖^2)).sum + s.card + (1+a*(39/40)^2)*(s.map norm).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons w s ih =>
    have h := radial_moment_tangent ha w (hsep _ (Multiset.mem_cons_self _ _))
    have hi := ih (fun v hv => hsep v (Multiset.mem_cons_of_mem hv))
    dsimp only at h hi ⊢
    simp only [Multiset.card_cons,Nat.cast_add,Nat.cast_one,Multiset.map_cons,Multiset.sum_cons]
    linarith only [h,hi]

/-- The remaining low-drift radial sector has at least 0.6172 K
reciprocal-square mass and less than 9.5 percent imaginary-square mass.
This bound uses no finite subdivisions. -/
theorem exterior_low_drift_sector {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) {a : ℝ}
    (ha : 6 ≤ a) (ht : ∑ j, ‖z j‖ = n)
    (hsep : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (a:ℂ) w)
    (hdrift : ((rootPoly z).derivative.roots.map (fun w => (((a:ℂ)-w)⁻¹).re)).sum ≤
      (((n:ℝ)-1)/a)/40) :
    let K := ((n:ℝ)-1)/a
    let s := (rootPoly z).derivative.roots
    let W := (s.map (fun w => ‖((a:ℂ)-w)⁻¹‖^2)).sum
    let J := (s.map (fun w => (((a:ℂ)-w)⁻¹).im^2)).sum
    (1543/2500)*K < W ∧ J < (19/200)*W := by
  let m := (n:ℝ)-1
  let s := (rootPoly z).derivative.roots
  let W := (s.map (fun w => ‖((a:ℂ)-w)⁻¹‖^2)).sum
  let J := (s.map (fun w => (((a:ℂ)-w)⁻¹).im^2)).sum
  let M := (s.map (fun w => (((a:ℂ)-w)⁻¹).re)).sum
  have hnR : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hm : 0 < m := by dsimp [m]; linarith
  have hap : 0 < a := by linarith
  have hc : (s.card:ℝ) = m := by
    dsimp [s,m]; rw [BorceaVariance.roots_card,Polynomial.natDegree_derivative]
    simp [rootPoly,Nat.cast_sub (by omega : 1 ≤ n)]
  have hnorm := critical_convex_average hn z (convexOn_norm (convex_univ : Convex ℝ (Set.univ : Set ℂ)))
    (fun _ => Set.mem_univ _) (Set.mem_univ _) norm_zero
  rw [ht,div_self (by linarith : (n:ℝ) ≠ 0),div_le_one (by linarith)] at hnorm
  change (s.map norm).sum ≤ m at hnorm
  have h := radial_moment_sum ha s (fun w hw => by
    simpa only [dist_eq_norm] using hsep w (Polynomial.isRoot_of_mem_roots hw))
  change 2*(39/40)*a*((s.card:ℝ)-a*M) ≤ a^2*W+s.card+(1+a*(39/40)^2)*(s.map norm).sum at h
  rw [hc] at h
  change M ≤ m/a/40 at hdrift
  rw [div_div,le_div_iff₀ (mul_pos hap (by norm_num))] at hdrift
  have hbound : (1543/2500)*m < a*W := by
    apply (mul_lt_mul_iff_right₀ hap).mp
    nlinarith only [h,mul_le_mul_of_nonneg_left hdrift hap.le,
      mul_le_mul_of_nonneg_left hnorm (by positivity : 0≤1+a*(39/40:ℝ)^2),
      mul_nonneg (by linarith : 0≤a-6) hm.le,hm]
  have hsmall : (1543/2500)*(m/a) < W := by
    rw [← mul_div_assoc,div_lt_iff₀ hap,mul_comm W]; exact hbound
  change _ < W ∧ J < _
  refine ⟨hsmall,?_⟩
  have hang := (angular_trace_floor hn z hap ht hsep).2
  change a*J ≤ 2*(1+a)*M at hang
  have hJ := Multiset.sum_nonneg (s:=s.map (fun w => (((a:ℂ)-w)⁻¹).im^2)) (fun t ht => by
    obtain ⟨v,_,rfl⟩ := Multiset.mem_map.mp ht; positivity)
  change 0 ≤ J at hJ
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_right ((mul_nonneg hap.le hJ).trans hang) (by linarith : 0 < 2*(1+a))
  have hJ' : 3*J ≤ 7*M := by
    apply (mul_le_mul_iff_right₀ hap).mp
    nlinarith only [hang,mul_nonneg hM (by linarith : 0 ≤ a-6)]
  apply (mul_lt_mul_iff_right₀ hap).mp
  nlinarith only [hbound,mul_le_mul_of_nonneg_left hJ' hap.le,hdrift,hm]

private theorem radial_distance_drift (a : ℝ) (s : Multiset ℂ)
    (hsep : ∀ w ∈ s, 40/39 ≤ ‖(a:ℂ)-w‖) :
    (s.card:ℝ) - a*(s.map (fun w => (((a:ℂ)-w)⁻¹).re)).sum ≤ (39/40)*(s.map norm).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons w s ih =>
    have hd := hsep w (Multiset.mem_cons_self _ _)
    have his := ih (fun w hw => hsep w (Multiset.mem_cons_of_mem hw))
    let q := ((a:ℂ)-w)⁻¹
    have hpos : 0 < ‖(a:ℂ)-w‖ := by linarith
    have he : 1-(a:ℂ)*q = -(w*q) := by dsimp [q]; field_simp [norm_pos_iff.mp hpos]; ring
    have hr := Complex.re_le_norm (1-(a:ℂ)*q)
    change (1-(a:ℂ)*q).re ≤ _ at hr
    conv_rhs at hr => rw [he,norm_neg,norm_mul]
    simp only [Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero] at hr
    have hq : ‖q‖ ≤ 39/40 := by
      dsimp [q]; rw [norm_inv,inv_eq_one_div,div_le_iff₀ hpos]; linarith
    simp only [Multiset.card_cons,Nat.cast_add,Nat.cast_one,Multiset.map_cons,Multiset.sum_cons]
    change (s.card:ℝ)+1-a*(q.re+_) ≤ _
    linarith only [hr,his,mul_le_mul_of_nonneg_left hq (norm_nonneg w)]

/-- Without any angular hypothesis, the high-ratio exterior satisfies the
first-variance bound with a factor 40/39. -/
theorem exterior_critical_distance_40_39 {n : ℕ} (hn : 2 ≤ n)
    (z : Fin n → ℂ) (i : Fin n) {a : ℝ} (ha : 6 ≤ a) (hmark : z i = (a:ℂ))
    (hK : 350 ≤ ((n:ℝ)-1)/a) (ht : ∑ j, ‖z j‖ = n) :
    ∃ w : ℂ, (rootPoly z).derivative.eval w = 0 ∧ dist (z i) w ≤ 40/39 := by
  by_contra! hnone
  let s := (rootPoly z).derivative.roots
  have hnR : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hc : (s.card:ℝ) = (n:ℝ)-1 := by
    dsimp [s]; rw [BorceaVariance.roots_card,Polynomial.natDegree_derivative]
    simp [rootPoly,Nat.cast_sub (by omega : 1 ≤ n)]
  have hnorm := critical_convex_average hn z (convexOn_norm (convex_univ : Convex ℝ (Set.univ : Set ℂ)))
    (fun _ => Set.mem_univ _) (Set.mem_univ _) norm_zero
  rw [ht,div_self (by linarith : (n:ℝ) ≠ 0),div_le_one (by linarith)] at hnorm
  change (s.map norm).sum ≤ (n:ℝ)-1 at hnorm
  have h := radial_distance_drift a s (fun w hw => by
    simpa only [hmark,dist_eq_norm] using (hnone w (Polynomial.isRoot_of_mem_roots hw)).le)
  rw [hc] at h
  obtain ⟨w,hw,hd⟩ := exterior_positive_drift hn z i ha hmark hK ht (by
    rw [div_div,div_le_iff₀ (mul_pos (by linarith : 0<a) (by norm_num))]
    change (n:ℝ)-1 ≤ (s.map (fun w => (((a:ℂ)-w)⁻¹).re)).sum * _
    linarith only [h,hnorm])
  linarith [hnone w hw]

end Borcea