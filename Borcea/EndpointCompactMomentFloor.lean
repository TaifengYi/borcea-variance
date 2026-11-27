import Borcea.EndpointCompactAdaptiveMoments

namespace Borcea
open BorceaVariance

private theorem critical_budget_for_floor {m : ℕ} (hm : 0<m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    (∑ j,‖ζ j‖)≤m ∧ ∀ j, 1<‖(a:ℂ)-ζ j‖ := by
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have h := critical_convex_average (by omega : 2 ≤ m+1) z
    (convexOn_norm (convex_univ : Convex ℝ (Set.univ : Set ℂ)))
    (fun _ => Set.mem_univ _) (Set.mem_univ _) norm_zero
  rw [v.total,div_self (by positivity),←hζ] at h
  refine ⟨by simpa only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,Multiset.map_coe,Multiset.sum_coe,
    List.map_ofFn,List.sum_ofFn,Function.comp_def,div_le_one hmR] using h,?_⟩
  intro j
  have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ]; simp
  simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)

/-- Low drift makes the triangle bound for the critical first moment
nearly an equality, forcing large reciprocal mass below radius 1.9. -/
theorem EndpointViolation.compact_triangle_slack {m : ℕ} (hm : 0<m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    :
    let q := reciprocalFamily a ζ
    let U := ∑ j, ‖q j‖
    ((m:ℝ)-U)*((m:ℝ)-a*U) ≤ a*(m:ℝ)*(∑ j,(q j).re) := by
  let q := reciprocalFamily a ζ
  let y j := ‖q j‖
  let R := ∑ j,(q j).re
  let U := ∑ j,y j
  let W := ∑ j,(y j)^2
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  obtain ⟨hζs,hfar⟩ := critical_budget_for_floor hm v ζ hζ
  have hq j : y j≤1 := by
    change ‖((a:ℂ)-ζ j)⁻¹‖≤1
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (hfar j).le
  have hf (j : Fin m) : (a:ℂ)-ζ j ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans (hfar j))
  have hpt j : (1-a*y j)*(1-y j) ≤ ‖ζ j‖-(1-a*(q j).re) := by
    have hid := reciprocal_product_identity a ζ hf j
    change ζ j*q j=(a:ℂ)*q j-1 at hid
    have hre := Complex.re_le_norm (-(ζ j*q j))
    rw [norm_neg,norm_mul,hid,Complex.neg_re,Complex.sub_re,Complex.mul_re] at hre
    simp only [Complex.one_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hre
    change _ ≤ ‖ζ j‖*y j at hre
    have hmul : 1 ≤ (a+‖ζ j‖)*y j := by
      have hn : ‖(a:ℂ)-ζ j‖*y j=1 := by change ‖(a:ℂ)-ζ j‖*‖((a:ℂ)-ζ j)⁻¹‖=_; rw [norm_inv,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hf j))]
      have htri := norm_sub_le (a:ℂ) (ζ j)
      rw [Complex.norm_real,Real.norm_of_nonneg v.radius_pos.le] at htri
      exact hn ▸ mul_le_mul_of_nonneg_right htri (norm_nonneg _)
    nlinarith only [mul_le_mul_of_nonneg_right hmul (sub_nonneg.mpr (hq j)),hre,
      mul_nonneg (norm_nonneg (ζ j)) (sq_nonneg (1-y j))]
  have he j : (1-a*y j)*(1-y j) = 1-(1+a)*y j+a*y j^2 := by ring
  have ht := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hpt j)
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at ht
  change (m:ℝ)-(1+a)*U+a*W ≤ (∑ j,‖ζ j‖)-((m:ℝ)-a*R) at ht
  have hcs := sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=y)
  simp only [Finset.card_univ,Fintype.card_fin] at hcs
  change U^2≤(m:ℝ)*W at hcs
  nlinarith only [mul_le_mul_of_nonneg_left ht hmR.le,mul_le_mul_of_nonneg_left hζs hmR.le,
    mul_le_mul_of_nonneg_left hcs v.radius_pos.le]

/-- Low drift makes the triangle bound for the critical first moment
nearly an equality, forcing large reciprocal mass below radius 1.9. -/
theorem EndpointViolation.compact_near_unit_floor {m : ℕ} (hm : 0<m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a≤19/10) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hd : (mean (reciprocalFamily a ζ)).re≤1/500) :
    (m:ℝ) ≤ 4*(∑ j, ‖reciprocalFamily a ζ j‖^2) := by
  let q := reciprocalFamily a ζ
  let y j := ‖q j‖
  let R := ∑ j,(q j).re
  let U := ∑ j,y j
  let W := ∑ j,(y j)^2
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have slack := v.compact_triangle_slack hm ζ hζ
  change ((m:ℝ)-U)*((m:ℝ)-a*U) ≤ a*(m:ℝ)*R at slack
  change R/(m:ℝ)≤1/500 at hd
  have hR := (div_le_iff₀ hmR).mp hd
  have hcs := sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=y)
  simp only [Finset.card_univ,Fintype.card_fin] at hcs
  change U^2≤(m:ℝ)*W at hcs
  have hU : (m:ℝ)/2 ≤ U := by
    by_contra! h
    have hA : (m:ℝ)-a*U ≥ (m:ℝ)/20 := by
      nlinarith only [mul_le_mul_of_nonneg_left h.le v.radius_pos.le,
        mul_le_mul_of_nonneg_right ha hmR.le]
    have hl := mul_le_mul (show (m:ℝ)/2≤(m:ℝ)-U by linarith) hA
      (show 0≤(m:ℝ)/20 by positivity) (show 0≤(m:ℝ)-U by linarith)
    nlinarith only [hl,slack,
      mul_le_mul_of_nonneg_left hR (mul_nonneg hmR.le v.radius_pos.le),
      mul_le_mul_of_nonneg_right ha (sq_nonneg (m:ℝ)),sq_pos_of_pos hmR]
  apply (mul_le_mul_iff_right₀ hmR).mp
  nlinarith only [hcs,pow_le_pow_left₀ (show 0≤(m:ℝ)/2 by positivity) hU 2]

/-- Almost all the reciprocal mass survives at small radii when the drift
is at most one five-hundredth. -/
theorem EndpointViolation.compact_tenth_mass_floor {m : ℕ} (hm : 0<m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a≤1/10) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hd : (mean (reciprocalFamily a ζ)).re≤1/500) :
    (m:ℝ) ≤ (101/100)*(∑ j, ‖reciprocalFamily a ζ j‖^2) := by
  let q := reciprocalFamily a ζ
  let U := ∑ j,‖q j‖
  let R := ∑ j,(q j).re
  let W := ∑ j,‖q j‖^2
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have slack := v.compact_triangle_slack hm ζ hζ
  change ((m:ℝ)-U)*((m:ℝ)-a*U) ≤ a*(m:ℝ)*R at slack
  change R/(m:ℝ)≤1/500 at hd
  have hR := (div_le_iff₀ hmR).mp hd
  have hcs := sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun j => ‖q j‖)
  simp only [Finset.card_univ,Fintype.card_fin] at hcs
  change U^2≤(m:ℝ)*W at hcs
  have hU : (997/1000)*(m:ℝ)≤U := by
    by_contra! h
    have hA : (9/10)*(m:ℝ) ≤ (m:ℝ)-a*U := by
      nlinarith only [mul_le_mul_of_nonneg_left (show U≤(m:ℝ) by linarith only [h,hmR]) v.radius_pos.le,
        mul_le_mul_of_nonneg_right ha hmR.le]
    have hl := mul_le_mul (show (3/1000)*(m:ℝ)≤(m:ℝ)-U by linarith only [h]) hA
      (show 0≤(9/10)*(m:ℝ) by positivity) (show 0≤(m:ℝ)-U by linarith only [h,hmR])
    nlinarith only [hl,slack,mul_le_mul_of_nonneg_left hR (mul_nonneg hmR.le v.radius_pos.le),
      mul_le_mul_of_nonneg_right ha (sq_nonneg (m:ℝ)),sq_pos_of_pos hmR]
  apply (mul_le_mul_iff_right₀ hmR).mp
  nlinarith only [hcs,pow_le_pow_left₀ (show 0≤(997/1000)*(m:ℝ) by positivity) hU 2,sq_nonneg (m:ℝ)]

/-- Negative real parts of reciprocal roots can occur only beyond the
vertical line through the marked root. -/
theorem EndpointViolation.compact_signed_square_floor {m : ℕ} (hm : 0<m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {d c K : ℝ} (hc : 0≤c) (hd0 : 0≤d) (hK : 0≤K) (hak : (c+d)*a^2 ≤ a-1) (hs : 1≤K*(a*c^2+(c+d)^2))
    (hd : (mean (reciprocalFamily a ζ)).re≤d) :
    (m:ℝ) ≤ K*(∑ j, ‖reciprocalFamily a ζ j‖^2) := by
  let q := reciprocalFamily a ζ
  let U j := max (q j).re 0
  let D j := U j-(q j).re
  let W := ∑ j,‖q j‖^2
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hp := v.radius_pos
  obtain ⟨hζs,hfar⟩ := critical_budget_for_floor hm v ζ hζ
  have he j : (a:ℂ)-ζ j ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans (hfar j))
  have hneg j : Real.sqrt a*D j ≤ Real.sqrt ‖ζ j‖*D j := by
    by_cases hj : 0≤(q j).re
    · simp [D,U,max_eq_left hj]
    have hr : a≤‖ζ j‖ := by
      by_contra! h
      apply hj
      change 0≤(((a:ℂ)-ζ j)⁻¹).re
      rw [Complex.inv_re,Complex.sub_re,Complex.ofReal_re]
      positivity [show 0<a-(ζ j).re by linarith [Complex.re_le_norm (ζ j)],Complex.normSq_pos.mpr (he j)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hr) (sub_nonneg.mpr (le_max_left _ _))
  have hn := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hneg j)
  rw [←Finset.mul_sum] at hn
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => Real.sqrt ‖ζ j‖) D
  simp only [Real.sq_sqrt (norm_nonneg _)] at hcs
  have hl := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => reciprocal_positive_real a hp (ζ j) (he j))
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hl
  change (m:ℝ)*a-(∑ j,‖ζ j‖)≤a^2*(∑ j,U j) at hl
  change (∑j,(q j).re)/(m:ℝ)≤d at hd
  have hR := (div_le_iff₀ hmR).mp hd
  have hD : c*(m:ℝ) ≤ ∑ j,D j := by
    change _ ≤ ∑ j,(U j-(q j).re)
    rw [Finset.sum_sub_distrib]
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hp)).mp
    nlinarith only [hl,hζs,mul_le_mul_of_nonneg_left hR (sq_nonneg a),mul_le_mul_of_nonneg_right hak hmR.le]
  have h0 : 0≤∑ j,D j := Finset.sum_nonneg (fun j _ => sub_nonneg.mpr (le_max_left _ _))
  have hsq := ((pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) h0) hn 2).trans hcs).trans
    (mul_le_mul_of_nonneg_right hζs (Finset.sum_nonneg (fun j _ => sq_nonneg (D j))))
  rw [mul_pow,Real.sq_sqrt hp.le] at hsq
  have he' := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hc hmR.le) hD 2) hp.le).trans hsq
  have hP : (c+d)*(m:ℝ) ≤ ∑ j,U j := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hp)).mp
    nlinarith only [hl,hζs,mul_le_mul_of_nonneg_right hak hmR.le]
  have hpCS := sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=U)
  simp only [Finset.card_univ,Fintype.card_fin] at hpCS
  have hpe := (pow_le_pow_left₀ (mul_nonneg (add_nonneg hc hd0) hmR.le) hP 2).trans hpCS
  have hat (j : Fin m) : (D j)^2+(U j)^2≤‖q j‖^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (q j)) 2
    rw [sq_abs] at h
    rcases le_total 0 (q j).re with h0|h0
    · simpa [U,D,max_eq_left h0] using h
    · simpa [U,D,max_eq_right h0] using h
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hat j)
  rw [Finset.sum_add_distrib] at hsum
  have both := (add_le_add he' hpe).trans (by simpa only [mul_add] using mul_le_mul_of_nonneg_left hsum hmR.le)
  apply (mul_le_mul_iff_right₀ hmR).mp
  nlinarith only [mul_le_mul_of_nonneg_left both hK,mul_le_mul_of_nonneg_right hs (sq_nonneg (m:ℝ))]

/-- Negative real parts of reciprocal roots can occur only beyond the
vertical line through the marked root. -/
theorem EndpointViolation.compact_negative_reciprocal_floor {m : ℕ} (hm : 0<m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {d c K : ℝ} (hc : 0≤c) (hK : 0≤K) (hak : (c+d)*a^2 ≤ a-1) (hs : 1≤K*a*c^2)
    (hd : (mean (reciprocalFamily a ζ)).re≤d) :
    (m:ℝ) ≤ K*(∑ j, ‖reciprocalFamily a ζ j‖^2) := by
  by_cases hh : 0≤d
  · apply v.compact_signed_square_floor hm ζ hζ hc hh hK hak _ hd
    nlinarith only [hs,mul_nonneg hK (sq_nonneg (c+d))]
  · obtain ⟨_,_,h,_,_,_,_⟩ := v.gaussian_reciprocal_moments hm ζ hζ
    change 0≤(∑j, reciprocalFamily a ζ j).re at h
    rw [Complex.re_sum] at h
    have hp : 0<(m:ℝ) := by exact_mod_cast hm
    change (∑j,(reciprocalFamily a ζ j).re)/(m:ℝ)≤d at hd
    exact False.elim (hh ((div_nonneg h hp.le).trans hd))

theorem EndpointViolation.compact_slack_floor {m : ℕ} (hm : 0<m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {d c K : ℝ} (hc : 0≤c) (h1 : c≤1) (ha : a*c≤1) (hK : 0≤K)
    (hprod : a*d < (1-c)*(1-a*c)) (hscale : 1≤K*c^2)
    (hd : (mean (reciprocalFamily a ζ)).re ≤ d) : (m:ℝ)≤K*(∑ j,‖reciprocalFamily a ζ j‖^2) := by
  let q := reciprocalFamily a ζ
  let U := ∑ j,‖q j‖
  let R := ∑ j,(q j).re
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have h := v.compact_triangle_slack hm ζ hζ
  change ((m:ℝ)-U)*((m:ℝ)-a*U)≤a*(m:ℝ)*R at h
  change R/(m:ℝ)≤d at hd
  have hr := (div_le_iff₀ hmR).mp hd
  have hU : c*(m:ℝ)≤U := by
    by_contra! hu
    have l : (1-c)*(m:ℝ) ≤ (m:ℝ)-U := by linarith only [hu]
    have r : (1-a*c)*(m:ℝ) ≤ (m:ℝ)-a*U := by nlinarith only [mul_le_mul_of_nonneg_left hu.le v.radius_pos.le]
    have H := mul_le_mul l r (mul_nonneg (sub_nonneg.mpr ha) hmR.le)
      ((mul_nonneg (sub_nonneg.mpr h1) hmR.le).trans l)
    nlinarith only [H,h,mul_lt_mul_of_pos_right hprod (sq_pos_of_pos hmR),
      mul_le_mul_of_nonneg_left hr (mul_nonneg v.radius_pos.le hmR.le)]
  have hcs := sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun j => ‖q j‖)
  simp only [Finset.card_univ,Fintype.card_fin] at hcs
  have hn := (pow_le_pow_left₀ (mul_nonneg hc hmR.le) hU 2).trans hcs
  apply (mul_le_mul_iff_right₀ hmR).mp
  nlinarith only [mul_le_mul_of_nonneg_left hn hK,mul_le_mul_of_nonneg_right hscale (sq_nonneg (m:ℝ))]

end Borcea
