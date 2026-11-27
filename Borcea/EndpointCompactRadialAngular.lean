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
theorem EndpointViolation.compact_radial_angular_slack {m : ℕ} (hm : 0<m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    :
    let q := reciprocalFamily a ζ
    let U := ∑ j, ‖q j‖
    ((m:ℝ)-U)*((m:ℝ)-a*U) + (a^2/(2*(1+a)))*(m:ℝ)*(∑j,(q j).im^2) ≤ a*(m:ℝ)*(∑ j,(q j).re) := by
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
  let k := a^2/(2*(1+a))
  have hk : k*(2*(1+a))=a^2 := by dsimp [k];field_simp [show 1+a≠0 by linarith only [v.radius_pos]]
  have hpt j : (1-a*y j)*(1-y j)+k*(q j).im^2 ≤ ‖ζ j‖-(1-a*(q j).re) := by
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
    let w := (a:ℂ)*q j-1
    have hn : ‖w‖=‖ζ j‖*y j := by change ‖(a:ℂ)*q j-1‖=‖ζ j‖*‖q j‖; rw [← norm_mul, hid]
    have h0 : 0≤‖w‖-(1-a*(q j).re) := by rw [hn];linarith only [hre]
    have hh : ‖w‖+(1-a*(q j).re)≤2*(1+a) := by
      have tri := norm_sub_le ((a:ℂ)*q j) 1
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg v.radius_pos.le,norm_one] at tri
      have habs := Complex.abs_re_le_norm (q j)
      change _ ≤ y j at habs
      dsimp only [w]; nlinarith only [tri,mul_le_mul_of_nonneg_left (hq j) v.radius_pos.le,
        mul_le_mul_of_nonneg_left ((neg_le_abs (q j).re).trans habs) v.radius_pos.le]
    have hs := Complex.sq_norm w
    rw [Complex.normSq_apply] at hs
    simp only [w,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero,Complex.one_re,Complex.sub_im,Complex.mul_im,add_zero,Complex.one_im] at hs
    change ‖w‖^2=_ at hs
    have hd : k*(q j).im^2≤‖w‖-(1-a*(q j).re) := by
      apply (mul_le_mul_iff_left₀ (show 0<2*(1+a) by linarith only [v.radius_pos])).mp
      nlinarith only [hs, mul_le_mul_of_nonneg_right hh h0,congrArg (fun z:ℝ=> z*(q j).im^2) hk]
    rw [hn] at hd
    nlinarith only [hd,mul_le_mul_of_nonneg_right hmul (sub_nonneg.mpr (hq j)),hre,
      mul_nonneg (norm_nonneg (ζ j)) (sq_nonneg (1-y j))]
  have he j : (1-a*y j)*(1-y j) = 1-(1+a)*y j+a*y j^2 := by ring
  have ht := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hpt j)
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at ht
  change (m:ℝ)-(1+a)*U+a*W+k*(∑j,(q j).im^2) ≤ (∑ j,‖ζ j‖)-((m:ℝ)-a*R) at ht
  have hcs := sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=y)
  simp only [Finset.card_univ,Fintype.card_fin] at hcs
  change U^2≤(m:ℝ)*W at hcs
  change _ + k*(m:ℝ)*(∑j,(q j).im^2)≤_
  nlinarith only [mul_le_mul_of_nonneg_left ht hmR.le,mul_le_mul_of_nonneg_left hζs hmR.le,
    mul_le_mul_of_nonneg_left hcs v.radius_pos.le]


end Borcea

