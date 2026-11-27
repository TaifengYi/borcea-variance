import Borcea.EndpointModerateEndGain
import Borcea.EndpointPrimitiveExactGain
import Borcea.EndpointMiddleDrift300
import Borcea.EndpointMiddleScaledMesh

namespace Borcea
open BorceaVariance MeasureTheory

/-- Sharp direct and adjoint boundary prices on the middle part of the marked segment. -/
theorem EndpointViolation.inner_seven_twenty_fifths_boundaries {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 7/25≤a) (scale : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)) :
    let q := reciprocalFamily a ζ
    let W := ∑j,‖q j‖^2
    let M := ∑j,q j
    ‖originProduct q a 1‖≤29/1000 ∧
      1-(29/1000+578/1000/13)≤∫u in (0:ℝ)..a,u*directMajorant q u 1 ∧
      (Real.sqrt W+‖M‖)*‖∫u in (0:ℝ)..a,originProduct q 1 u‖≤638/1000/13 := by
  intro q W M
  let V := Real.sqrt W+‖M‖
  let J := jointProduct (fun k=>z (i.succAbove k)) q
  have hp := v.radius_pos
  have hn : (299:ℝ)≤m := by exact_mod_cast hm
  have hm0 : 0<m := by omega
  have mp : 0<(m:ℝ) := by exact_mod_cast hm0
  have e : ‖originProduct q a 1‖≤29/1000 := by
    apply v.moderate_end_gain hm ζ hζ (l:=7/25) (w:=113/500) (d:=21/10) ha (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) _ scale
    have v := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤300*(113/500:ℝ)^2/8) 10
    norm_num [Finset.sum_range_succ] at v
    linarith only [v]
  have joint : a*‖J‖≤1/13 := by
    apply v.moderate_primitive_gain hm ζ hζ (l:=7/25) (w:=189/1000) (d:=13) ha (by norm_num) (by norm_num) (by norm_num) _ scale
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤300*(189/1000:ℝ)^2/4) 10
    norm_num [Finset.sum_range_succ] at h
    linarith only [h]
  obtain ⟨wm,_,_,_,_,_,size⟩ := v.gaussian_reciprocal_moments hm0 ζ hζ
  change W≤m at wm
  change a*‖M‖^2≤2*(m:ℝ)*M.re at size
  have mr : M=(m:ℂ)*mean q := sum_eq_card_mul_mean hm0 q
  have ww : W=(m:ℝ)*secondMoment q := sum_sq_eq_card_mul_secondMoment hm0 q
  have ss : 6*M.re≤a*W := by
    change 6*(mean q).re≤a*secondMoment q at scale
    rw [mr,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,ww]
    linarith only [mul_le_mul_of_nonneg_left scale mp.le]
  have nm : ‖M‖≤578/1000*(m:ℝ) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    apply (mul_le_mul_iff_left₀ hp).mp
    nlinarith only [size,mul_le_mul_of_nonneg_left ss mp.le,mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left wm hp.le) mp.le,mul_nonneg hp.le (sq_nonneg (m:ℝ))]
  have nmean : ‖mean q‖≤578/1000 := by
    rw [mr,norm_mul,Complex.norm_natCast] at nm
    apply (mul_le_mul_iff_left₀ mp).mp
    linarith only [nm]
  have core : ‖(a:ℂ)*mean q*J‖≤578/1000/13 := by
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le]
    nlinarith only [mul_le_mul nmean joint (mul_nonneg hp.le (norm_nonneg J)) (by norm_num)]
  have hJ := origin_core_integral_bound q a _ (physical_origin_identity z i v.mark_eq v.simple ζ hζ) core
  push_cast at hJ
  have hrat : (m:ℝ)/((m:ℝ)+1)≤1 := (div_le_one (by positivity)).mpr (by linarith)
  have h := norm_add_le (originProduct q a 1+(m:ℂ)*(a:ℂ)*mean q*(∫t in (0:ℝ)..1,originProduct q a t)) (originRemainder q a)
  rw [differential_identity hm0 q a,norm_one] at h
  have h₂ := norm_add_le (originProduct q a 1) ((m:ℂ)*(a:ℂ)*mean q*(∫t in (0:ℝ)..1,originProduct q a t))
  refine ⟨e,?_,?_⟩
  · rw [←compact_rescale_majorant]
    nlinarith only [h,h₂,e,hJ,hrat,originRemainder_norm_le_direct_integral q a]
  · have p := v.scaled_primitive_eq_joint ζ hζ
    change ((m:ℝ)+1)*‖∫u in (0:ℝ)..a,originProduct q 1 u‖=a*‖J‖ at p
    have wm0 : 0≤W := Finset.sum_nonneg fun _ _=>sq_nonneg _
    have x : Real.sqrt W≤6/100*(m:ℝ) := (Real.sqrt_le_left (by positivity)).mpr (by
      nlinarith only [wm,mul_le_mul_of_nonneg_right hn mp.le])
    have vsmall : Real.sqrt W+‖M‖≤638/1000*((m:ℝ)+1) := by linarith only [x,nm]
    have bound := mul_le_mul_of_nonneg_right vsmall (norm_nonneg (∫u in (0:ℝ)..a,originProduct q 1 u))
    nlinarith only [bound,congrArg (fun z:ℝ=>638/1000*z) p,joint]

end Borcea
