import Borcea.EndpointMiddleSignedWindow
import Borcea.EndpointMiddleCurvedShort

namespace Borcea
open BorceaVariance MeasureTheory Set

/-- The bottom positive-drift window on the compact annulus. -/
theorem EndpointViolation.middle_low_positive_75000 {m : ℕ} (hm : 75000≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6)
    (hlo : 1/300≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤1/100) : False := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let W := ∑j,‖q j‖^2
  let R := ∑j,(q j).re
  let b := min a (1/4)
  have hp := v.radius_pos
  have hm0 : 0<m := by omega
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm0
  have hmR : (75000:ℝ)≤m := by exact_mod_cast hm
  have hw : 0≤W := Finset.sum_nonneg (fun j _ => sq_nonneg ‖q j‖)
  obtain ⟨hj,_,hWfloor⟩ := v.compact_hundredth_moments hm0 ha ha6 ζ hζ (hhi.trans (by norm_num))
  change (∑j,(q j).im^2)≤23/100*W at hj
  change (m:ℝ)≤17/2*W at hWfloor
  have hW : W=(m:ℝ)*s := sum_sq_eq_card_mul_secondMoment hm0 q
  have hsf : 1/(1+a)^2≤s := by
    have lo := v.floor
    rw [←hζ,v.mark_eq] at lo
    simpa [s,q,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
      Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,←inv_pow] using lo
  have hs : 0<s := lt_of_lt_of_le (by positivity) hsf
  have hF := (div_le_iff₀ (by positivity)).mp hsf
  have hfar j : 1<‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hq j : ‖q j‖≤1 := by
    change ‖((a:ℂ)-ζ j)⁻¹‖≤1; rw [norm_inv]; exact inv_le_one_of_one_le₀ (hfar j).le
  have hs1 : s≤1 := (secondMoment_reciprocal_lt_one hm0 a ζ hfar).le
  change 1/300≤R/(m:ℝ) at hlo
  change R/(m:ℝ)≤1/100 at hhi
  rw [le_div_iff₀ hmp] at hlo
  rw [div_le_iff₀ hmp] at hhi
  have hR : 0<R := lt_of_lt_of_le (by positivity) hlo
  have hsize : 5/6*W≤R^2 := by
    have hh := pow_le_pow_left₀ (by positivity : 0≤(1/300:ℝ)*(m:ℝ)) hlo 2
    nlinarith only [hh,hW,mul_le_mul_of_nonneg_left hs1 hmp.le,
      mul_le_mul_of_nonneg_right hmR hmp.le]
  have hb : 1/10≤b := le_min ha (by norm_num)
  have hb0 : 0≤b := (by norm_num : (0:ℝ)≤1/10).trans hb
  have hba : b≤a := min_le_left _ _
  have hb1 : b≤1/4 := min_le_right _ _
  have hscale : 14/5*R≤b*W := by
    rcases le_total a (1/4:ℝ) with hl | hl
    · rw [show b=a from min_eq_left hl]
      have hf := pow_le_pow_left₀ (by linarith : 0≤1+a) (by linarith : 1+a≤5/4) 2
      have hs0 : 1≤2*s := by nlinarith only [hF,mul_le_mul_of_nonneg_right hf hs.le,hs.le]
      nlinarith only [hhi,hW,mul_le_mul_of_nonneg_left hs0 hmp.le,mul_le_mul_of_nonneg_right ha hw]
    · rw [show b=1/4 from min_eq_right hl]; linarith only [hhi,hWfloor]
  have hcst : 392≤W*b^2 := by
    rcases le_total a (1/4:ℝ) with hl | hl
    · have hF' := pow_le_pow_left₀ (show 0≤1+a by linarith) (by linarith only [hl] : 1+a≤5/4) 2
      have hs0 : 3/5≤s := by nlinarith only [hF,mul_le_mul_of_nonneg_right hF' hs.le,hs.le]
      nlinarith only [mul_le_mul_of_nonneg_left hs0 hmp.le,hW,hmR,
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/10) hb 2) hw]
    · rw [show b=1/4 from min_eq_right hl]
      linarith only [hWfloor,hmR]
  have hR250 : 250≤R := by linarith only [hlo,hmR]
  have hWpos : 0<W := hW ▸ mul_pos hmp hs
  apply v.middle_signed_contradiction_392 (by omega) ζ hζ ha6 hb0 hba hscale hcst
    (v.middle_deviation_size_75000 hm ζ hζ ha ha6)
  apply middle_curved_short_integral q hq hb0 hb1 (W:=W) rfl (R:=R) rfl hj hWpos
  have hscaleR : (124/125)*R ≤ R-2 := by linarith only [hR250]
  have hsq := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ)≤124/125) hR.le) hscaleR 2
  by_contra! hh
  have hh' := pow_lt_pow_left₀ hh (by linarith only [hR250]) (by decide : 2≠0)
  nlinarith only [hsize,hsq,Real.sq_sqrt hw,hh',hw]

theorem EndpointViolation.middle_low_positive_100000 {m : ℕ} (hm : 100000≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6)
    (hlo : 1/300≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤1/100) : False :=
  v.middle_low_positive_75000 (by omega) ζ hζ ha ha6 hlo hhi

end Borcea
