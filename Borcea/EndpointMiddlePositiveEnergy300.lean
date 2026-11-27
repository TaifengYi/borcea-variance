import Borcea.EndpointMiddlePositiveTail20
import Borcea.EndpointMiddlePositiveChord

namespace Borcea
open BorceaVariance MeasureTheory Set

/-- At degree 300 the entire moderate positive-drift branch has normalized
real drift squared below 28, independently of the reciprocal second moment. -/
theorem EndpointViolation.middle_positive_energy_lt_twentyEight {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : a≤6) (hμ : 0<(mean (reciprocalFamily a ζ)).re)
    (hscale : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)) :
    (m:ℝ)*(mean (reciprocalFamily a ζ)).re^2 < 28*secondMoment (reciprocalFamily a ζ) := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let μ := (mean q).re
  let r := μ/s
  let W := ∑j,‖q j‖^2
  let R := ∑j,(q j).re
  let y := (m:ℝ)*r*μ
  have hp := v.radius_pos
  have hm0 : 0<m := by omega
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm0
  change 0<μ at hμ
  change 6*μ≤a*s at hscale
  have hs0 : 0≤s := QuadraticTangZhang.secondMoment_nonneg q
  have hs : 0<s := by
    by_contra! h
    rw [le_antisymm h hs0,mul_zero] at hscale
    linarith only [hscale,hμ]
  have hr : 0<r := div_pos hμ hs
  have hrs : r*s=μ := div_mul_cancel₀ _ hs.ne'
  have h6 : 6*r≤a := (mul_le_mul_iff_right₀ hs).mp (by nlinarith only [hscale,hrs])
  have hW : W=(m:ℝ)*s := sum_sq_eq_card_mul_secondMoment hm0 q
  have hR : R=(m:ℝ)*μ := by change R=(m:ℝ)*(R/(m:ℝ)); field_simp
  have hw : 0≤W := hW ▸ mul_nonneg hmp.le hs.le
  have hrw : r*W=R := by rw [hW,hR,←hrs]; ring
  have hwy : W*r^2=y := by dsimp only [y]; rw [hW,←hrs]; ring
  have hfar j : 1<‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hu : μ≤1 := (Complex.re_le_norm _).trans
    (QuadraticTangZhang.norm_meanComplex_le_one hm0 q (secondMoment_reciprocal_lt_one hm0 a ζ hfar).le)
  change (m:ℝ)*μ^2<28*s
  by_contra! h
  have hy : 28≤y := by
    apply (mul_le_mul_iff_right₀ hs).mp
    dsimp only [y]; nlinarith only [h,congrArg (fun x : ℝ => (m:ℝ)*μ*x) hrs]
  have hend : factorMean q a 1≤1 := by
    simpa only [factorMean,Complex.ofReal_one,mul_one,div_le_one hmp,q] using
      (show (∑ j,‖1-(a:ℂ)*q j‖)≤m from v.segment_factor_budget hm0 ζ hζ hp.le le_rfl)
  have hsI := middle_chord_short_of_28 hm0 q hp hμ hs hr hrs rfl rfl
    (mul_le_one₀ (by linarith only [h6,ha]) hμ.le hu) h6 hend hy
  have hb : 3*r≤a := by linarith only [hr,h6]
  have hT := v.middle_positive_tail_three hm0 ζ hζ ha (b:=3*r) (by positivity) hb
    (by change 3*R≤3*r*W; nlinarith only [hrw,mul_nonneg hr.le hw])
    (Or.inr (by change 252≤W*(3*r)^2; nlinarith only [hwy,hy]))
  have hY : 300≤a^2*((m:ℝ)*s) := by
    rw [←hW]
    nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h6 2) hw,hwy,hy]
  have hfloor := v.middle_integral_floor_of_core_from300 hm ζ hζ (v.middle_core_of_mass hm ha ζ hζ hY)
  rw [compact_rescale_majorant] at hfloor
  have hc : Continuous (fun u : ℝ => u*directMajorant q u 1) := by unfold directMajorant; fun_prop
  change 9/10-1/100≤∫u in (0:ℝ)..a,u*directMajorant q u 1 at hfloor
  rw [←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (3*r)) (hc.intervalIntegrable (3*r) a)] at hfloor
  change (∫u in (3*r)..a,u*directMajorant q u 1)≤63*Real.exp (-252/42) at hT
  norm_num at hT
  linarith only [hfloor,hsI,hT,compact_exp_neg_six]

theorem EndpointViolation.middle_positive_energy_lt_from300 {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : a≤6) (hμ : 0<(mean (reciprocalFamily a ζ)).re)
    (hscale : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)) :
    (m:ℝ)*(mean (reciprocalFamily a ζ)).re^2 < 44*secondMoment (reciprocalFamily a ζ) := by
  have hs := QuadraticTangZhang.secondMoment_nonneg (reciprocalFamily a ζ)
  have h := v.middle_positive_energy_lt_twentyEight hm ζ hζ ha hμ hscale
  linarith only [h,hs]

end Borcea
