import Borcea.EndpointMiddlePositiveChord
import Borcea.EndpointMiddleLowPositive

namespace Borcea
open BorceaVariance MeasureTheory Set

/-- The moderate positive-drift branch of the compact endpoint annulus,
including both real-drift boundaries. -/
theorem EndpointViolation.compact_moderate_75000 {m : ℕ} (hm : 75000≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6) (hlo : 1/300≤(mean (reciprocalFamily a ζ)).re)
    (hscale : 6*(mean (reciprocalFamily a ζ)).re ≤ a*secondMoment (reciprocalFamily a ζ)) : False := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let μ := (mean q).re
  let r := μ/s
  let W := ∑ j,‖q j‖^2
  let R := ∑ j,(q j).re
  let y := (m:ℝ)*r*μ
  have hp := v.radius_pos
  have hm0 : 0<m := by omega
  have hmR : (75000:ℝ)≤m := by exact_mod_cast hm
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm0
  have hw : 0≤W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW : W=(m:ℝ)*s := sum_sq_eq_card_mul_secondMoment hm0 q
  have hR : R=(m:ℝ)*μ := by change R=(m:ℝ)*(R/(m:ℝ)); field_simp
  have hsf : 1/(1+a)^2≤s := by
    have lo := v.floor; rw [←hζ,v.mark_eq] at lo
    simpa [s,q,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
      Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,←inv_pow] using lo
  have hs : 0<s := lt_of_lt_of_le (by positivity) hsf
  have hF := (div_le_iff₀ (by positivity)).mp hsf
  have hfar j : 1<‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hq j : ‖q j‖≤1 := (norm_inv _).trans_le (inv_le_one_of_one_le₀ (hfar j).le)
  have hsu : s≤1 := (secondMoment_reciprocal_lt_one hm0 a ζ hfar).le
  have hμ : 0<μ := lt_of_lt_of_le (by norm_num) hlo
  have hr : 0<r := div_pos hμ hs
  have hrs : r*s=μ := div_mul_cancel₀ _ hs.ne'
  have h6 : 6*r≤a := by
    apply (mul_le_mul_iff_right₀ hs).mp
    change 6*μ≤a*s at hscale
    nlinarith only [hscale,hrs]
  have hrw : r*W=R := by rw [hW,hR,←hrs]; ring
  have hwy : W*r^2=y := by dsimp only [y]; rw [hW,←hrs]; ring
  have hω := v.middle_deviation_size_75000 hm ζ hζ ha ha6
  by_cases h0 : μ≤1/100
  · exact v.middle_low_positive_75000 hm ζ hζ ha ha6 hlo h0
  have hμL : 1/100≤μ := le_of_not_ge h0
  by_cases hlarge : 1/50≤μ
  · apply v.compact_moderate_excludes_thirty (by omega) ζ hζ ha6 hμ hscale _ (by simpa using hω)
      (v.six_deviation_gt_from300 (by omega) ha6 ζ hζ).le
    change 30≤(m:ℝ)*μ^2
    nlinarith only [mul_le_mul hmR (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/50) hlarge 2)
      (sq_nonneg _) hmp.le]
  have hμU := le_of_not_ge hlarge
  by_cases hyy : 44≤y
  · have hend : factorMean q a 1≤1 := by
      simpa only [factorMean,Complex.ofReal_one,mul_one,div_le_one hmp,q] using
        (show (∑j, ‖1-(a:ℂ)*q j‖)≤m from v.segment_factor_budget hm0 ζ hζ hp.le le_rfl)
    have hshort := middle_chord_short_of_44 hm0 q hp hμ hs hr hrs rfl rfl (by
      nlinarith only [mul_le_mul_of_nonneg_left hμU hr.le,h6,ha6]) h6 hend hyy
    apply v.middle_signed_contradiction_392 (by omega) ζ hζ ha6 (b:=3*r) (by positivity) (by linarith only [hr,h6]) _ _ hω hshort
    · change 14/5*R ≤ 3*r*W; nlinarith only [hrw,mul_nonneg hr.le hw]
    · change 392≤W*(3*r)^2; nlinarith only [hwy,hyy]
  have hy44 : y≤44 := le_of_not_ge hyy
  have hrU : r≤22/375 := by
    have hh := mul_le_mul hmR hμL (by norm_num) hmp.le
    dsimp only [y] at hy44
    nlinarith only [hy44,mul_le_mul_of_nonneg_right hh hr.le]
  have hsuL : 15/88 ≤ s := by
    nlinarith only [hrs,mul_le_mul_of_nonneg_right hrU hs.le,hμL]
  let b := min a (9/50)
  have hb := min_le_left a (9/50:ℝ)
  have hbU := min_le_right a (9/50:ℝ)
  have hbL : 1/10≤b := le_min ha (by norm_num)
  have hb0 : 0≤b := (by norm_num : (0:ℝ)≤1/10).trans hbL
  have hsb : 14/5*R ≤ b*W := by
    have hbr : 14/5*r≤b := le_min (by linarith only [h6,hr]) (by linarith only [hrU])
    nlinarith only [mul_le_mul_of_nonneg_right hbr hw,hrw]
  have hcst : 392≤W*b^2 := by
    rcases le_total a (9/50:ℝ) with hd | hd
    · have hF' := pow_le_pow_left₀ (by linarith only [hp] : 0≤1+a)
        (by linarith only [hd] : 1+a≤59/50) 2
      have hs0 : 3/5 ≤ s := by nlinarith only [hF,mul_le_mul_of_nonneg_right hF' hs.le]
      have hW' : 45000≤W := by nlinarith only [hW,mul_le_mul hmR hs0 (by norm_num) hmp.le]
      nlinarith only [mul_le_mul hW' (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/10) hbL 2) (by norm_num) hw]
    · rw [show b=9/50 from min_eq_right hd]
      nlinarith only [hW,mul_le_mul hmR hsuL (by norm_num) hmp.le]
  let J := ∑ j,(q j).im^2
  have hJ : J≤83/200*W := by
    obtain ⟨_,_,_,hj,_,_,_⟩ := v.gaussian_reciprocal_moments hm0 ζ hζ
    rw [Complex.re_sum] at hj
    change a*J ≤ 2*(1+a)*R at hj
    apply (mul_le_mul_iff_right₀ hp).mp
    by_cases small : a≤6/25
    · change 6*μ≤a*s at hscale
      have h6R : 6*R≤a*W := by
        nlinarith only [mul_le_mul_of_nonneg_left hscale hmp.le,
          congrArg (fun x : ℝ => a*x) hW,hR]
      nlinarith only [hj,mul_le_mul_of_nonneg_left h6R (show 0≤1+a by positivity),
        mul_le_mul_of_nonneg_right small (mul_nonneg hp.le hw),mul_nonneg hp.le hw]
    by_cases medium : a≤1/2
    · have hpoly : (1+a)^3≤10*a := by
        have h2 := mul_le_mul_of_nonneg_right medium hp.le
        have h3 := mul_le_mul_of_nonneg_right medium (sq_nonneg a)
        nlinarith only [h2,h3,le_of_not_ge small]
      have hmf : (m:ℝ) ≤ (1+a)^2*W := by
        nlinarith only [mul_le_mul_of_nonneg_left hF hmp.le,congrArg (fun x : ℝ => (1+a)^2*x) hW]
      have hRu : R ≤ (1/50)*(m:ℝ) := by nlinarith only [hR,mul_le_mul_of_nonneg_left hμU hmp.le]
      nlinarith only [hj,mul_le_mul_of_nonneg_right hpoly hw,
        mul_le_mul_of_nonneg_left hRu (show 0≤1+a by positivity),
        mul_le_mul_of_nonneg_left hmf (show 0≤1+a by positivity),mul_nonneg hp.le hw]
    · have hu : 2*(1+a)*r≤83/200*a := by
        nlinarith only [mul_le_mul_of_nonneg_right hrU (show 0≤1+a by positivity),le_of_not_ge medium]
      nlinarith only [hj,mul_le_mul_of_nonneg_right hu hw,
        congrArg (fun x : ℝ => 2*(1+a)*x) hrw]
  have hRL : 750≤R := by nlinarith only [hR,mul_le_mul hmR hμL (by norm_num) hmp.le]
  have hRsize : 7*W ≤ R^2 := by
    have hmμ := mul_le_mul hmR (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/100) hμL 2) (sq_nonneg _) hmp.le
    nlinarith only [hW,congrArg (fun x : ℝ => x^2) hR,
      mul_le_mul_of_nonneg_left hmμ hmp.le,mul_le_of_le_one_right hmp.le hsu]
  apply v.middle_signed_contradiction_392 (by omega) ζ hζ ha6 hb0 hb hsb hcst hω
  apply (middle_signed_short_integral q hq hb0 (hbU.trans (by norm_num)) (W:=W) rfl (R:=R) rfl hJ
    (by linarith only [hbU]) (by linarith only [hRL])).trans
  rw [div_le_iff₀ (sq_pos_of_pos (by linarith only [hRL] : 0<R-2))]
  nlinarith only [hRsize,sq_nonneg (R-100),hRL]

theorem EndpointViolation.compact_moderate_100000 {m : ℕ} (hm : 100000≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6) (hlo : 1/300≤(mean (reciprocalFamily a ζ)).re)
    (hscale : 6*(mean (reciprocalFamily a ζ)).re ≤ a*secondMoment (reciprocalFamily a ζ)) : False :=
  v.compact_moderate_75000 (by omega) ζ hζ ha ha6 hlo hscale

end Borcea
