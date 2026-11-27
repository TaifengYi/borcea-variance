import Borcea.EndpointMiddlePositiveShort15
import Borcea.EndpointMiddlePositiveFloor12
import Borcea.EndpointMiddlePositiveShort10
import Borcea.EndpointMiddlePositiveMoments17
import Borcea.EndpointMiddlePositiveShort12
import Borcea.EndpointMiddlePositiveLowMoments
import Borcea.EndpointMiddlePositiveEnergy300

namespace Borcea
open BorceaVariance MeasureTheory Set

/-- Positive moderate drift throughout the compact annulus, with its
lower boundary fixed at one hundredth. -/
theorem EndpointViolation.compact_moderate_hundredth_10000 {m : ℕ} (hm : 10000≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6) (hlo : 1/100≤(mean (reciprocalFamily a ζ)).re)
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
  have hmR : (10000:ℝ)≤m := by exact_mod_cast hm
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
  change 1/100≤μ at hlo
  have hf := v.middle_ten_cost hm ζ hζ ha ha6 hscale
  change 33/40≤∫u in (0:ℝ)..a,u*directMajorant q u 1 at hf
  have hc : Continuous (fun u : ℝ => u*directMajorant q u 1) := by unfold directMajorant; fun_prop
  have hRL : 100≤R := by nlinarith only [hR,mul_le_mul hmR hlo (by norm_num) hmp.le]
  have hrL : 0≤R := by linarith only [hRL]
  have hu : μ≤1 := (Complex.re_le_norm _).trans (QuadraticTangZhang.norm_meanComplex_le_one hm0 q hsu)
  have hy28 : y≤28 := by
    have h := v.middle_positive_energy_lt_twentyEight (by omega) ζ hζ ha6 hμ hscale
    change (m:ℝ)*μ^2<28*s at h
    apply (mul_le_mul_iff_right₀ hs).mp
    dsimp only [y]; nlinarith only [h,congrArg (fun x : ℝ => (m:ℝ)*μ*x) hrs]
  have hWP : 0<W := hW ▸ mul_pos hmp hs
  let X := Real.sqrt W
  have hx : 0<X := Real.sqrt_pos.mpr hWP
  have hx2 : X^2=W := Real.sq_sqrt hw
  have hry : R^2 = y*W := by rw [←hrw,←hwy]; ring
  have hR2 : W ≤ R^2 := by
    have low := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/100) hlo 2
    have sz := mul_le_mul hmR low (by norm_num) hmp.le
    nlinarith only [mul_le_mul_of_nonneg_left sz hmp.le,congrArg (fun x : ℝ => x^2) hR,hW,
      mul_le_of_le_one_right hmp.le hsu]
  have hRx : X≤R := by
    by_contra! hh
    nlinarith only [pow_lt_pow_left₀ hh hrL (by decide : 2≠0),hR2,hx2,hw]
  have hRxU : R≤70/13*X := by
    by_contra! hh
    nlinarith only [pow_lt_pow_left₀ hh (by positivity) (by decide : 2≠0),
      hry,mul_le_mul_of_nonneg_right hy28 hw,hx2,hWP]
  have low_moment (h : R≤120) : (∑j,(q j).im^2)≤17/50*W ∧ (m:ℝ)≤10*W := by
    apply v.middle_low_scaled_moments hm0 ζ hζ ha ha6
    change R/(m:ℝ)≤1/75
    rw [div_le_iff₀ hmp]; linarith only [h,hmR]
  have mid_moment (h : R≤170) : (∑j,(q j).im^2)≤39/100*W ∧ (m:ℝ)≤11*W := by
    apply v.middle_low_seventeen_moments hm0 ζ hζ ha ha6
    change R/(m:ℝ)≤17/1000
    rw [div_le_iff₀ hmp]; linarith only [h,hmR]
  have h800 : 800≤W := by
    by_cases h : R≤170
    · linarith only [(mid_moment h).2,hmR]
    · nlinarith only [hry,mul_le_mul_of_nonneg_right hy28 hw,
        pow_le_pow_left₀ (by norm_num : (0:ℝ)≤170) (le_of_not_ge h) 2]
  have hXL : 28≤X := by
    by_contra! h
    nlinarith only [h800,hx2,pow_lt_pow_left₀ h hx.le (by decide : 2≠0)]
  let b := min a (14/X)
  have hb0 : 0≤b := le_min hp.le (by positivity)
  have hba : b≤a := min_le_left _ _
  have hbx : b*X≤14 := (le_div_iff₀ hx).mp (min_le_right _ _)
  have hbU : b≤1/2 := (min_le_right _ _).trans ((div_le_iff₀ hx).mpr (by linarith only [hXL]))
  have hbw : 13/5*R≤b*W := by
    rcases le_total a (14/X) with hh | hh
    · rw [show b=a from min_eq_left hh]
      nlinarith only [mul_le_mul_of_nonneg_right h6 hw,hrw,hrL]
    · rw [show b=14/X from min_eq_right hh,←hx2]
      have h : 14/X*X^2=14*X := by field_simp
      rw [h]; linarith only [hRxU,hx.le]
  have hbm : b=a ∨ 196≤W*b^2 := by
    rcases le_total a (14/X) with hh | hh
    · exact Or.inl (min_eq_left hh)
    · right; rw [show b=14/X from min_eq_right hh,←hx2]
      have h : X^2*(14/X)^2=196 := by field_simp; ring
      rw [h]
  have hRr : r*R=y := by rw [←hrw,←hwy]; ring
  have hmr : (m:ℝ)≤(1+a)^2*W := by
    nlinarith only [mul_le_mul_of_nonneg_left hF hmp.le,congrArg (fun x : ℝ => (1+a)^2*x) hW]
  have r_bound (Y d : ℝ) (hd : 0≤d) (hy : y≤Y) (hnum : Y≤10000*d^2) : r≤d*(1+a) := by
    by_contra! hh
    have hh' := pow_lt_pow_left₀ hh (mul_nonneg hd (by positivity)) (by decide : 2≠0)
    nlinarith only [hh',mul_le_mul_of_nonneg_right hmr (sq_nonneg r),
      mul_le_mul_of_nonneg_right hmR (sq_nonneg r),
      mul_le_mul_of_nonneg_right (hwy.trans_le hy) (sq_nonneg (1+a)),
      mul_le_mul_of_nonneg_right hnum (sq_nonneg (1+a))]
  have r_abs (L : 170≤R) (Y : ℝ) (hy : y≤Y) : r≤Y/170 := by
    nlinarith only [hy,hRr,mul_le_mul_of_nonneg_right L hr.le]
  have h1scale : 3*R≤W := by
    by_cases h : R≤170
    · linarith only [h,h800]
    · nlinarith only [hrw,mul_le_mul_of_nonneg_right (r_abs (le_of_not_ge h) 28 hy28) hw,hw]
  let J := ∑j,(q j).im^2
  have hangle (C : ℝ) (hcoef : 2*(1+a)*r ≤ C*a) : J≤C*W := by
    obtain ⟨_,_,_,hj,_,_,_⟩ := v.gaussian_reciprocal_moments hm0 ζ hζ
    rw [Complex.re_sum] at hj
    change a*J≤2*(1+a)*R at hj
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith only [hj,mul_le_mul_of_nonneg_right hcoef hw,congrArg (fun x : ℝ => 2*(1+a)*x) hrw]
  have by_cells (L : 170≤R) (C A B d Y : ℝ) (hd : 0≤d) (hy : y≤Y) (hnum : Y≤10000*d^2)
      (hsm : 1+A≤3*C) (hmid : A≤a → a≤B → 2*d*(1+a)^2≤C*a)
      (hbig : B≤a → 2*(Y/170)*(1+a)≤C*a) : J≤C*W := by
    apply hangle
    by_cases hs : a≤A
    · nlinarith only [mul_le_mul_of_nonneg_right h6 (show 0≤1+a by positivity),
        mul_le_mul_of_nonneg_right hs hp.le,mul_le_mul_of_nonneg_right hsm hp.le]
    by_cases hm : a≤B
    · nlinarith only [hmid (le_of_not_ge hs) hm,mul_le_mul_of_nonneg_right (r_bound Y d hd hy hnum) (show 0≤1+a by positivity)]
    · nlinarith only [hbig (le_of_not_ge hm),mul_le_mul_of_nonneg_right (r_abs L Y hy) (show 0≤1+a by positivity)]
  have y_bound (T : ℝ) (h : R≤T*X) : y≤T^2 := by
    apply (mul_le_mul_iff_left₀ hWP).mp
    nlinarith only [hry,pow_le_pow_left₀ hrL h 2,congrArg (fun x : ℝ => T^2*x) hx2]
  have hshort : (∫u in (0:ℝ)..b,u*directMajorant q u 1) ≤64/81 := by
    have hU : R≤53/10*X := by
      by_contra! h
      nlinarith only [hry,hx2,mul_le_mul_of_nonneg_right hy28 hw,pow_lt_pow_left₀ h (by positivity) (by decide : 2≠0),hWP]
    by_cases weak : R≤6/5*X
    · have hy := y_bound (6/5) weak
      have hru : r≤9/625 := by nlinarith only [hy,hRr,mul_le_mul_of_nonneg_right hRL hr.le]
      have hj := hangle (8/25) (by nlinarith only [mul_le_mul_of_nonneg_right hru (show 0≤1+a by positivity),ha])
      have hx83 : 250/3≤X := by linarith only [hRL,weak]
      have hb1 : b≤17/100 := (min_le_right _ _).trans ((div_le_iff₀ hx).mpr (by linarith only [hx83]))
      exact middle_small_positive_short_tenth q hq hb0 hb1 rfl rfl hj hWP
        (by change 49/50*X≤R-2; linarith only [hRx,hRL])
    have hstrong : 6/5*X≤R := le_of_not_ge weak
    by_cases weakR : R≤120
    · exact middle_positive_short_ten q hq hb0 hbU rfl rfl (low_moment weakR).1 hx hx2 hbx hRL hstrong hU (Or.inl le_rfl)
    by_cases midR : R≤170
    · exact middle_positive_short_ten q hq hb0 hbU rfl rfl (mid_moment midR).1 hx hx2 hbx hRL hstrong hU (Or.inr (Or.inl ⟨le_of_not_ge weakR,le_rfl⟩))
    have h170 : 170≤R := le_of_not_ge midR
    by_cases lo : R≤3*X
    · have h := by_cells h170 (21/50) (13/50) (5/2) (3/100) 9 (by norm_num) (by nlinarith only [y_bound 3 lo])
          (by norm_num) (by norm_num) (by intro h1 h2; nlinarith only [h1,h2,mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)])
          (by intro h; linarith only [h])
      exact middle_positive_short_ten q hq hb0 hbU rfl rfl h hx hx2 hbx hRL hstrong hU (Or.inr (Or.inr ⟨h170,Or.inl le_rfl⟩))
    by_cases mid : R≤(9/2)*X
    · have h := by_cells h170 (47/100) (41/100) (5/2) (9/200) ((9/2)^2) (by norm_num) (y_bound _ mid)
          (by norm_num) (by norm_num) (by intro h1 h2; nlinarith only [h1,h2,mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)])
          (by intro h; linarith only [h])
      exact middle_positive_short_ten q hq hb0 hbU rfl rfl h hx hx2 hbx hRL hstrong hU
        (Or.inr (Or.inr ⟨h170,Or.inr (Or.inl ⟨le_rfl,le_of_not_ge lo⟩)⟩))
    · have h := by_cells h170 (49/100) (47/100) (21/10) (53/1000) 28 (by norm_num) hy28
          (by norm_num) (by norm_num) (by intro h1 h2; nlinarith only [h1,h2,mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)])
          (by intro h; linarith only [h])
      exact middle_positive_short_ten q hq hb0 hbU rfl rfl h hx hx2 hbx hRL hstrong hU
        (Or.inr (Or.inr ⟨h170,Or.inr (Or.inr ⟨le_rfl,le_of_not_ge mid⟩)⟩))
  have hlate := v.middle_positive_tail_unit hm0 ζ hζ ha6 hb0 (hbU.trans (by norm_num)) hba hbw h1scale hbm h800
  change (∫u in b..a,u*directMajorant q u 1)≤33/1000 at hlate
  rw [←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 b) (hc.intervalIntegrable b a)] at hf
  linarith only [hshort,hlate,hf]

end Borcea
