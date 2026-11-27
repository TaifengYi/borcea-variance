import Borcea.EndpointBridgeMassFloor

namespace Borcea
open BorceaVariance

/-- A trial lower bound for the magnitude of the reciprocal family follows
from the first-moment slack at the upper end of a radius interval. -/
theorem EndpointViolation.ratio_second_moment_floor {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {A u t : ℝ} (ha : a≤A) (hu : 0≤u) (ht : 0<t) (ht1 : t≤1) (hat : A*t≤1)
    (hc : u*A^2*t^2 < (1-t)*(1-A*t))
    (hμ : (mean (reciprocalFamily a ζ)).re≤u*a*secondMoment (reciprocalFamily a ζ)) :
    t^2≤secondMoment (reciprocalFamily a ζ) := by
  let s := secondMoment (reciprocalFamily a ζ)
  have hp := v.radius_pos
  have hA := hp.le.trans ha
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  by_contra! bad
  change s<t^2 at bad
  have hd : (mean (reciprocalFamily a ζ)).re ≤ u*a*t^2 :=
    hμ.trans (mul_le_mul_of_nonneg_left bad.le (mul_nonneg hu hp.le))
  have hAt := mul_le_mul_of_nonneg_right ha ht.le
  have hcoef := mul_le_mul_of_nonneg_left (sub_le_sub_left hAt 1) (sub_nonneg.mpr ht1)
  have hh := v.compact_slack_floor hm ζ hζ (d:=u*a*t^2) (c:=t) (K:=1/t^2)
    ht.le ht1 (hAt.trans hat) (by positivity)
    (by nlinarith only [hc,hcoef,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le ha 2) (mul_nonneg hu (sq_nonneg t))])
    (by rw [one_div_mul_cancel (pow_ne_zero _ ht.ne')]) hd
  rw [sum_sq_eq_card_mul_secondMoment hm] at hh
  change (m:ℝ)≤1/t^2*((m:ℝ)*s) at hh
  have h : 1≤(1/t^2)*s := (mul_le_mul_iff_right₀ hmR).mp (by nlinarith only [hh])
  rw [one_div_mul_eq_div,le_div_iff₀ (sq_pos_of_pos ht)] at h
  linarith only [h,bad]

/-- Above unit radius the signed-square estimate strengthens the Jensen floor
for reciprocal drift through seven twentieths of the scaled second moment. -/
theorem EndpointViolation.ratio_outer_mass_floor {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1≤a) (ha6 : a≤6)
    (hμ : (mean (reciprocalFamily a ζ)).re≤7/20*a*secondMoment (reciprocalFamily a ζ)) :
    205/1000≤a*secondMoment (reciprocalFamily a ζ) := by
  let s := secondMoment (reciprocalFamily a ζ)
  have hp := v.radius_pos
  have hs := QuadraticTangZhang.secondMoment_nonneg (reciprocalFamily a ζ)
  change 0≤s at hs
  have hf := v.floor; rw [←hζ,v.mark_eq] at hf
  have hfloor : 1/(1+a)^2≤s := by
    simpa [s,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
      Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,←inv_pow] using hf
  have h₁ := (div_le_iff₀ (by positivity)).mp hfloor
  change 205/1000≤a*s
  by_cases h2 : a≤2
  · have hpoly : 205/1000*(1+a)^2≤a := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h2),ha,h2]
    nlinarith only [mul_le_mul_of_nonneg_right hpoly hs,h₁]
  by_contra! bad
  have hd : (mean (reciprocalFamily a ζ)).re≤287/4000 := by
    change (mean (reciprocalFamily a ζ)).re ≤ 7/20*a*s at hμ
    linarith only [hμ,bad]
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have region (l U c K : ℝ) (hl : l≤a) (hU : a≤U) (hl0 : 0≤l) (hc : 0≤c) (hK : 0<K)
      (hleft : (c+287/4000)*l^2≤l-1) (hright : (c+287/4000)*U^2≤U-1) (hgap : l<U)
      (hden : 1≤K*(l*c^2+(c+287/4000)^2)) (hnum : 205/1000*K≤l) : False := by
    have hquad : (c+287/4000)*a^2≤a-1 := by
      apply (mul_le_mul_iff_left₀ (sub_pos.mpr hgap)).mp
      nlinarith only [mul_le_mul_of_nonneg_right hleft (sub_nonneg.mpr hU),
        mul_le_mul_of_nonneg_right hright (sub_nonneg.mpr hl),
        mul_nonneg (mul_nonneg (by positivity : 0≤c+287/4000) (sub_nonneg.mpr hgap.le))
          (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hU))]
    have hh := v.compact_signed_square_floor hm ζ hζ hc (by norm_num : (0:ℝ)≤287/4000) hK.le hquad
      (by nlinarith only [hden,mul_le_mul_of_nonneg_right hl (mul_nonneg hK.le (sq_nonneg c))]) hd
    rw [sum_sq_eq_card_mul_secondMoment hm] at hh
    change (m:ℝ)≤K*((m:ℝ)*s) at hh
    have hon : 1≤K*s := (mul_le_mul_iff_right₀ hmR).mp (by nlinarith only [hh])
    nlinarith only [mul_le_mul_of_nonneg_right hnum hs, mul_le_mul_of_nonneg_right hl hs,
      mul_le_mul_of_nonneg_left hon (by norm_num : (0:ℝ)≤205/1000),bad]
  by_cases h0 : a≤2.5
  · exact region 2 2.5 0.168 8.778 (le_of_not_ge h2) h0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h1 : a≤3.25
  · exact region 2.5 3.25 0.141 10.531 (le_of_not_ge h0) h1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h2 : a≤4
  · exact region 3.25 4 0.115 12.845 (le_of_not_ge h1) h2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h3 : a≤5
  · exact region 4 5 0.088 17.701 (le_of_not_ge h2) h3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact region 5 6 0.067 23.983 (le_of_not_ge h3) ha6 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Borcea
