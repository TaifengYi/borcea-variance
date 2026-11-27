import Borcea.EndpointInnerMoment
import Borcea.EndpointCompactMomentFloor
import Borcea.EndpointMiddleDrift300

namespace Borcea
open BorceaVariance

theorem EndpointViolation.compact_inner_mass_floor {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 1/10≤a) (hA : a≤1/5) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    let s := secondMoment (reciprocalFamily a ζ)
    1-a^2 ≤ s ∧ 99/1000 ≤ a*s := by
  let s := secondMoment (reciprocalFamily a ζ)
  have hmR : 299≤(m:ℝ) := by exact_mod_cast hm
  have hmp : 0<(m:ℝ) := by linarith
  have hlog : 1≤Real.log ((m:ℝ)+1) := (Real.le_log_iff_exp_le (by positivity)).mpr
    (Real.exp_one_lt_three.le.trans (by linarith))
  have h := v.inner_reciprocal_moment (by omega) (by linarith) ζ hζ
  have hl := Real.log_le_sub_one_of_pos (by positivity : 0<1+a^2)
  change _ ≤ (m:ℝ)*(s-1+Real.log (1+a^2)) at h
  have hsf : 1-a^2≤s := by
    apply (mul_le_mul_iff_right₀ hmp).mp
    nlinarith only [h,hlog,mul_le_mul_of_nonneg_left hl hmp.le]
  have hp := v.radius_pos
  have hsq := pow_le_pow_left₀ hp.le hA 2
  refine ⟨hsf,?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left hsf hp.le,
    mul_nonneg (sub_nonneg.mpr ha)
      (by linarith only [hsq,hA] : 0≤1-(a^2+a/10+1/100))]

theorem EndpointViolation.compact_mass_floor {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 1/10≤a) (hA : a≤6) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    let s := secondMoment (reciprocalFamily a ζ)
    99/1000≤a*s ∧ (1/2≤a → 1/7≤a*s) := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  have hp := v.radius_pos
  have hs : 1/(1+a)^2≤s := by
    have h := v.floor; rw [←hζ,v.mark_eq] at h
    simpa [s,q,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
      Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,←inv_pow] using h
  have hF := (div_le_iff₀ (by positivity)).mp hs
  have hs0 : 0≤s := QuadraticTangZhang.secondMoment_nonneg q
  have floor {k : ℝ} (hk : 0<k) (hb : (1+a)^2≤k*a) : 1/k≤a*s :=
    (div_le_iff₀ hk).mpr (by nlinarith only [hF,mul_le_mul_of_nonneg_right hb hs0])
  constructor
  · by_cases h : a≤1/5
    · exact (v.compact_inner_mass_floor hm ha h ζ hζ).2
    · have h' := floor (k:=10) (by norm_num)
        (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr hA),le_of_not_ge h])
      linarith only [h']
  · intro hhalf
    by_cases h : a≤9/2
    · exact floor (by norm_num)
        (by nlinarith only [mul_nonneg (sub_nonneg.mpr hhalf) (sub_nonneg.mpr h)])
    by_contra! bad
    have hμ := v.middle_drift_lt_from300 hm (by linarith only [le_of_not_ge h]) hA ζ hζ
    change (mean q).re < 17/32*a*s at hμ
    have hlow := v.compact_signed_square_floor (by omega) ζ hζ
      (d:=77/1000) (c:=6/100) (K:=29) (by norm_num) (by norm_num) (by norm_num)
      (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr hA),
        le_of_not_ge h,hA])
      (by nlinarith only [le_of_not_ge h])
      (by change (mean q).re≤_; linarith only [hμ,bad])
    rw [sum_sq_eq_card_mul_secondMoment (by omega : 0<m)] at hlow
    have hmp : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
    have hS : 1≤29*s := by
      apply (mul_le_mul_iff_right₀ hmp).mp
      change (m:ℝ) ≤ 29*((m:ℝ)*s) at hlow
      linarith only [hlow]
    nlinarith only [hS,mul_le_mul_of_nonneg_right (le_of_not_ge h) hs0,bad]


/-- The positive-drift transfer uses uniform first and second radial masses
once the marked radius is at least one fifth. -/
theorem EndpointViolation.compact_outer_mass_floor {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 1/5≤a) (ha6 : a≤6) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    let s := secondMoment (reciprocalFamily a ζ)
    1/7≤a*s ∧ 36/1000≤a^2*s ∧ (4/5≤s → 9/50≤a*s) := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  have hp := v.radius_pos
  have hmR : (299:ℝ)≤m := by exact_mod_cast hm
  have hmp : 0<(m:ℝ) := by linarith only [hmR]
  have hsf : 1/(1+a)^2≤s := by
    have lo := v.floor
    rw [←hζ,v.mark_eq] at lo
    simpa [s,q,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
      Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,←inv_pow] using lo
  have hs : 0<s := lt_of_lt_of_le (by positivity) hsf
  have hF := (div_le_iff₀ (by positivity)).mp hsf
  have mass (l k : ℝ) (hl : 0≤l) (hlk : l≤a) (hk : 0≤k) (hratio : 1+l≤k*l) (hk1 : 1≤k) :
      1≤k^2*(a^2*s) := by
    have h : 1+a≤k*a := by nlinarith only [hratio,mul_nonneg (sub_nonneg.mpr hk1) (sub_nonneg.mpr hlk)]
    nlinarith only [hF,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith : 0≤1+a) h 2) hs.le]
  have inner (ha' : a≤6/25) : 9/10≤s := by
    have hI := v.inner_reciprocal_moment (by omega) ha' ζ hζ
    have hlog : 1≤Real.log ((m:ℝ)+1) := (Real.le_log_iff_exp_le (by positivity)).mpr (Real.exp_one_lt_three.le.trans (by linarith))
    have hl := Real.log_le_sub_one_of_pos (by positivity : 0<1+a^2)
    change _≤(m:ℝ)*(s-1+Real.log (1+a^2)) at hI
    have hsl : 1-a^2≤s := by
      apply (mul_le_mul_iff_right₀ hmp).mp
      nlinarith only [hI,hlog,mul_le_mul_of_nonneg_left hl hmp.le]
    nlinarith only [hsl,pow_le_pow_left₀ hp.le ha' 2]
  constructor
  · by_cases hsmall : a≤6/25
    · nlinarith only [mul_le_mul ha (inner hsmall) (by norm_num) hp.le]
    by_cases hhalf : a≤1/2
    · have h : (1+a)^2≤7*a := by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hsmall)) (sub_nonneg.mpr hhalf),le_of_not_ge hsmall]
      nlinarith only [hF,mul_le_mul_of_nonneg_right h hs.le]
    exact (v.compact_mass_floor hm (by linarith) ha6 ζ hζ).2 (le_of_not_ge hhalf)
  constructor
  · by_cases hh : a≤6/25
    · nlinarith only [mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/5) ha 2) (inner hh) (by norm_num) (sq_nonneg a)]
    · nlinarith only [mass (6/25) (31/6) (by norm_num) (le_of_not_ge hh) (by norm_num) (by norm_num) (by norm_num)]
  · intro hs8
    by_cases hh : a≤6/25
    · nlinarith only [mul_le_mul ha (inner hh) (by norm_num) hp.le]
    · nlinarith only [mul_le_mul (le_of_not_ge hh) hs8 (by norm_num) hp.le]

end Borcea
