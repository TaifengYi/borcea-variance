import Borcea.EndpointCompactRatioMiddle
import Borcea.EndpointCompactSignedDegree

namespace Borcea
open BorceaVariance

/-- The compact high-drift proof at degree 320001. Truncation at four
fifths of the marked radius treats the transition between the two chords. -/
theorem EndpointViolation.compact_high_drift_320000 {m : ℕ} (hm : 320000≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6) (hμ : 0<(mean (reciprocalFamily a ζ)).re)
    (hsize : 30≤(m:ℝ)*(mean (reciprocalFamily a ζ)).re^2)
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4 ≤ (∑ j, |‖z j‖-1|)/((m:ℝ)+1)) : False := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let μ := (mean q).re
  by_cases h0 : a*s/6≤μ
  · by_cases h1 : μ≤(7/20)*a*s
    · exact v.compact_ratio_middle_320000 hm ζ hζ ha ha6 h0 h1 hdev
    · exact v.compact_ratio_high_320000 hm ζ hζ ha ha6 (le_of_not_ge h1) hdev
  have hp := v.radius_pos
  have hsf : 1/(1+a)^2≤s := by
    have lo := v.floor
    rw [←hζ,v.mark_eq] at lo
    simpa [s,q,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
      Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,←inv_pow] using lo
  have hF := (div_le_iff₀ (by positivity)).mp hsf
  have hs : 0≤s := QuadraticTangZhang.secondMoment_nonneg q
  have hAs : 1/13≤a*s := by
    have h : (1+a)^2≤13*a := by
      by_cases hh : a≤1
      · nlinarith only [ha,mul_le_mul_of_nonneg_left hh hp.le]
      · nlinarith only [le_of_not_ge hh,mul_le_mul_of_nonneg_left ha6 hp.le]
    nlinarith only [hF,mul_le_mul_of_nonneg_right h hs]
  have hmR : (320000:ℝ)≤m := by exact_mod_cast hm
  have hω : 32≤((m+1:ℕ):ℝ)*(a*s/4)^2 := by
    push_cast
    have h := mul_le_mul hmR (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/52) (by linarith only [hAs] : 1/52≤a*s/4) 2) (sq_nonneg _) (by norm_num)
    nlinarith only [h,sq_nonneg (a*s/4)]
  exact v.compact_moderate_excludes_thirty (by omega) ζ hζ ha6 hμ (by change 6*μ≤a*s; linarith only [h0]) hsize hω hdev

theorem EndpointViolation.compact_shifted_from_320000 {m : ℕ} (hm : 320000≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6) (hdr : 1/100≤(mean (reciprocalFamily a ζ)).re)
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4 ≤ (∑ j, |‖z j‖-1|)/((m:ℝ)+1)) : False := by
  have hmR : (320000:ℝ)≤m := by exact_mod_cast hm
  apply v.compact_high_drift_320000 hm ζ hζ ha ha6 (lt_of_lt_of_le (by norm_num) hdr) _ hdev
  nlinarith only [mul_le_mul hmR (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/100) hdr 2) (sq_nonneg _) (by norm_num)]

theorem EndpointViolation.compact_shifted_from_450000 {m : ℕ} (hm : 450000≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6) (hdr : 1/300≤(mean (reciprocalFamily a ζ)).re)
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4 ≤ (∑ j, |‖z j‖-1|)/((m:ℝ)+1)) : False := by
  by_cases h : (mean (reciprocalFamily a ζ)).re≤1/110
  · exact v.compact_signed_window_450000 hm ζ hζ ha ha6 hdr h hdev
  have hmR : (450000:ℝ)≤m := by exact_mod_cast hm
  apply v.compact_high_drift_320000 (by omega) ζ hζ ha ha6 (lt_of_lt_of_le (by norm_num) hdr) _ hdev
  nlinarith only [mul_le_mul hmR (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/110) (le_of_not_ge h) 2) (sq_nonneg _) (by norm_num)]

end Borcea
