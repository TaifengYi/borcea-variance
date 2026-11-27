import Borcea.EndpointCompactRatioHigh150
import Borcea.EndpointCompactRatioMid150
import Borcea.EndpointCompactSignedDense

namespace Borcea
open BorceaVariance

/-- For real drift at least one hundredth, the signed, quadratic and
truncated-chord estimates exhaust the compact annulus from m=150000. -/
theorem EndpointViolation.compact_shifted_from_150000 {m : ℕ} (hm : 150000≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6) (hdr : 1/100≤(mean (reciprocalFamily a ζ)).re)
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4 ≤ (∑ j, |‖z j‖-1|)/((m:ℝ)+1)) : False := by
  let q := reciprocalFamily a ζ
  let μ := (mean q).re
  let s := secondMoment q
  by_cases h0 : a*s/6≤μ
  · by_cases h1 : μ≤7/20*a*s
    · exact v.compact_ratio_middle_150000 hm ζ hζ ha ha6 h0 h1 hdev
    · exact v.compact_ratio_high_150000 hm ζ hζ ha ha6 (le_of_not_ge h1) hdev
  have hp := v.radius_pos
  have hsf : 1/(1+a)^2≤s := by
    have lo := v.floor
    rw [←hζ,v.mark_eq] at lo
    simpa [s,q,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
      Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,←inv_pow] using lo
  have hs : 0<s := lt_of_lt_of_le (by positivity) hsf
  have hF := (div_le_iff₀ (by positivity)).mp hsf
  have hAs : 1/13≤a*s := by
    have h : (1+a)^2≤13*a := by
      by_cases hh : a≤1
      · nlinarith only [ha,mul_le_mul_of_nonneg_left hh hp.le]
      · nlinarith only [le_of_not_ge hh,mul_le_mul_of_nonneg_left ha6 hp.le]
    nlinarith only [hF,mul_le_mul_of_nonneg_right h hs.le]
  have hmR : (150000:ℝ)≤m := by exact_mod_cast hm
  have hω : 32≤((m+1:ℕ):ℝ)*(a*s/4)^2 := by
    push_cast
    have h := mul_le_mul hmR (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/52) (by linarith only [hAs] : 1/52≤a*s/4) 2) (sq_nonneg _) (by norm_num)
    nlinarith only [h,sq_nonneg (a*s/4)]
  have hμ : 0<μ := lt_of_lt_of_le (by norm_num) hdr
  have hscale : 6*μ≤a*s := by linarith only [h0]
  have hsize : 15≤(m:ℝ)*μ^2 := by
    nlinarith only [mul_le_mul hmR (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/100) hdr 2)
      (sq_nonneg _) (by norm_num)]
  by_cases hd : μ≤1/70
  · by_cases hden : 1/2≤s
    · exact v.compact_signed_dense_150000 hm ζ hζ ha ha6 hdr hd hden hdev
    · exact v.compact_moderate_excludes_scaled (by omega) ζ hζ ha6 hμ hscale hsize
        (by change 30*s≤(m:ℝ)*μ^2; linarith only [hsize,hden]) hω hdev
  · apply v.compact_moderate_excludes_thirty (by omega) ζ hζ ha6 hμ hscale _ hω hdev
    nlinarith only [mul_le_mul hmR (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/70) (le_of_not_ge hd) 2)
      (sq_nonneg _) (by norm_num)]

end Borcea
