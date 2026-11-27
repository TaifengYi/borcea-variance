import Borcea.EndpointMiddleScaledCore
import Borcea.EndpointCompactMomentFloor

namespace Borcea
open BorceaVariance

theorem EndpointViolation.middle_low_scaled_moments {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6) (hd : (mean (reciprocalFamily a ζ)).re≤1/75) :
    let q := reciprocalFamily a ζ; let W := ∑j,‖q j‖^2
    (∑j,(q j).im^2)≤17/50*W ∧ (m:ℝ)≤10*W := by
  let q := reciprocalFamily a ζ
  let W := ∑j,‖q j‖^2
  let J := ∑j,(q j).im^2
  let R := ∑j,(q j).re
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm
  change R/(m:ℝ)≤1/75 at hd
  have hdr := (div_le_iff₀ hmp).mp hd
  have hw : 0≤W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hj0 : 0≤J := Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨_,_,hr,hj,_,_,_⟩ := v.gaussian_reciprocal_moments hm ζ hζ
  rw [Complex.re_sum] at hr hj
  change 0≤R at hr; change a*J≤2*(1+a)*R at hj
  have cell (l u K : ℝ) (hl : 0<l) (hlo : l≤a) (hhi : a≤u)
      (hK : (m:ℝ)≤K*W) (h1 : K≤10) (h2 : 2*(1+u)*K≤75*l*(17/50)) : J≤17/50*W ∧ (m:ℝ)≤10*W := by
    refine ⟨?_,hK.trans (mul_le_mul_of_nonneg_right h1 hw)⟩
    apply (mul_le_mul_iff_right₀ hl).mp
    nlinarith only [hj,mul_le_mul_of_nonneg_right hlo hj0,mul_le_mul_of_nonneg_right hhi hr,
      mul_le_mul_of_nonneg_left hdr (show 0≤1+u by linarith only [hl,hlo,hhi]),
      mul_le_mul_of_nonneg_left hK (show 0≤1+u by linarith only [hl,hlo,hhi]),mul_le_mul_of_nonneg_right h2 hw]
  by_cases h0 : a≤260/1000
  · have h := v.compact_slack_floor hm ζ hζ (d:=1/75) (c:=995/1000) (K:=1/(995/1000)^2)
      (by norm_num) (by norm_num) (by linarith only [h0]) (by norm_num) (by linarith only [h0]) (by norm_num) hd
    exact cell _ _ _ (by norm_num) ha h0 h (by norm_num) (by norm_num)
  by_cases h1 : a≤1140/1000
  · have h := v.compact_slack_floor hm ζ hζ (d:=1/75) (c:=807/1000) (K:=1/(807/1000)^2)
      (by norm_num) (by norm_num) (by linarith only [h1]) (by norm_num) (by linarith only [h1]) (by norm_num) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h0) h1 h (by norm_num) (by norm_num)
  by_cases h2 : a≤2060/1000
  · have h := v.compact_slack_floor hm ζ hζ (d:=1/75) (c:=460/1000) (K:=1/(460/1000)^2)
      (by norm_num) (by norm_num) (by linarith only [h2]) (by norm_num) (by linarith only [h2]) (by norm_num) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h1) h2 h (by norm_num) (by norm_num)
  by_cases h3 : a≤2835/1000
  · have h := v.compact_signed_square_floor hm ζ hζ (d:=1/75) (c:=214/1000) (K:=1/((2060/1000)*(214/1000)^2+((214/1000)+1/75)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h2)) (sub_nonneg.mpr h3),(le_of_not_ge h2),h3]) (by linarith only [(le_of_not_ge h2)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h2) h3 h (by norm_num) (by norm_num)
  by_cases h4 : a≤3755/1000
  · have h := v.compact_signed_square_floor hm ζ hζ (d:=1/75) (c:=182/1000) (K:=1/((2835/1000)*(182/1000)^2+((182/1000)+1/75)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h3)) (sub_nonneg.mpr h4),(le_of_not_ge h3),h4]) (by linarith only [(le_of_not_ge h3)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h3) h4 h (by norm_num) (by norm_num)
  by_cases h5 : a≤4665/1000
  · have h := v.compact_signed_square_floor hm ζ hζ (d:=1/75) (c:=155/1000) (K:=1/((3755/1000)*(155/1000)^2+((155/1000)+1/75)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h4)) (sub_nonneg.mpr h5),(le_of_not_ge h4),h5]) (by linarith only [(le_of_not_ge h4)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h4) h5 h (by norm_num) (by norm_num)
  by_cases h6 : a≤5455/1000
  · have h := v.compact_signed_square_floor hm ζ hζ (d:=1/75) (c:=136/1000) (K:=1/((4665/1000)*(136/1000)^2+((136/1000)+1/75)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h5)) (sub_nonneg.mpr h6),(le_of_not_ge h5),h6]) (by linarith only [(le_of_not_ge h5)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h5) h6 h (by norm_num) (by norm_num)
  have h := v.compact_signed_square_floor hm ζ hζ (d:=1/75) (c:=125/1000) (K:=1/((5455/1000)*(125/1000)^2+((125/1000)+1/75)^2))
    (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h6)) (sub_nonneg.mpr ha6),(le_of_not_ge h6),ha6]) (by linarith only [(le_of_not_ge h6)]) hd
  exact cell _ _ _ (by norm_num) (le_of_not_ge h6) ha6 h (by norm_num) (by norm_num)

end Borcea
