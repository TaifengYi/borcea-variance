import Borcea.EndpointMiddleScaledCore
import Borcea.EndpointCompactMomentFloor

namespace Borcea
open BorceaVariance

theorem EndpointViolation.middle_low_seventeen_moments {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6) (hd : (mean (reciprocalFamily a ζ)).re≤17/1000) :
    let q := reciprocalFamily a ζ; let W := ∑j,‖q j‖^2
    (∑j,(q j).im^2)≤39/100*W ∧ (m:ℝ)≤11*W := by
  let q := reciprocalFamily a ζ
  let W := ∑j,‖q j‖^2
  let J := ∑j,(q j).im^2
  let R := ∑j,(q j).re
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm
  change R/(m:ℝ)≤17/1000 at hd
  have hdr := (div_le_iff₀ hmp).mp hd
  have hw : 0≤W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hj0 : 0≤J := Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨_,_,hr,hj,_,_,_⟩ := v.gaussian_reciprocal_moments hm ζ hζ
  rw [Complex.re_sum] at hr hj
  change 0≤R at hr; change a*J≤2*(1+a)*R at hj
  have cell (l u K : ℝ) (hl : 0<l) (hlo : l≤a) (hhi : a≤u)
      (hK : (m:ℝ)≤K*W) (h1 : K≤11) (h2 : 2*(1+u)*K*(17/1000)≤l*(39/100)) : J≤39/100*W ∧ (m:ℝ)≤11*W := by
    refine ⟨?_,hK.trans (mul_le_mul_of_nonneg_right h1 hw)⟩
    apply (mul_le_mul_iff_right₀ hl).mp
    nlinarith only [hj,mul_le_mul_of_nonneg_right hlo hj0,mul_le_mul_of_nonneg_right hhi hr,
      mul_le_mul_of_nonneg_left hdr (show 0≤1+u by linarith only [hl,hlo,hhi]),
      mul_le_mul_of_nonneg_left hK (show 0≤1+u by linarith only [hl,hlo,hhi]),mul_le_mul_of_nonneg_right h2 hw]
  by_cases h0 : a≤140/1000
  · have h := v.compact_slack_floor hm ζ hζ (d:=17/1000) (c:=997/1000) (K:=1/(997/1000)^2)
      (by norm_num) (by norm_num) (by linarith only [h0]) (by norm_num) (by linarith only [h0]) (by norm_num) hd
    exact cell _ _ _ (by norm_num) ha h0 h (by norm_num) (by norm_num)
  by_cases h1 : a≤540/1000
  · have h := v.compact_slack_floor hm ζ hζ (d:=17/1000) (c:=980/1000) (K:=1/(980/1000)^2)
      (by norm_num) (by norm_num) (by linarith only [h1]) (by norm_num) (by linarith only [h1]) (by norm_num) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h0) h1 h (by norm_num) (by norm_num)
  by_cases h2 : a≤1470/1000
  · have h := v.compact_slack_floor hm ζ hζ (d:=17/1000) (c:=633/1000) (K:=1/(633/1000)^2)
      (by norm_num) (by norm_num) (by linarith only [h2]) (by norm_num) (by linarith only [h2]) (by norm_num) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h1) h2 h (by norm_num) (by norm_num)
  by_cases h3 : a≤2155/1000
  · have h := v.compact_slack_floor hm ζ hζ (d:=17/1000) (c:=434/1000) (K:=1/(434/1000)^2)
      (by norm_num) (by norm_num) (by linarith only [h3]) (by norm_num) (by linarith only [h3]) (by norm_num) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h2) h3 h (by norm_num) (by norm_num)
  by_cases h4 : a≤2755/1000
  · have h := v.compact_signed_square_floor hm ζ hζ (d:=17/1000) (c:=214/1000) (K:=1/((2155/1000)*(214/1000)^2+((214/1000)+17/1000)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h3)) (sub_nonneg.mpr h4),(le_of_not_ge h3),h4]) (by linarith only [(le_of_not_ge h3)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h3) h4 h (by norm_num) (by norm_num)
  by_cases h5 : a≤3445/1000
  · have h := v.compact_signed_square_floor hm ζ hζ (d:=17/1000) (c:=189/1000) (K:=1/((2755/1000)*(189/1000)^2+((189/1000)+17/1000)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h4)) (sub_nonneg.mpr h5),(le_of_not_ge h4),h5]) (by linarith only [(le_of_not_ge h4)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h4) h5 h (by norm_num) (by norm_num)
  by_cases h6 : a≤4110/1000
  · have h := v.compact_signed_square_floor hm ζ hζ (d:=17/1000) (c:=167/1000) (K:=1/((3445/1000)*(167/1000)^2+((167/1000)+17/1000)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h5)) (sub_nonneg.mpr h6),(le_of_not_ge h5),h6]) (by linarith only [(le_of_not_ge h5)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h5) h6 h (by norm_num) (by norm_num)
  by_cases h7 : a≤4680/1000
  · have h := v.compact_signed_square_floor hm ζ hζ (d:=17/1000) (c:=151/1000) (K:=1/((4110/1000)*(151/1000)^2+((151/1000)+17/1000)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h6)) (sub_nonneg.mpr h7),(le_of_not_ge h6),h7]) (by linarith only [(le_of_not_ge h6)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h6) h7 h (by norm_num) (by norm_num)
  by_cases h8 : a≤5160/1000
  · have h := v.compact_signed_square_floor hm ζ hζ (d:=17/1000) (c:=139/1000) (K:=1/((4680/1000)*(139/1000)^2+((139/1000)+17/1000)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h7)) (sub_nonneg.mpr h8),(le_of_not_ge h7),h8]) (by linarith only [(le_of_not_ge h7)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h7) h8 h (by norm_num) (by norm_num)
  by_cases h9 : a≤5535/1000
  · have h := v.compact_signed_square_floor hm ζ hζ (d:=17/1000) (c:=131/1000) (K:=1/((5160/1000)*(131/1000)^2+((131/1000)+17/1000)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h8)) (sub_nonneg.mpr h9),(le_of_not_ge h8),h9]) (by linarith only [(le_of_not_ge h8)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h8) h9 h (by norm_num) (by norm_num)
  by_cases h10 : a≤5780/1000
  · have h := v.compact_signed_square_floor hm ζ hζ (d:=17/1000) (c:=126/1000) (K:=1/((5535/1000)*(126/1000)^2+((126/1000)+17/1000)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h9)) (sub_nonneg.mpr h10),(le_of_not_ge h9),h10]) (by linarith only [(le_of_not_ge h9)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h9) h10 h (by norm_num) (by norm_num)
  by_cases h11 : a≤5980/1000
  · have h := v.compact_signed_square_floor hm ζ hζ (d:=17/1000) (c:=122/1000) (K:=1/((5780/1000)*(122/1000)^2+((122/1000)+17/1000)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h10)) (sub_nonneg.mpr h11),(le_of_not_ge h10),h11]) (by linarith only [(le_of_not_ge h10)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h10) h11 h (by norm_num) (by norm_num)
  have h := v.compact_signed_square_floor hm ζ hζ (d:=17/1000) (c:=121/1000) (K:=1/((5980/1000)*(121/1000)^2+((121/1000)+17/1000)^2))
    (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h11)) (sub_nonneg.mpr ha6),(le_of_not_ge h11),ha6]) (by linarith only [(le_of_not_ge h11)]) hd
  exact cell _ _ _ (by norm_num) (le_of_not_ge h11) ha6 h (by norm_num) (by norm_num)

end Borcea
