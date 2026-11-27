import Borcea.EndpointCompactMomentFloor

namespace Borcea
open BorceaVariance

/-- Once the mark reaches a tenth, a real reciprocal mean up to one three-hundredth
still supplies the angular and linear mass estimates used by the Gaussian integral. -/
theorem EndpointViolation.tenth_mass_moments_300 {m : ℕ} (hm : 0<m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 1/10≤a) (ha6 : a≤6) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hd : (mean (reciprocalFamily a ζ)).re ≤ 1/300) :
    let q := reciprocalFamily a ζ
    let W := ∑ j, ‖q j‖^2
    (∑ j,(q j).im^2) ≤ (9/100)*W ∧ ‖∑ j,q j‖ ≤ (26/100)*W ∧ (m:ℝ)≤8*W := by
  let q := reciprocalFamily a ζ
  let W := ∑ j, ‖q j‖^2
  let M := ∑ j,q j
  let J := ∑ j,(q j).im^2
  have hW : 0≤W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hJ : 0≤J := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  obtain ⟨_,hw,hx,hj,_,_,hn⟩ := v.gaussian_reciprocal_moments hm ζ hζ
  change (m:ℝ) ≤ (1+a)^2*W at hw
  change 0≤M.re at hx
  change a*J ≤ 2*(1+a)*M.re at hj
  change a*‖M‖^2 ≤ 2*(m:ℝ)*M.re at hn
  have hμ := hd
  change (∑j,(q j).re)/(m:ℝ)≤1/300 at hμ
  rw [←Complex.re_sum,div_le_iff₀ hmR] at hμ
  have hdr : 300*M.re≤(m:ℝ) := by dsimp only [M]; linarith only [hμ]
  have floor (u : ℝ) (hu : a≤u) : (m:ℝ) ≤ (1+u)^2*W :=
    hw.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by linarith [v.radius_pos]) (by linarith) 2) hW)
  have cell (l u K : ℝ) (hl : 0<l) (hlo : l≤a) (hhi : a≤u)
      (hF : (m:ℝ)≤K*W) (hK : K≤8)
      (cj : 2*(1+u)*K ≤ 300*l*(9/100)) (cm : 2*K^2 ≤ 300*l*(26/100)^2) :
      J≤9/100*W ∧ ‖M‖≤26/100*W ∧ (m:ℝ)≤8*W := by
    obtain ⟨hja,hma⟩ := compact_physical_moment_cell (D:=300) (by norm_num) (by norm_num)
      hlo hhi hl hW hmR.le hJ hx (norm_nonneg _) hF hdr hj hn cj cm
    exact ⟨hja,hma,hF.trans (mul_le_mul_of_nonneg_right hK hW)⟩
  by_cases h0 : a≤343/1000
  · have hF := v.compact_slack_floor hm ζ hζ (c:=9981/10000) (K:=1/(9981/10000)^2)
      (by norm_num) (by norm_num) (by linarith only [h0]) (by norm_num) (by linarith only [h0]) (by norm_num) hd
    exact cell _ _ _ (by norm_num) ha h0 hF (by norm_num) (by norm_num) (by norm_num)
  by_cases h1 : a≤1342/1000
  · have hF := v.compact_slack_floor hm ζ hζ (c:=7325/10000) (K:=1/(7325/10000)^2)
      (by norm_num) (by norm_num) (by linarith only [h1]) (by norm_num) (by linarith only [h1]) (by norm_num) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h0) h1 hF (by norm_num) (by norm_num) (by norm_num)
  by_cases h2 : a≤1894/1000
  · have hF := v.compact_slack_floor hm ζ hζ (c:=5209/10000) (K:=1/(5209/10000)^2)
      (by norm_num) (by norm_num) (by linarith only [h2]) (by norm_num) (by linarith only [h2]) (by norm_num) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h1) h2 hF (by norm_num) (by norm_num) (by norm_num)
  by_cases h3 : a≤2480/1000
  · have hF := physical_floor_of_scalars hm v ζ hζ (c:=4779/10000) (K:=1/(4779/10000)^2)
      (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h2)) (sub_nonneg.mpr h3),(le_of_not_ge h2),h3])
      (by norm_num) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h2) h3 hF (by norm_num) (by norm_num) (by norm_num)
  by_cases h4 : a≤2924/1000
  · have hF := physical_floor_of_scalars hm v ζ hζ (c:=4467/10000) (K:=1/(4467/10000)^2)
      (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h3)) (sub_nonneg.mpr h4),(le_of_not_ge h3),h4])
      (by norm_num) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h3) h4 hF (by norm_num) (by norm_num) (by norm_num)
  by_cases h5 : a≤3168/1000
  · have hF := physical_floor_of_scalars hm v ζ hζ (c:=4287/10000) (K:=1/(4287/10000)^2)
      (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h4)) (sub_nonneg.mpr h5),(le_of_not_ge h4),h5])
      (by norm_num) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h4) h5 hF (by norm_num) (by norm_num) (by norm_num)
  by_cases h6 : a≤3379/1000
  · have hF := v.compact_signed_square_floor hm ζ hζ (d:=1/300) (c:=2050/10000) (K:=1/((3168/1000)*(2050/10000)^2+((2050/10000)+1/300)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h5)) (sub_nonneg.mpr h6),(le_of_not_ge h5),h6])
      (by linarith only [(le_of_not_ge h5)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h5) h6 hF (by norm_num) (by norm_num) (by norm_num)
  by_cases h7 : a≤3611/1000
  · have hF := v.compact_signed_square_floor hm ζ hζ (d:=1/300) (c:=1969/10000) (K:=1/((3379/1000)*(1969/10000)^2+((1969/10000)+1/300)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h6)) (sub_nonneg.mpr h7),(le_of_not_ge h6),h7])
      (by linarith only [(le_of_not_ge h6)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h6) h7 hF (by norm_num) (by norm_num) (by norm_num)
  by_cases h8 : a≤3857/1000
  · have hF := v.compact_signed_square_floor hm ζ hζ (d:=1/300) (c:=1887/10000) (K:=1/((3611/1000)*(1887/10000)^2+((1887/10000)+1/300)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h7)) (sub_nonneg.mpr h8),(le_of_not_ge h7),h8])
      (by linarith only [(le_of_not_ge h7)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h7) h8 hF (by norm_num) (by norm_num) (by norm_num)
  by_cases h9 : a≤4109/1000
  · have hF := v.compact_signed_square_floor hm ζ hζ (d:=1/300) (c:=1808/10000) (K:=1/((3857/1000)*(1808/10000)^2+((1808/10000)+1/300)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h8)) (sub_nonneg.mpr h9),(le_of_not_ge h8),h9])
      (by linarith only [(le_of_not_ge h8)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h8) h9 hF (by norm_num) (by norm_num) (by norm_num)
  by_cases h10 : a≤4353/1000
  · have hF := v.compact_signed_square_floor hm ζ hζ (d:=1/300) (c:=1736/10000) (K:=1/((4109/1000)*(1736/10000)^2+((1736/10000)+1/300)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h9)) (sub_nonneg.mpr h10),(le_of_not_ge h9),h10])
      (by linarith only [(le_of_not_ge h9)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h9) h10 hF (by norm_num) (by norm_num) (by norm_num)
  by_cases h11 : a≤4588/1000
  · have hF := v.compact_signed_square_floor hm ζ hζ (d:=1/300) (c:=1671/10000) (K:=1/((4353/1000)*(1671/10000)^2+((1671/10000)+1/300)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h10)) (sub_nonneg.mpr h11),(le_of_not_ge h10),h11])
      (by linarith only [(le_of_not_ge h10)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h10) h11 hF (by norm_num) (by norm_num) (by norm_num)
  by_cases h12 : a≤4803/1000
  · have hF := v.compact_signed_square_floor hm ζ hζ (d:=1/300) (c:=1615/10000) (K:=1/((4588/1000)*(1615/10000)^2+((1615/10000)+1/300)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h11)) (sub_nonneg.mpr h12),(le_of_not_ge h11),h12])
      (by linarith only [(le_of_not_ge h11)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h11) h12 hF (by norm_num) (by norm_num) (by norm_num)
  by_cases h13 : a≤5002/1000
  · have hF := v.compact_signed_square_floor hm ζ hζ (d:=1/300) (c:=1566/10000) (K:=1/((4803/1000)*(1566/10000)^2+((1566/10000)+1/300)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h12)) (sub_nonneg.mpr h13),(le_of_not_ge h12),h13])
      (by linarith only [(le_of_not_ge h12)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h12) h13 hF (by norm_num) (by norm_num) (by norm_num)
  by_cases h14 : a≤5177/1000
  · have hF := v.compact_signed_square_floor hm ζ hζ (d:=1/300) (c:=1525/10000) (K:=1/((5002/1000)*(1525/10000)^2+((1525/10000)+1/300)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h13)) (sub_nonneg.mpr h14),(le_of_not_ge h13),h14])
      (by linarith only [(le_of_not_ge h13)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h13) h14 hF (by norm_num) (by norm_num) (by norm_num)
  by_cases h15 : a≤5333/1000
  · have hF := v.compact_signed_square_floor hm ζ hζ (d:=1/300) (c:=1490/10000) (K:=1/((5177/1000)*(1490/10000)^2+((1490/10000)+1/300)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h14)) (sub_nonneg.mpr h15),(le_of_not_ge h14),h15])
      (by linarith only [(le_of_not_ge h14)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h14) h15 hF (by norm_num) (by norm_num) (by norm_num)
  by_cases h16 : a≤5468/1000
  · have hF := v.compact_signed_square_floor hm ζ hζ (d:=1/300) (c:=1461/10000) (K:=1/((5333/1000)*(1461/10000)^2+((1461/10000)+1/300)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h15)) (sub_nonneg.mpr h16),(le_of_not_ge h15),h16])
      (by linarith only [(le_of_not_ge h15)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h15) h16 hF (by norm_num) (by norm_num) (by norm_num)
  by_cases h17 : a≤5582/1000
  · have hF := v.compact_signed_square_floor hm ζ hζ (d:=1/300) (c:=1437/10000) (K:=1/((5468/1000)*(1437/10000)^2+((1437/10000)+1/300)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h16)) (sub_nonneg.mpr h17),(le_of_not_ge h16),h17])
      (by linarith only [(le_of_not_ge h16)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h16) h17 hF (by norm_num) (by norm_num) (by norm_num)
  by_cases h18 : a≤5681/1000
  · have hF := v.compact_signed_square_floor hm ζ hζ (d:=1/300) (c:=1417/10000) (K:=1/((5582/1000)*(1417/10000)^2+((1417/10000)+1/300)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h17)) (sub_nonneg.mpr h18),(le_of_not_ge h17),h18])
      (by linarith only [(le_of_not_ge h17)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h17) h18 hF (by norm_num) (by norm_num) (by norm_num)
  by_cases h19 : a≤5766/1000
  · have hF := v.compact_signed_square_floor hm ζ hζ (d:=1/300) (c:=1400/10000) (K:=1/((5681/1000)*(1400/10000)^2+((1400/10000)+1/300)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h18)) (sub_nonneg.mpr h19),(le_of_not_ge h18),h19])
      (by linarith only [(le_of_not_ge h18)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h18) h19 hF (by norm_num) (by norm_num) (by norm_num)
  by_cases h20 : a≤5838/1000
  · have hF := v.compact_signed_square_floor hm ζ hζ (d:=1/300) (c:=1386/10000) (K:=1/((5766/1000)*(1386/10000)^2+((1386/10000)+1/300)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h19)) (sub_nonneg.mpr h20),(le_of_not_ge h19),h20])
      (by linarith only [(le_of_not_ge h19)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h19) h20 hF (by norm_num) (by norm_num) (by norm_num)
  by_cases h21 : a≤5896/1000
  · have hF := v.compact_signed_square_floor hm ζ hζ (d:=1/300) (c:=1375/10000) (K:=1/((5838/1000)*(1375/10000)^2+((1375/10000)+1/300)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h20)) (sub_nonneg.mpr h21),(le_of_not_ge h20),h21])
      (by linarith only [(le_of_not_ge h20)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h20) h21 hF (by norm_num) (by norm_num) (by norm_num)
  by_cases h22 : a≤5949/1000
  · have hF := v.compact_signed_square_floor hm ζ hζ (d:=1/300) (c:=1365/10000) (K:=1/((5896/1000)*(1365/10000)^2+((1365/10000)+1/300)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h21)) (sub_nonneg.mpr h22),(le_of_not_ge h21),h22])
      (by linarith only [(le_of_not_ge h21)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h21) h22 hF (by norm_num) (by norm_num) (by norm_num)
  by_cases h23 : a≤5992/1000
  · have hF := v.compact_signed_square_floor hm ζ hζ (d:=1/300) (c:=1357/10000) (K:=1/((5949/1000)*(1357/10000)^2+((1357/10000)+1/300)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h22)) (sub_nonneg.mpr h23),(le_of_not_ge h22),h23])
      (by linarith only [(le_of_not_ge h22)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h22) h23 hF (by norm_num) (by norm_num) (by norm_num)
  have hF := v.compact_signed_square_floor hm ζ hζ (d:=1/300) (c:=1355/10000) (K:=1/((5992/1000)*(1355/10000)^2+((1355/10000)+1/300)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h23)) (sub_nonneg.mpr ha6),(le_of_not_ge h23),ha6])
      (by linarith only [(le_of_not_ge h23)]) hd
  exact cell _ _ _ (by norm_num) (le_of_not_ge h23) ha6 hF (by norm_num) (by norm_num) (by norm_num)

/-- Once the mark reaches a tenth, a real reciprocal mean up to one five-hundredth
still supplies the angular and linear mass estimates used by the Gaussian integral. -/
theorem EndpointViolation.tenth_adaptive_gaussian_moments {m : ℕ} (hm : 0<m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 1/10≤a) (ha6 : a≤6) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hd : (mean (reciprocalFamily a ζ)).re ≤ 1/500) :
    let q := reciprocalFamily a ζ
    let W := ∑ j, ‖q j‖^2
    (∑ j,(q j).im^2) ≤ (9/100)*W ∧ ‖∑ j,q j‖ ≤ (26/100)*W ∧ (∑ j,q j).re ≤ (2/100)*W := by
  let q := reciprocalFamily a ζ
  let W := ∑ j,‖q j‖^2
  obtain ⟨hj,hn,hW⟩ := v.tenth_mass_moments_300 hm ha ha6 ζ hζ (hd.trans (by norm_num))
  change (m:ℝ)≤8*W at hW
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm
  change (∑ j,(q j).re)/(m:ℝ)≤1/500 at hd
  rw [←Complex.re_sum,div_le_iff₀ hmp] at hd
  exact ⟨hj,hn,by change (∑ j,q j).re≤(2/100)*W; linarith only [hd,hW]⟩

/-- Once the mark reaches a tenth, a real reciprocal mean up to one three-hundred-twentieth
still supplies the angular and linear mass estimates used by the Gaussian integral. -/
theorem EndpointViolation.tenth_strong_gaussian_moments {m : ℕ} (hm : 0<m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 1/10≤a) (ha6 : a≤6) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hd : (mean (reciprocalFamily a ζ)).re ≤ 1/320) :
    let q := reciprocalFamily a ζ
    let W := ∑ j, ‖q j‖^2
    (∑ j,(q j).im^2) ≤ (9/100)*W ∧ ‖∑ j,q j‖ ≤ (26/100)*W ∧ (∑ j,q j).re ≤ (1/40)*W := by
  let q := reciprocalFamily a ζ
  let W := ∑ j,‖q j‖^2
  obtain ⟨hj,hn,hW⟩ := v.tenth_mass_moments_300 hm ha ha6 ζ hζ (hd.trans (by norm_num))
  change (m:ℝ)≤8*W at hW
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm
  change (∑ j,(q j).re)/(m:ℝ)≤1/320 at hd
  rw [←Complex.re_sum,div_le_iff₀ hmp] at hd
  exact ⟨hj,hn,by change (∑ j,q j).re≤(1/40)*W; linarith only [hd,hW]⟩

end Borcea
