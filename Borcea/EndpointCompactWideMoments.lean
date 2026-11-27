import Borcea.EndpointTenthAdaptiveMoments

namespace Borcea
open BorceaVariance

private theorem wide_physical_moment_cell {a l u m W J X N K D C : ℝ} (hD : 0<D) (hC : 0≤C) (hlo : l≤a) (hhi : a≤u)
    (hl : 0<l) (hw : 0≤W) (hm : 0≤m) (hj : 0≤J) (hx : 0≤X) (hn : 0≤N)
    (hk : m≤K*W) (hd : D*X≤m) (hJ : a*J≤2*(1+a)*X) (hM : a*N^2≤2*m*X)
    (cJ : 2*(1+u)*K≤D*l*(23/100)) (cM : 2*K^2 ≤ D*l*C^2) :
    J≤(23/100)*W ∧ N≤C*W := by
  have hu : 0≤u := hl.le.trans (hlo.trans hhi)
  constructor
  · apply (mul_le_mul_iff_right₀ (mul_pos hD hl)).mp
    have h := ((mul_le_mul_of_nonneg_right hlo hj).trans hJ).trans
      (mul_le_mul_of_nonneg_right (show 2*(1+a)≤2*(1+u) by linarith) hx)
    nlinarith only [mul_le_mul_of_nonneg_left h hD.le,
      mul_le_mul_of_nonneg_left (hd.trans hk) (by positivity : 0≤2*(1+u)),mul_le_mul_of_nonneg_right cJ hw]
  · apply (pow_le_pow_iff_left₀ hn (by positivity) (by decide : (2:ℕ)≠0)).mp
    apply (mul_le_mul_iff_right₀ (mul_pos hD hl)).mp
    nlinarith only [mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hlo (sq_nonneg N)).trans hM) hD.le,
      mul_le_mul_of_nonneg_left hd hm,pow_le_pow_left₀ hm hk 2,
      mul_le_mul_of_nonneg_right cM (sq_nonneg W)]

/-- Once the mark reaches a tenth, a real reciprocal mean up to one hundredth
still supplies the angular and linear mass estimates used by the Gaussian integral. -/
theorem EndpointViolation.compact_hundredth_moments {m : ℕ} (hm : 0<m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 1/10≤a) (ha6 : a≤6) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hd : (mean (reciprocalFamily a ζ)).re ≤ 1/100) :
    let q := reciprocalFamily a ζ
    let W := ∑ j, ‖q j‖^2
    (∑ j,(q j).im^2) ≤ (23/100)*W ∧ ‖∑ j,q j‖ ≤ (1/2)*W ∧ (m:ℝ)≤(17/2)*W := by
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
  change (∑j,(q j).re)/(m:ℝ)≤1/100 at hμ
  rw [←Complex.re_sum,div_le_iff₀ hmR] at hμ
  have hdr : 100*M.re≤(m:ℝ) := by dsimp only [M]; linarith only [hμ]
  have floor (u : ℝ) (hu : a≤u) : (m:ℝ) ≤ (1+u)^2*W :=
    hw.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by linarith [v.radius_pos]) (by linarith) 2) hW)
  have cell (l u K : ℝ) (hl : 0<l) (hlo : l≤a) (hhi : a≤u)
      (hF : (m:ℝ)≤K*W) (hK : K≤17/2)
      (cj : 2*(1+u)*K ≤ 100*l*(23/100)) (cm : 2*K^2 ≤ 100*l*(1/2)^2) :
      J≤23/100*W ∧ ‖M‖≤1/2*W ∧ (m:ℝ)≤(17/2)*W := by
    obtain ⟨hja,hma⟩ := wide_physical_moment_cell (D:=100) (by norm_num) (by norm_num)
      hlo hhi hl hW hmR.le hJ hx (norm_nonneg _) hF hdr hj hn cj cm
    exact ⟨hja,hma,hF.trans (mul_le_mul_of_nonneg_right hK hW)⟩
  by_cases h0 : a≤145/1000
  · have hF := v.compact_slack_floor hm ζ hζ (d:=1/100) (c:=9983/10000) (K:=1/(9983/10000)^2)
      (by norm_num) (by norm_num) (by linarith only [h0]) (by norm_num) (by linarith only [h0]) (by norm_num) hd
    exact cell _ _ _ (by norm_num) ha h0 hF (by norm_num) (by norm_num) (by norm_num)
  by_cases h1 : a≤615/1000
  · have hF := v.compact_slack_floor hm ζ hζ (d:=1/100) (c:=9844/10000) (K:=1/(9844/10000)^2)
      (by norm_num) (by norm_num) (by linarith only [h1]) (by norm_num) (by linarith only [h1]) (by norm_num) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h0) h1 hF (by norm_num) (by norm_num) (by norm_num)
  by_cases h2 : a≤1587/1000
  · have hF := v.compact_slack_floor hm ζ hζ (d:=1/100) (c:=6048/10000) (K:=1/(6048/10000)^2)
      (by norm_num) (by norm_num) (by linarith only [h2]) (by norm_num) (by linarith only [h2]) (by norm_num) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h1) h2 hF (by norm_num) (by norm_num) (by norm_num)
  by_cases h3 : a≤2028/1000
  · have hF := v.compact_slack_floor hm ζ hζ (d:=1/100) (c:=4740/10000) (K:=1/(4740/10000)^2)
      (by norm_num) (by norm_num) (by linarith only [h3]) (by norm_num) (by linarith only [h3]) (by norm_num) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h2) h3 hF (by norm_num) (by norm_num) (by norm_num)
  by_cases h4 : a≤2847/1000
  · have hF := physical_floor_of_scalars hm v ζ hζ (d:=1/100) (c:=4457/10000) (K:=1/(4457/10000)^2)
      (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h3)) (sub_nonneg.mpr h4),(le_of_not_ge h3),h4])
      (by norm_num) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h3) h4 hF (by norm_num) (by norm_num) (by norm_num)
  by_cases h5 : a≤3340/1000
  · have hF := physical_floor_of_scalars hm v ζ hζ (d:=1/100) (c:=4095/10000) (K:=1/(4095/10000)^2)
      (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h4)) (sub_nonneg.mpr h5),(le_of_not_ge h4),h5])
      (by norm_num) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h4) h5 hF (by norm_num) (by norm_num) (by norm_num)
  by_cases h6 : a≤3721/1000
  · have hF := v.compact_signed_square_floor hm ζ hζ (d:=1/100) (c:=1865/10000) (K:=1/((3340/1000)*(1865/10000)^2+((1865/10000)+1/100)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h5)) (sub_nonneg.mpr h6),(le_of_not_ge h5),h6])
      (by linarith only [(le_of_not_ge h5)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h5) h6 hF (by norm_num) (by norm_num) (by norm_num)
  by_cases h7 : a≤4110/1000
  · have hF := v.compact_signed_square_floor hm ζ hζ (d:=1/100) (c:=1741/10000) (K:=1/((3721/1000)*(1741/10000)^2+((1741/10000)+1/100)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h6)) (sub_nonneg.mpr h7),(le_of_not_ge h6),h7])
      (by linarith only [(le_of_not_ge h6)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h6) h7 hF (by norm_num) (by norm_num) (by norm_num)
  by_cases h8 : a≤4483/1000
  · have hF := v.compact_signed_square_floor hm ζ hζ (d:=1/100) (c:=1633/10000) (K:=1/((4110/1000)*(1633/10000)^2+((1633/10000)+1/100)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h7)) (sub_nonneg.mpr h8),(le_of_not_ge h7),h8])
      (by linarith only [(le_of_not_ge h7)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h7) h8 hF (by norm_num) (by norm_num) (by norm_num)
  by_cases h9 : a≤4824/1000
  · have hF := v.compact_signed_square_floor hm ζ hζ (d:=1/100) (c:=1543/10000) (K:=1/((4483/1000)*(1543/10000)^2+((1543/10000)+1/100)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h8)) (sub_nonneg.mpr h9),(le_of_not_ge h8),h9])
      (by linarith only [(le_of_not_ge h8)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h8) h9 hF (by norm_num) (by norm_num) (by norm_num)
  by_cases h10 : a≤5127/1000
  · have hF := v.compact_signed_square_floor hm ζ hζ (d:=1/100) (c:=1470/10000) (K:=1/((4824/1000)*(1470/10000)^2+((1470/10000)+1/100)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h9)) (sub_nonneg.mpr h10),(le_of_not_ge h9),h10])
      (by linarith only [(le_of_not_ge h9)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h9) h10 hF (by norm_num) (by norm_num) (by norm_num)
  by_cases h11 : a≤5385/1000
  · have hF := v.compact_signed_square_floor hm ζ hζ (d:=1/100) (c:=1412/10000) (K:=1/((5127/1000)*(1412/10000)^2+((1412/10000)+1/100)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h10)) (sub_nonneg.mpr h11),(le_of_not_ge h10),h11])
      (by linarith only [(le_of_not_ge h10)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h10) h11 hF (by norm_num) (by norm_num) (by norm_num)
  by_cases h12 : a≤5604/1000
  · have hF := v.compact_signed_square_floor hm ζ hζ (d:=1/100) (c:=1366/10000) (K:=1/((5385/1000)*(1366/10000)^2+((1366/10000)+1/100)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h11)) (sub_nonneg.mpr h12),(le_of_not_ge h11),h12])
      (by linarith only [(le_of_not_ge h11)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h11) h12 hF (by norm_num) (by norm_num) (by norm_num)
  by_cases h13 : a≤5783/1000
  · have hF := v.compact_signed_square_floor hm ζ hζ (d:=1/100) (c:=1330/10000) (K:=1/((5604/1000)*(1330/10000)^2+((1330/10000)+1/100)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h12)) (sub_nonneg.mpr h13),(le_of_not_ge h12),h13])
      (by linarith only [(le_of_not_ge h12)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h12) h13 hF (by norm_num) (by norm_num) (by norm_num)
  by_cases h14 : a≤5929/1000
  · have hF := v.compact_signed_square_floor hm ζ hζ (d:=1/100) (c:=1302/10000) (K:=1/((5783/1000)*(1302/10000)^2+((1302/10000)+1/100)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h13)) (sub_nonneg.mpr h14),(le_of_not_ge h13),h14])
      (by linarith only [(le_of_not_ge h13)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h13) h14 hF (by norm_num) (by norm_num) (by norm_num)
  by_cases h15 : a≤5999/1000
  · have hF := v.compact_signed_square_floor hm ζ hζ (d:=1/100) (c:=1289/10000) (K:=1/((5929/1000)*(1289/10000)^2+((1289/10000)+1/100)^2))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h14)) (sub_nonneg.mpr h15),(le_of_not_ge h14),h15])
      (by linarith only [(le_of_not_ge h14)]) hd
    exact cell _ _ _ (by norm_num) (le_of_not_ge h14) h15 hF (by norm_num) (by norm_num) (by norm_num)
  have hF := v.compact_signed_square_floor hm ζ hζ (d:=1/100) (c:=1288/10000) (K:=1/((5999/1000)*(1288/10000)^2+((1288/10000)+1/100)^2))
    (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h15)) (sub_nonneg.mpr ha6),(le_of_not_ge h15),ha6])
    (by linarith only [(le_of_not_ge h15)]) hd
  exact cell _ _ _ (by norm_num) (le_of_not_ge h15) ha6 hF (by norm_num) (by norm_num) (by norm_num)

end Borcea
