import Borcea.EndpointCompactReciprocalFloor

namespace Borcea
open BorceaVariance

/-- A radius-dependent reciprocal-drift allowance across the compact
annulus when the Gaussian approximation permits a linear mass of 0.26 W. -/
theorem EndpointViolation.compact_adaptive_gaussian_moments {m : ℕ} (hm : 148≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 1/100≤a) (ha6 : a≤6) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hd : (mean (reciprocalFamily a ζ)).re ≤ 1/900)
    (hs : a<1/25 → (mean (reciprocalFamily a ζ)).re ≤ 1/1250)
    (ht : a<1/50 → (mean (reciprocalFamily a ζ)).re ≤ 1/2400) :
    let q := reciprocalFamily a ζ
    let W := ∑ j, ‖q j‖^2
    (∑ j,(q j).im^2) ≤ (9/100)*W ∧ ‖∑ j,q j‖ ≤ (26/100)*W ∧ (∑ j,q j).re ≤ (2/100)*W := by
  let q := reciprocalFamily a ζ
  let W := ∑ j, ‖q j‖^2
  let M := ∑ j,q j
  let J := ∑ j,(q j).im^2
  have hW : 0≤W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hJ : 0≤J := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmR : 0<(m:ℝ) := by exact_mod_cast (by omega : 0<m)
  obtain ⟨_,hw,hx,hj,_,_,hn⟩ := v.gaussian_reciprocal_moments (by omega) ζ hζ
  change (m:ℝ) ≤ (1+a)^2*W at hw
  change 0≤M.re at hx
  change a*J ≤ 2*(1+a)*M.re at hj
  change a*‖M‖^2 ≤ 2*(m:ℝ)*M.re at hn
  have drift (D : ℝ) (hD : 0<D) (h : (mean q).re≤1/D) : D*M.re≤(m:ℝ) := by
    change (∑j,(q j).re)/(m:ℝ)≤1/D at h
    rw [←Complex.re_sum,div_le_div_iff₀ hmR hD] at h
    dsimp only [M]; linarith only [h]
  have floor (u : ℝ) (hu : a≤u) : (m:ℝ) ≤ (1+u)^2*W :=
    hw.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by linarith [v.radius_pos]) (by linarith) 2) hW)
  have signedFloor (c : ℝ) (hc : 0<c) (hak : (c+1/900)*a^2 ≤ 2*(a-1)) :
      (m:ℝ)≤(1/c^2)*W :=
    physical_floor_of_scalars (by omega) v ζ hζ hc.le (by positivity) hak
      (by rw [one_div_mul_cancel (sq_pos_of_pos hc).ne']) hd
  have cell (l u K D : ℝ) (hD : 0<D) (hl : 0<l) (hlo : l≤a) (hhi : a≤u)
      (hF : (m:ℝ)≤K*W) (hX : D*M.re≤m)
      (cj : 2*(1+u)*K ≤ D*l*(9/100)) (cm : 2*K^2 ≤ D*l*(26/100)^2) :
      J≤9/100*W ∧ ‖M‖≤26/100*W :=
    compact_physical_moment_cell hD (by norm_num) hlo hhi hl hW hmR.le hJ hx (norm_nonneg _)
      hF hX hj hn cj cm
  have small (l u D : ℝ) (hl : 0<l) (hD : 0<D) (hlo : l≤a) (hhi : a≤u) (hu : u≤1/10)
      (hX : D*M.re≤m) (cJ : 2*(1+u)*(1+u)^2 ≤ D*l*(9/100))
      (cN : 9*u*(1+u)^2≤26/100) : J≤9/100*W ∧ ‖M‖≤26/100*W := by
    have h0 : 0≤u := hl.le.trans (hlo.trans hhi)
    have hF := floor u hhi
    have hμ := v.median_small_reciprocal hm (hhi.trans hu) ζ hζ
    have hmn : ‖M‖ ≤ (m:ℝ)*(9*u) := by
      dsimp only [M]
      rw [sum_eq_card_mul_mean (by omega),norm_mul,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (by linarith only [hμ,hhi]) hmR.le
    constructor
    · apply (mul_le_mul_iff_right₀ (mul_pos hD hl)).mp
      have h := ((mul_le_mul_of_nonneg_right hlo hJ).trans hj).trans
        (mul_le_mul_of_nonneg_right (show 2*(1+a)≤2*(1+u) by linarith) hx)
      nlinarith only [mul_le_mul_of_nonneg_left h hD.le,
        mul_le_mul_of_nonneg_left (hX.trans hF) (by positivity : 0≤2*(1+u)),mul_le_mul_of_nonneg_right cJ hW]
    · nlinarith only [hmn,mul_le_mul_of_nonneg_right hF (by positivity : 0≤9*u),mul_le_mul_of_nonneg_right cN hW]
  have stats : J≤9/100*W ∧ ‖M‖≤26/100*W := by
    by_cases h0 : a<1/50
    · exact small _ _ _ (by norm_num) (by norm_num) ha h0.le (by norm_num)
        (drift 2400 (by norm_num) (ht h0)) (by norm_num) (by norm_num)
    by_cases h1 : a<27/1000
    · exact small _ _ _ (by norm_num) (by norm_num) (le_of_not_gt h0) h1.le (by norm_num)
        (drift 1250 (by norm_num) (hs (by linarith))) (by norm_num) (by norm_num)
    by_cases h2 : a<32/1000
    · exact cell _ _ _ 1250 (by norm_num) (by norm_num) (le_of_not_gt h1) h2.le (floor _ h2.le)
        (drift _ (by norm_num) (hs (by linarith))) (by norm_num) (by norm_num)
    by_cases h3 : a<40/1000
    · exact cell _ _ _ 1250 (by norm_num) (by norm_num) (le_of_not_gt h2) h3.le (floor _ h3.le)
        (drift _ (by norm_num) (hs (by linarith))) (by norm_num) (by norm_num)
    by_cases h4 : a<49/1000
    · exact cell _ _ _ 900 (by norm_num) (by norm_num) (le_of_not_gt h3) h4.le (floor _ h4.le)
        (drift _ (by norm_num) hd) (by norm_num) (by norm_num)
    by_cases h5 : a<104/1000
    · exact cell _ _ _ 900 (by norm_num) (by norm_num) (le_of_not_gt h4) h5.le (floor _ h5.le)
        (drift _ (by norm_num) hd) (by norm_num) (by norm_num)
    by_cases h6 : a<332/1000
    · exact cell _ _ _ 900 (by norm_num) (by norm_num) (le_of_not_gt h5) h6.le (floor _ h6.le)
        (drift _ (by norm_num) hd) (by norm_num) (by norm_num)
    by_cases h7 : a<781/1000
    · exact cell _ _ _ 900 (by norm_num) (by norm_num) (le_of_not_gt h6) h7.le (floor _ h7.le)
        (drift _ (by norm_num) hd) (by norm_num) (by norm_num)
    by_cases h8 : a<1206/1000
    · exact cell _ _ _ 900 (by norm_num) (by norm_num) (le_of_not_gt h7) h8.le (floor _ h8.le)
        (drift _ (by norm_num) hd) (by norm_num) (by norm_num)
    by_cases h9 : a<1459/1000
    · exact cell _ _ _ 900 (by norm_num) (by norm_num) (le_of_not_gt h8) h9.le (floor _ h9.le)
        (drift _ (by norm_num) hd) (by norm_num) (by norm_num)
    by_cases h10 : a<3780/1000
    · have hc := signedFloor (388/1000) (by norm_num) (by
        nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_gt h9)) (sub_nonneg.mpr h10.le),(le_of_not_gt h9),h10.le])
      exact cell _ _ _ 900 (by norm_num) (by norm_num) (le_of_not_gt h9) h10.le hc
        (drift _ (by norm_num) hd) (by norm_num) (by norm_num)
    by_cases h11 : a<5278/1000
    · have hc := signedFloor (306/1000) (by norm_num) (by
        nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_gt h10)) (sub_nonneg.mpr h11.le),(le_of_not_gt h10),h11.le])
      exact cell _ _ _ 900 (by norm_num) (by norm_num) (le_of_not_gt h10) h11.le hc
        (drift _ (by norm_num) hd) (by norm_num) (by norm_num)
    by_cases h12 : a<5858/1000
    · have hc := signedFloor (282/1000) (by norm_num) (by
        nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_gt h11)) (sub_nonneg.mpr h12.le),(le_of_not_gt h11),h12.le])
      exact cell _ _ _ 900 (by norm_num) (by norm_num) (le_of_not_gt h11) h12.le hc
        (drift _ (by norm_num) hd) (by norm_num) (by norm_num)
    have hc := signedFloor (276/1000) (by norm_num) (by
        nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_gt h12)) (sub_nonneg.mpr ha6),(le_of_not_gt h12),ha6])
    exact cell _ _ _ 900 (by norm_num) (by norm_num) (le_of_not_gt h12) ha6 hc
        (drift _ (by norm_num) hd) (by norm_num) (by norm_num)
  have h18 : (m:ℝ)≤18*W := by
    by_cases h3 : a≤3
    · linarith only [floor 3 h3,hW]
    have hc := signedFloor (1/4) (by norm_num) (by
      nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h3)) (sub_nonneg.mpr ha6),ha6,h3])
    linarith only [hc,hW]
  exact ⟨stats.1,stats.2,by change M.re≤_; linarith only [drift 900 (by norm_num) hd,h18,hW]⟩

end Borcea
