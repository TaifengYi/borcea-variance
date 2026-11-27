import Borcea.EndpointBridgeLowDrift300
import Borcea.EndpointTenthAdaptiveMoments
import Borcea.EndpointMiddleGaussian
import Borcea.EndpointGaussianComplete

namespace Borcea
open Set MeasureTheory BorceaVariance

/-- On the outer compact annulus the angular moment costs at most four times the
real reciprocal sum. This pays for the local Gaussian error once the total
reciprocal square mass reaches 300. -/
theorem EndpointViolation.outer_low_drift_of_mass {m : ℕ} (hm : 0 < m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 1 ≤ a) (ha6 : a ≤ 6) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    (hd : (mean (reciprocalFamily a ζ)).re ≤ 1/300)
    (hw : 300 ≤ ∑ j, ‖reciprocalFamily a ζ j‖^2) : False := by
  let q := reciprocalFamily a ζ
  let W := ∑j, ‖q j‖^2
  let M := ∑j, q j
  let Q := ∑j, q j^2
  let J := ∑j, (q j).im^2
  let V := Real.sqrt W + ‖M‖
  let h : ℝ := 9/50
  change 300 ≤ W at hw
  have hw0 : 0 ≤ W := by linarith
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  obtain ⟨hWu,_,hX,hA,hQr,hQn,_⟩ := v.gaussian_reciprocal_moments hm ζ hζ
  change W ≤ (m:ℝ) at hWu
  change 0 ≤ M.re at hX
  change a*J ≤ 2*(1+a)*M.re at hA
  change Q.re = W-2*J at hQr
  change ‖Q‖ ≤ W at hQn
  obtain ⟨hj,hn,hmw⟩ := v.tenth_mass_moments_300 hm (by linarith) ha6 ζ hζ hd
  change J ≤ 9/100*W at hj
  change ‖M‖ ≤ 26/100*W at hn
  change (m:ℝ) ≤ 8*W at hmw
  have hJ : J ≤ 4*M.re := by
    apply (mul_le_mul_iff_right₀ v.radius_pos).mp
    nlinarith only [hA,mul_le_mul_of_nonneg_right ha hX]
  have hQ : 82/100*W ≤ Q.re := by linarith only [hj,hQr]
  have hD : (17/40+3/41)*W ≤ Q.re/2+50/9*M.re := by linarith only [hJ,hQr,hX,hw0]
  change (∑ j,(q j).re)/(m:ℝ)≤1/300 at hd
  rw [←Complex.re_sum,div_le_iff₀ hmR] at hd
  change M.re ≤ _ at hd
  have hR : M.re ≤ (8/300)*W := by linarith only [hd,hmw]
  have hroot : Real.sqrt W ≤ 6/100*W := (Real.sqrt_le_left (by positivity)).mpr
    (by nlinarith only [mul_le_mul_of_nonneg_right hw hw0,hw0])
  have hV : V ≤ 32/100*W := by dsimp only [V]; linarith only [hn,hroot]
  have hq j : ‖q j‖≤1 := by
    have hj' : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    have hf := v.outside _ (Polynomial.isRoot_of_mem_roots hj')
    change ‖((a:ℂ)-ζ j)⁻¹‖≤1
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (by simpa only [v.mark_eq,dist_eq_norm] using hf.le)
  have hP : a*Real.exp (1-a) ≤ 1 := by
    rw [show 1-a=-(a-1) by ring,Real.exp_neg,←div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp (a-1)]
  apply v.middle_gaussian_contradiction_radius endpoint_gaussian_sector hm ζ hζ
    (C:=32/100) (D:=17/40) (G:=46/1000) (T:=161/1000) (P:=1) (by norm_num) hD
    hP (by norm_num) (by norm_num)
    ⟨by change 216≤W; linarith,hWu,hX,by change 81/100*W≤Q.re; linarith,hQn,hV⟩
  · have H := finite_gaussian_far_bound M Q (h:=h) (by norm_num [h]) hX (by linarith)
    have hden : 0 < M.re+h*Q.re := by dsimp only [h]; linarith only [hX,hQ,hw]
    have he : Real.exp (-h*M.re-Q.re*h^2/2) ≤ 1/48 := by
      apply (Real.exp_le_exp.mpr (show -h*M.re-Q.re*h^2/2 ≤ -(398/100) by
        dsimp only [h]; linarith only [hQ,hX,hw])).trans
      rw [Real.exp_neg,inv_eq_one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      exact (by norm_num : (48:ℝ) ≤ (27/10)^3*(1+(398/100-3)+(398/100-3)^2/2)).trans
        (exp_lower_quadratic_after_nat 3 (by norm_num))
    apply (mul_le_mul hV H (norm_nonneg _) (by positivity : 0≤32/100*W)).trans
    rw [←mul_div_assoc,div_le_iff₀ hden]
    dsimp only [h]
    nlinarith only [mul_le_mul_of_nonneg_left he (by positivity : 0≤32/100*W),hQ,hX,hw]
  · let φ := (W*h^2-2*M.re*h)/(2*(1+h))
    let d := (W*h^2+2*W*h-2*M.re)/(2*(1+h)^2)
    have hd' : 121/1000*W ≤ d := by
      dsimp only [d,h]; rw [le_div_iff₀ (by norm_num)]; linarith only [hR,hw0]
    have hφ : 289/100 ≤ φ := by
      dsimp only [φ,h]; rw [le_div_iff₀ (by norm_num)]; linarith only [hR,hw]
    have hdpos : 0<d := by linarith
    have hE : Real.exp (-φ) ≤ 1/(33/2) := by
      rw [Real.exp_neg,inv_eq_one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      apply le_trans _ (Real.exp_le_exp.mpr hφ)
      exact (by norm_num : (33/2:ℝ) ≤ (27/10)^2*(1+(289/100-2)+(289/100-2)^2/2)).trans
        (exp_lower_quadratic_after_nat 2 (by norm_num))
    have H := reciprocal_segment_tail q hq (h:=h) (a:=a) (W:=W) (X:=M.re)
      (by norm_num [h]) (by dsimp only [h]; linarith) rfl (Complex.re_sum _ _) hX
      (fun u hu hu' => v.segment_factor_budget hm ζ hζ (by dsimp only [h] at hu; linarith) hu') hdpos
    change ‖_‖ ≤ Real.exp (-φ)/d at H
    apply (mul_le_mul hV H (norm_nonneg _) (by positivity : 0≤32/100*W)).trans
    rw [←mul_div_assoc,div_le_iff₀ hdpos]
    nlinarith only [hd',mul_le_mul_of_nonneg_left hE (by positivity : 0≤32/100*W),hw]

theorem EndpointViolation.outer_low_drift_from2401 {m : ℕ} (hm : 2400 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 1 ≤ a) (ha6 : a ≤ 6) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    (hd : (mean (reciprocalFamily a ζ)).re ≤ 1/300) : False := by
  apply v.outer_low_drift_of_mass (by omega) ha ha6 ζ hζ hd
  have h := (v.tenth_mass_moments_300 (by omega) (by linarith) ha6 ζ hζ hd).2.2
  have hm' : (2400 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

/-- Across the whole compact annulus, a real reciprocal mean at most 1/300
is impossible from degree 2401. -/
theorem EndpointViolation.compact_low_drift_from2401 {m : ℕ} (hm : 2400 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 1/10 ≤ a) (ha6 : a ≤ 6) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    (hd : (mean (reciprocalFamily a ζ)).re ≤ 1/300) : False := by
  rcases le_total a 1 with h | h
  · exact v.subunit_low_drift_from300 (by omega) ha h ζ hζ hd
  · exact v.outer_low_drift_from2401 hm h ha6 ζ hζ hd

end Borcea
