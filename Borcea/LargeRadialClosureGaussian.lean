import Borcea.LargeRadialClosureMoments

namespace Borcea

private theorem integral_cubic_gaussian {c H : ℝ} (hc : 0<c) :
    (∫ u : ℝ in 0..H, u^3*Real.exp (-c*u^2)) ≤ 1/(2*c^2) := by
  let F (u : ℝ) := -(1+c*u^2)*Real.exp (-c*u^2)/(2*c^2)
  have hd (u : ℝ) : HasDerivAt F (u^3*Real.exp (-c*u^2)) u := by
    have h1 := ((((hasDerivAt_id u).pow 2).const_mul c).const_add 1).neg
    have h2 := (((hasDerivAt_id u).pow 2).const_mul (-c)).exp
    convert (h1.mul h2).div_const (2*c^2) using 1 <;> first | rfl | (dsimp [F]; field_simp; ring)
  have hcF : Continuous (fun u : ℝ => u^3*Real.exp (-c*u^2)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hcF.intervalIntegrable _ _)]
  dsimp [F]; norm_num only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,Real.exp_zero,mul_one]
  have hp := mul_nonneg (show 0≤1+c*H^2 by positivity) (Real.exp_pos (-c*H^2)).le
  rw [sub_div',le_div_iff₀ (by positivity)]; field_simp; simp only [neg_mul] at hp; nlinarith
  positivity

/-- Cubic error for the complex primitive on its initial interval. The
bound uses the real drift and the physical reciprocal-square mass W. -/
theorem radial_local_gaussian_error (s : Multiset ℂ)
    (hs : ∀ q ∈ s, ‖q‖≤1)
    (hpos : 0 ≤ s.sum.re)
    (hW : 0 < (s.map (fun q => ‖q‖^2)).sum)
    {F : ℝ} (hF : 0 < F)
    (hdec : (F+3/41)*(s.map (fun q => ‖q‖^2)).sum ≤
      (s.map (fun q => q^2)).sum.re/2 + (50/9)*s.sum.re) :
    let W := (s.map (fun q => ‖q‖^2)).sum
    let Q := (s.map (fun q => q^2)).sum
    W*‖∫ u : ℝ in 0..(9/50), ((s.map (fun q => 1-(u:ℂ)*q)).prod -
      Complex.exp (-(u:ℂ)*s.sum-(u:ℂ)^2/2*Q))‖ ≤ 25/(123*F^2) := by
  let W := (s.map (fun q => ‖q‖^2)).sum
  let Q := (s.map (fun q => q^2)).sum
  let c := F*W
  change (F+3/41)*W ≤ Q.re/2+(50/9)*s.sum.re at hdec
  change 0 < W at hW
  have hc : 0<c := by dsimp [c]; positivity
  have hcF : Continuous (fun u : ℝ => ((50/123)*W)*(u^3*Real.exp (-c*u^2))) := by fun_prop
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ:=MeasureTheory.volume)
    (g:=fun u : ℝ => ((50/123)*W)*(u^3*Real.exp (-c*u^2))) (by norm_num : (0:ℝ)≤9/50)
    (Filter.Eventually.of_forall (fun u (hu : u ∈ Set.Ioc (0:ℝ) (9/50)) => by
      have hp := gaussian_product_error s hu.1.le hu.2 (by norm_num : (9/50:ℝ)<1) hs
      let A := -(u:ℂ)*s.sum-(u:ℂ)^2/2*Q
      let D := (50/123)*u^3*W
      change ‖(s.map (fun q => 1-(u:ℂ)*q)).prod-Complex.exp A‖ ≤ _
      change _ ≤ u^3/(3*(1-9/50))*W * Real.exp (A.re + u^3/(3*(1-9/50))*W) at hp
      have hDdef : u^3/(3*(1-9/50))*W = D := by dsimp [D]; ring
      rw [hDdef] at hp
      have hA : A.re = -u*s.sum.re-u^2/2*Q.re := by
        dsimp [A]
        rw [← Complex.ofReal_neg,← Complex.ofReal_pow,← Complex.ofReal_ofNat (n:=2),
          ← Complex.ofReal_div]
        simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      have hD : 0 ≤ D := by dsimp [D]; positivity [hu.1]
      have he : A.re + D ≤ -c*u^2 := by
        rw [hA]; dsimp [D,c]
        have hmu := mul_nonneg (mul_nonneg hu.1.le hpos) (sub_nonneg.mpr hu.2)
        nlinarith only [hmu,mul_le_mul_of_nonneg_left hdec (sq_nonneg u),
          mul_le_mul_of_nonneg_left hu.2 (mul_nonneg (sq_nonneg u) hW.le)]
      apply hp.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hD).trans_eq _)
      dsimp [D]; ring)) (hcF.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at h
  have hu := (mul_le_mul_of_nonneg_left h hW.le).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (integral_cubic_gaussian (H:=9/50) hc) (by positivity : 0≤50/123*W)) hW.le)
  apply hu.trans
  dsimp [c]; field_simp; ring_nf; exact le_rfl

/-- The 0.668 weighted local-error estimate in the radius-six proof.
Splitting the real drift at 0.016 retains enough quadratic damping to
bound the weighted error without differentiating the product. -/
theorem radial_weighted_gaussian_error (s : Multiset ℂ)
    (hs : ∀ q ∈ s, ‖q‖≤1) {K : ℝ} (hK : 350 ≤ K)
    (hpos : 0 ≤ s.sum.re) (hd : s.sum.re ≤ K/40)
    (hMass : ‖s.sum‖^2 ≤ 2*K*s.sum.re)
    (hW : (1543/2500)*K < (s.map (fun q => ‖q‖^2)).sum)
    (hWmax : (s.map (fun q => ‖q‖^2)).sum ≤ (4/3)*K)
    (hQ : (81/100)*(s.map (fun q => ‖q‖^2)).sum ≤ (s.map (fun q => q^2)).sum.re) :
    let W := (s.map (fun q => ‖q‖^2)).sum
    let Q := (s.map (fun q => q^2)).sum
    (Real.sqrt W+‖s.sum‖)*‖∫ u : ℝ in 0..(9/50), ((s.map (fun q => 1-(u:ℂ)*q)).prod -
      Complex.exp (-(u:ℂ)*s.sum-(u:ℂ)^2/2*Q))‖ ≤ 167/250 := by
  let W := (s.map (fun q => ‖q‖^2)).sum
  let Q := (s.map (fun q => q^2)).sum
  let E := ‖∫ u : ℝ in 0..(9/50), ((s.map (fun q => 1-(u:ℂ)*q)).prod -
      Complex.exp (-(u:ℂ)*s.sum-(u:ℂ)^2/2*Q))‖
  have he : 0 ≤ E := norm_nonneg _
  change (1543/2500)*K < W at hW
  change W ≤ (4/3)*K at hWmax
  change (81/100)*W ≤ Q.re at hQ
  have hWp : 0 < W := by linarith
  have hk : 0 ≤ K := by linarith
  have hsqrt : Real.sqrt W ≤ (69/1000)*W := by
    apply (Real.sqrt_le_left (by positivity)).2
    nlinarith only [mul_nonneg hWp.le (show 0 ≤ W-216 by linarith)]
  change (Real.sqrt W+‖s.sum‖)*E ≤ _
  by_cases lo : s.sum.re ≤ (2/125)*K
  · have hnorm : ‖s.sum‖ ≤ (179/1000)*K := by
      apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
      nlinarith only [hMass,mul_le_mul_of_nonneg_left lo hk,sq_nonneg K]
    have h := radial_local_gaussian_error s hs hpos hWp (F:=331/1000) (by norm_num) (by
      change _*W ≤ Q.re/2+(50/9)*s.sum.re; linarith)
    change W*E ≤ _ at h
    have hb : Real.sqrt W+‖s.sum‖ ≤ (36/100)*W := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right hb he,h]
  · have hnorm : ‖s.sum‖ ≤ (224/1000)*K := by
      apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
      nlinarith only [hMass,mul_le_mul_of_nonneg_left hd hk,sq_nonneg K]
    have h := radial_local_gaussian_error s hs hpos hWp (F:=39/100) (by norm_num) (by
      change _*W ≤ Q.re/2+(50/9)*s.sum.re; linarith)
    change W*E ≤ _ at h
    have hb : Real.sqrt W+‖s.sum‖ ≤ (435/1000)*W := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right hb he,h]

end Borcea