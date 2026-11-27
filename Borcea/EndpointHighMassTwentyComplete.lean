import Borcea.EndpointModerateSixteenComplete
import Borcea.EndpointSixthTwentyImaginary
import Borcea.EndpointHighMassShiftedCells
import Borcea.EndpointPositiveGaussianPhysical

namespace Borcea
open BorceaVariance MeasureTheory Set

/-- All moderate drift on the first fifth of the marked disk, from degree 1501. -/
theorem EndpointViolation.moderate_twenty_from1501 {m : ℕ} (hm : 1500≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 1/10≤a) (hA : a≤1/5) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hd : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)) : False := by
  by_cases small : a≤4/25
  · exact v.moderate_sixteen_exclusion (by omega) ha small ζ hζ hd
  let q := reciprocalFamily a ζ
  let M := ∑j,q j
  let W := ∑j,‖q j‖^2
  let J := ∑j,(q j).im^2
  let Q := ∑j,q j^2
  have hp := v.radius_pos
  have hm0 : 0<m := by omega
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm0
  have h1500 : (1500:ℝ)≤m := by exact_mod_cast hm
  have hsum := sum_eq_card_mul_mean hm0 q
  have hMr : M.re=(m:ℝ)*(mean q).re := by dsimp only [M]; rw [hsum]; simp
  have hMi : M.im=(m:ℝ)*(mean q).im := by dsimp only [M]; rw [hsum]; simp
  have hW : W=(m:ℝ)*secondMoment q := sum_sq_eq_card_mul_secondMoment hm0 q
  obtain ⟨hwm,_,hr,ang,curv,hn,_⟩ := v.gaussian_reciprocal_moments hm0 ζ hζ
  change W≤(m:ℝ) at hwm
  change 0≤M.re at hr
  change a*J≤2*(1+a)*M.re at ang
  change Q.re=W-2*J at curv
  change ‖Q‖≤W at hn
  have hf := (v.compact_inner_mass_floor (by omega) ha hA ζ hζ).1
  change 1-a^2≤secondMoment q at hf
  have hs : 24/25≤secondMoment q := by linarith only [hf,pow_le_pow_left₀ hp.le hA 2]
  have floor : (24/25)*(m:ℝ)≤W := by linarith only [hW,mul_le_mul_of_nonneg_left hs hmR.le]
  have hw : 0<W := by linarith only [floor,hmR]
  have wmin : 1440≤W := by linarith only [floor,h1500]
  have x36 : 36≤a^2*W := by
    have aa := pow_le_pow_left₀ (by norm_num : 0≤(4/25:ℝ)) (le_of_not_ge small) 2
    nlinarith only [mul_le_mul aa wmin (by norm_num) (sq_nonneg a)]
  have hscale : 6*M.re≤a*W := by
    change 6*(mean q).re≤a*secondMoment q at hd
    rw [hMr,hW]; nlinarith only [mul_le_mul_of_nonneg_left hd hmR.le]
  have s1 : secondMoment q≤1 := by
    apply (mul_le_mul_iff_right₀ hmR).mp; simpa only [mul_one,← hW] using hwm
  have hμ : (mean q).re≤a/6 := by
    change 6*(mean q).re≤a*secondMoment q at hd
    nlinarith only [hd,mul_le_mul_of_nonneg_left s1 hp.le]
  have hib := v.sixth_twenty_imaginary (by omega) hA ζ hζ hμ
  change |(mean q).im|≤31/25*a at hib
  have him : |M.im|≤(1292/1000)*a*W := by
    rw [hMi,abs_mul,abs_of_pos hmR]
    nlinarith only [mul_le_mul_of_nonneg_left hib hmR.le,mul_le_mul_of_nonneg_left floor hp.le,mul_nonneg hp.le hmR.le]
  have hNorm : ‖M‖≤(131/100)*a*W := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : (2:ℕ)≠0)).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    have re := pow_le_pow_left₀ hr (show M.re≤a*W/6 by linarith only [hscale]) 2
    have im := pow_le_pow_left₀ (abs_nonneg _) him 2
    rw [sq_abs] at im; nlinarith only [re,im,sq_nonneg (a*W)]
  have rootsq := Real.sq_sqrt hw.le
  have size (d : ℝ) (d0 : 0≤d) (dy : 1≤d^2*(a^2*W)) : Real.sqrt W+‖M‖≤a*W*(131/100+d) := by
    have rt : Real.sqrt W≤d*a*W := by
      apply (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) (by decide : (2:ℕ)≠0)).mp
      nlinarith only [rootsq,mul_le_mul_of_nonneg_right dy hw.le]
    nlinarith only [rt,hNorm]
  have root6 : 6≤a*Real.sqrt W := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : (2:ℕ)≠0)).mp
    rw [mul_pow,rootsq]; linarith only [x36]
  have j0 : 0≤J := Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hang : a*J≤(12/5)*M.re := by nlinarith only [ang,mul_le_mul_of_nonneg_right hA hr]
  have j2 : J≤(2/5)*W := by apply (mul_le_mul_iff_right₀ hp).mp; nlinarith only [hang,hscale]
  have dg : (5/2)*J≤M.re*Real.sqrt W := by
    nlinarith only [mul_le_mul_of_nonneg_right root6 j0,mul_le_mul_of_nonneg_right hang (Real.sqrt_nonneg W)]
  have low := markedGaussianAdjoint_scaled_angle M Q hw hr curv hn j2 dg
  have lo : 85/100≤(Real.sqrt W+‖M‖)*‖∫u : ℝ in Ioi 0,Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)‖ := by
    simpa [markedGaussianAdjoint,markedGaussianPhase,neg_add_rev,sub_eq_add_neg,add_comm] using low
  have hq (j : Fin m) : ‖q j‖≤1 := by
    have hh : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ]; simp
    have h := v.outside _ (Polynomial.isRoot_of_mem_roots hh)
    rw [v.mark_eq,dist_eq_norm] at h; exact (norm_inv _).trans_le (inv_le_one_of_one_le₀ h.le)
  have pr := v.middle_full_primitive_radius hm0 ζ hζ
  by_cases inn : a≤9/50
  · have aJ : a*J≤(59/25)*M.re := by nlinarith only [ang,mul_le_mul_of_nonneg_right inn hr]
    have jU : J≤(59/150)*W := by apply (mul_le_mul_iff_right₀ hp).mp; nlinarith only [aJ,hscale]
    have b := size (17/100) (by norm_num) (by linarith only [x36])
    exact lo.not_gt (shifted_inner_window_36 q hq M Q rfl rfl rfl hw hp inn x36 hr curv j0 jU aJ
      (by convert b using 1 <;> ring) hwm pr)
  have x46 : 46≤a^2*W := by
    have aa := pow_le_pow_left₀ (by norm_num : 0≤(9/50:ℝ)) (le_of_not_ge inn) 2
    nlinarith only [mul_le_mul aa wmin (by norm_num) (sq_nonneg a)]
  have b := size (15/100) (by norm_num) (by linarith only [x46])
  exact lo.not_gt (shifted_inner_window_46 q hq M Q rfl rfl rfl hw hp hA x46 hr curv j0 j2 hang
    (by convert b using 1 <;> ring) hwm pr)

end Borcea
