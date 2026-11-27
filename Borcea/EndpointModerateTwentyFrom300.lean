import Borcea.EndpointModerateTwentyGaussian
import Borcea.EndpointHighMassShiftedCells
import Borcea.EndpointInnerTwentyPanelJoin
import Borcea.EndpointInnerTwentyPanelWindow
import Borcea.EndpointModerateSixteenComplete
namespace Borcea
open BorceaVariance MeasureTheory Set

/-- All moderate drift on the first fifth of the marked disk, from degree 300. -/
theorem EndpointViolation.moderate_twenty_from300 {m : ℕ} (hm : 299≤m)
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
  have h299 : (299:ℝ)≤m := by exact_mod_cast hm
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
  have wmin : 7176/25≤W := by linarith only [floor,h299]
  let X := a^2*W
  have xPos : 0<X := by dsimp only [X]; positivity
  have mass := CompactFock.compact_mass_thresholds hm v ζ hζ ha hA
  have base : 1242/125≤X := by
    have m0 := mass.1
    dsimp only [X]; nlinarith only [m0,mul_le_mul_of_nonneg_right floor (sq_nonneg a)]
  have inner (hi : a≤9/50) : 1272/125≤X := by
    have m1 := mass.2.2.2.2 (by linarith only [hi])
    dsimp only [X]; nlinarith only [m1,mul_le_mul_of_nonneg_right floor (sq_nonneg a)]
  have hscale : 6*M.re≤a*W := by
    change 6*(mean q).re≤a*secondMoment q at hd
    rw [hMr,hW]; nlinarith only [mul_le_mul_of_nonneg_left hd hmR.le]
  have s1 : secondMoment q≤1 := by
    apply (mul_le_mul_iff_right₀ hmR).mp; simpa only [mul_one,←hW] using hwm
  have hμ : (mean q).re≤a/6 := by
    change 6*(mean q).re≤a*secondMoment q at hd
    nlinarith only [hd,mul_le_mul_of_nonneg_left s1 hp.le]
  have hang : a*J≤(12/5)*M.re := by nlinarith only [ang,mul_le_mul_of_nonneg_right hA hr]
  have j2 : J≤(2/5)*W := by apply (mul_le_mul_iff_right₀ hp).mp; nlinarith only [hang,hscale]
  have curve : (24/125)*(m:ℝ)≤Q.re := by linarith only [curv,j2,floor]
  have hib := v.sixth_tilted_twenty_imaginary_rebate hm hA ζ hζ hμ curve
  change |(mean q).im|≤103/100*a-1/((m:ℝ)*a) at hib
  let s := 1/X
  have s0 : 0≤s := by dsimp only [s]; positivity
  have s1' : s≤1/2 := by dsimp only [s]; exact one_div_le_one_div_of_le (by norm_num) (by linarith only [base])
  have ring1 : (m:ℝ)*(1/((m:ℝ)*a))=a*W*s := by dsimp only [s,X]; field_simp
  have him : |M.im|≤a*W*(103/96-s) := by
    rw [hMi,abs_mul,abs_of_pos hmR]
    have h := mul_le_mul_of_nonneg_left hib hmR.le
    rw [mul_sub,ring1] at h
    nlinarith only [h,mul_le_mul_of_nonneg_left floor hp.le]
  have hNorm : ‖M‖≤a*W*(11/10-s) := by
    have positive : 0≤11/10-s := by linarith only [s1']
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : (2:ℕ)≠0)).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    have re := pow_le_pow_left₀ hr (show M.re≤a*W/6 by linarith only [hscale]) 2
    have im := pow_le_pow_left₀ (abs_nonneg _) him 2
    rw [sq_abs] at im
    nlinarith only [re,im,mul_le_mul_of_nonneg_right s1' (sq_nonneg (a*W)),sq_nonneg (a*W)]
  have j0 : 0≤J := Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hq (j : Fin m) : ‖q j‖≤1 := by
    have hh : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ]; simp
    have h := v.outside _ (Polynomial.isRoot_of_mem_roots hh)
    rw [v.mark_eq,dist_eq_norm] at h; exact (norm_inv _).trans_le (inv_le_one_of_one_le₀ h.le)
  have lo := v.moderate_twenty_gaussian_sector hm ha hA ζ hζ hd
  change 85/100≤(Real.sqrt W+‖M‖)*‖∫u : ℝ in Ioi 0,Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)‖ at lo
  have pr := v.middle_full_primitive_radius hm0 ζ hζ
  have size (d : ℝ) (d0 : 0≤d) (dy : 1≤d^2*X) : Real.sqrt W≤d*a*W := by
    apply (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) (by decide : (2:ℕ)≠0)).mp
    dsimp only [X] at dy
    nlinarith only [Real.sq_sqrt hw.le,mul_le_mul_of_nonneg_right dy hw.le]
  have big (hi : a≤9/50) (x : 36≤X) : False := by
    have aJ : a*J≤(59/25)*M.re := by nlinarith only [ang,mul_le_mul_of_nonneg_right hi hr]
    have jU : J≤(59/150)*W := by apply (mul_le_mul_iff_right₀ hp).mp; nlinarith only [aJ,hscale]
    apply lo.not_gt (shifted_inner_window_36 q hq M Q rfl rfl rfl hw hp hi x hr curv j0 jU aJ _ hwm pr)
    have h := size (17/100) (by norm_num) (by linarith only [x])
    nlinarith only [h,hNorm,mul_nonneg (mul_nonneg hp.le hw.le) s0,mul_nonneg hp.le hw.le]
  by_cases m46 : 46≤X
  · apply lo.not_gt (shifted_inner_window_46 q hq M Q rfl rfl rfl hw hp hA m46 hr curv j0 j2 hang _ hwm pr)
    have h := size (15/100) (by norm_num) (by linarith only [m46])
    nlinarith only [h,hNorm,mul_nonneg (mul_nonneg hp.le hw.le) s0,mul_nonneg hp.le hw.le]
  have xhi (hi : a≤9/50) : X≤36 := by by_contra! h; exact big hi h.le
  obtain ⟨b,al,au,aU,aL,xL,xl,xu,xU,d0,d1,price⟩ :=
    InnerTwentyPanels.bounded_mass_cover (le_of_not_ge small) hA wmin rfl base inner (le_of_not_ge m46) xhi
  have rt := size (b.rootBound:ℝ) d0 (d1.trans (mul_le_mul_of_nonneg_left xl (sq_nonneg _)))
  have hi := one_div_le_one_div_of_le xPos xu
  have vn : Real.sqrt W+‖M‖≤a*W*(11/10+(b.rootBound:ℝ)-1/(b.xu:ℝ)) := by
    change 1/(b.xu:ℝ)≤s at hi
    nlinarith only [rt,hNorm,mul_le_mul_of_nonneg_left hi (mul_nonneg hp.le hw.le)]
  have up := InnerTwentyPanels.row_window q hq b M Q rfl rfl rfl hw hp al au aU aL xL xl xu xU hr hscale curv ang vn hwm pr
  exact (lo.trans up).not_gt (by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_lt (K:=ℝ)).mpr price)

end Borcea
