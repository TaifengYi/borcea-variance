import Borcea.EndpointModerateSixteenTransfer
import Borcea.EndpointModerateSixteenSector
import Borcea.EndpointBridgeFockBoxes300

namespace Borcea
open BorceaVariance Set MeasureTheory

/-- At every degree from 300, moderate reciprocal drift excludes the entire
marked annulus from one tenth through four twenty-fifths. -/
theorem EndpointViolation.moderate_sixteen_exclusion {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 1/10≤a) (hA : a≤4/25) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hd : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)) : False := by
  let q := reciprocalFamily a ζ
  let M := ∑j,q j
  let W := ∑j,‖q j‖^2
  let J := ∑j,(q j).im^2
  let Q := ∑j,q j^2
  let X := a^2*W
  let V := Real.sqrt W+‖M‖
  let b := V/(a*W)
  have hp := v.radius_pos
  have hm0 : 0<m := by omega
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm0
  have hsum := sum_eq_card_mul_mean hm0 q
  have hMr : M.re=(m:ℝ)*(mean q).re := by dsimp only [M]; rw [hsum]; simp
  have hMi : M.im=(m:ℝ)*(mean q).im := by dsimp only [M]; rw [hsum]; simp
  have hW : W=(m:ℝ)*secondMoment q := sum_sq_eq_card_mul_secondMoment hm0 q
  obtain ⟨hwm,_,hr,hAng,hQ,hqN,_⟩ := v.gaussian_reciprocal_moments hm0 ζ hζ
  change W≤(m:ℝ) at hwm
  change 0≤M.re at hr
  change a*J≤2*(1+a)*M.re at hAng
  change Q.re=W-2*J at hQ
  have hf := (v.compact_inner_mass_floor hm ha (by linarith only [hA]) ζ hζ).1
  change 1-a^2≤secondMoment q at hf
  have hs : 609/625≤secondMoment q := by linarith only [hf,pow_le_pow_left₀ hp.le hA 2]
  have hfloor : (609/625)*(m:ℝ)≤W := by linarith only [hW,mul_le_mul_of_nonneg_left hs hmR.le]
  have hw : 0<W := by linarith only [hfloor,hmR]
  have hmass := (CompactFock.compact_mass_thresholds hm v ζ hζ ha (by linarith only [hA])).2.2.2.1
    (by linarith only [hA])
  have hX : 113/10≤X := by
    change 1165/100<(m:ℝ)*a^2 at hmass
    dsimp only [X]; nlinarith only [hmass,mul_le_mul_of_nonneg_right hfloor (sq_nonneg a)]
  have hscale : 6*M.re≤a*W := by
    change 6*(mean q).re≤a*secondMoment q at hd
    rw [hMr,hW]; nlinarith only [mul_le_mul_of_nonneg_left hd hmR.le]
  have hang : a*J≤(58/25)*M.re := by
    nlinarith only [hAng,mul_le_mul_of_nonneg_right hA hr]
  have hj : J≤(29/75)*W := by
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith only [hang,hscale]
  have hc : 0<Q.re := by linarith only [hQ,hj,hw]
  have hib := v.moderate_sixteen_imaginary hm ha hA ζ hζ
  change |(mean q).im|/a≤J/(m:ℝ)+289/500-(4/5)/((m:ℝ)*a^2) at hib
  have him : |M.im|≤(49/50)*a*W := by
    rw [hMi,abs_mul,abs_of_pos hmR]
    have he := (div_le_iff₀ hp).mp (show |(mean q).im|/a≤J/(m:ℝ)+289/500 by
      linarith only [hib,show 0≤(4/5)/((m:ℝ)*a^2) by positivity])
    have e := mul_le_mul_of_nonneg_left he hmR.le
    field_simp at e
    nlinarith only [e,mul_le_mul_of_nonneg_left hfloor hp.le,mul_le_mul_of_nonneg_left hj hp.le,
      mul_nonneg hp.le hw.le]
  have hmN : ‖M‖≤a*W := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hp.le hw.le) (by decide : (2:ℕ)≠0)).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    have hre := pow_le_pow_left₀ hr (show M.re≤a*W/6 by linarith only [hscale]) 2
    have him' := pow_le_pow_left₀ (abs_nonneg _) him 2
    rw [sq_abs] at him'
    nlinarith only [hre,him',sq_nonneg (a*W)]
  have va : V≤a*W*b := by dsimp only [b]; rw [mul_div_cancel₀ _ (mul_pos hp hw).ne']
  have hb : 0≤b := by dsimp [b,V]; positivity
  have bs (d : ℝ) (hd0 : 0≤d) (hd1 : 1≤d^2*X) : b≤1+d := by
    have rootsq := Real.sq_sqrt hw.le
    have hrt : Real.sqrt W≤d*a*W := by
      apply (pow_le_pow_iff_left₀ (Real.sqrt_nonneg W) (by positivity) (by decide : (2:ℕ)≠0)).mp
      dsimp only [X] at hd1
      nlinarith only [rootsq,mul_le_mul_of_nonneg_right hd1 hw.le]
    dsimp only [b,V]; rw [div_le_iff₀ (mul_pos hp hw)]
    linarith only [hmN,hrt]
  have damp (u : ℝ) (h0 : 0≤u) (h : u≤a) : (7/25)*W*u^2≤M.re*u+Q.re*u^2/2 := by
    have J0 : 0≤J := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
    have hh : u*J≤(58/25)*M.re := (mul_le_mul_of_nonneg_right h J0).trans hang
    nlinarith only [mul_le_mul_of_nonneg_right hh h0,congrArg (fun v : ℝ=>v*u^2) hQ,
      mul_le_mul_of_nonneg_right hj (sq_nonneg u),mul_nonneg hw.le (sq_nonneg u)]
  have inner (u : ℝ) (h0 : 0≤u) (h : u≤(7/10)*a) : (7/20)*W*u^2≤M.re*u+Q.re*u^2/2 := by
    have J0 : 0≤J := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
    have hh : u*J≤(7/10)*(58/25)*M.re := by
      nlinarith only [mul_le_mul_of_nonneg_right h J0,hang]
    nlinarith only [mul_le_mul_of_nonneg_right hh h0,congrArg (fun v : ℝ=>v*u^2) hQ,
      mul_le_mul_of_nonneg_right hj (sq_nonneg u),mul_nonneg hw.le (sq_nonneg u)]
  have deriv : (39/100)*a*W≤M.re+a*Q.re := by
    nlinarith only [hang,congrArg (fun v : ℝ=>a*v) hQ,mul_le_mul_of_nonneg_left hj hp.le,mul_nonneg hp.le hw.le]
  have hqn (j : Fin m) : ‖q j‖≤1 := by
    have hj' : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    have h := v.outside _ (Polynomial.isRoot_of_mem_roots hj')
    rw [v.mark_eq,dist_eq_norm] at h
    exact (norm_inv _).trans_le (inv_le_one_of_one_le₀ h.le)
  have low := v.moderate_sixteen_gaussian_sector hm ha hA ζ hζ hd
  have upp := ModerateSixteen.product_window q hqn M Q rfl rfl rfl hp hA hw hr hc damp inner deriv hb va hwm
    (v.middle_full_primitive_radius hm0 ζ hζ)
  exact (not_lt_of_ge (low.trans upp)) (ModerateSixteen.scalar_cost hX hb bs)

end Borcea
