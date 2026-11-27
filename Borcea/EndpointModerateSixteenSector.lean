import Borcea.EndpointModerateSixteenImaginary
import Borcea.EndpointModerateTiltedODE
import Borcea.EndpointModerateTiltedGeometry
import Borcea.EndpointCompactWideClosure

namespace Borcea
open BorceaVariance Set MeasureTheory EndpointWideGaussian

private theorem tilted_sector_rescale (M Q : ℂ) {W : ℝ} (hW : 0<W)
    (sector : let L := M/(Real.sqrt W:ℂ)
      let C := Q/(W:ℂ)
      (85/100:ℝ) ≤ (1+‖L‖)*‖∫ t : ℝ in Ioi 0,
        Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*C)‖) :
    (85/100:ℝ) ≤ (Real.sqrt W+‖M‖)*‖∫ u : ℝ in Ioi 0,
      Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)‖ := by
  let v := Real.sqrt W
  let L := M/(v:ℂ)
  let C := Q/(W:ℂ)
  let G (t : ℝ) := Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*C)
  have hv : 0 < v := Real.sqrt_pos.mpr hW
  have hv2 : v^2 = W := Real.sq_sqrt hW.le
  have hc : (v:ℂ)^2=(W:ℂ) := by exact_mod_cast hv2
  have hh := sector
  have hscale := integral_comp_mul_left_Ioi' G 0 hv
  simp only [mul_zero,Complex.real_smul] at hscale
  have hp (u : ℝ) : G (v*u) = Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q) := by
    dsimp [G,L,C]; congr 1; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hv.ne',Complex.ofReal_ne_zero.mpr hW.ne']
    rw [← hc]; ring
  simp_rw [hp] at hscale
  change _ ≤ (1+‖L‖)*‖∫ t : ℝ in Ioi 0,G t‖ at hh
  rw [← hscale,norm_mul,Complex.norm_real,Real.norm_of_nonneg hv.le] at hh
  dsimp only [L] at hh
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hv.le,← mul_assoc,
    add_mul,one_mul,div_mul_cancel₀ _ hv.ne'] at hh
  exact hh


private theorem positive_tilt_sector (M Q : ℂ) {W m a J l u v d : ℝ}
    (hW : 0<W) (hm : 0<m) (hA : 0<a) (hL : 0<M.re) (hN : ‖Q‖≤W)
    (hC : Q.re=W-2*J) (hfl : 609/625*m≤W) (hl : l*W≤J) (hu : J≤u*W)
    (hl0 : 0≤l) (hu0 : 0≤u) (hu1 : u≤2/5) (hd : 1/9≤d) (hd1 : 58/25*d≤1)
    (hr : a*J≤58/25*M.re) (hi : |M.im|≤a*(J+289/500*m))
    (num : (58/25*d)*(289/500)≤(1-58/25*d)*(609/625*l))
    (hv : 0≤v) (hvs : u≤v^2*(1-u)) (hev : (11/20)*v≤1) (hang : (1-11/20*d)*v≤11/20+d) :
    85/100≤(Real.sqrt W+‖M‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*M-((t^2/2:ℝ):ℂ)*Q)‖ := by
  apply tilted_sector_rescale M Q hW
  let L := M/(Real.sqrt W:ℂ)
  let c := Q/(W:ℂ)
  have hsd := Real.sqrt_pos.mpr hW
  have lr : 0<L.re := by dsimp [L];rw [Complex.div_ofReal_re]; positivity
  have cr : 1-2*u≤c.re := by
    dsimp [c];rw [Complex.div_ofReal_re,le_div_iff₀ hW];linarith only [hC,hu]
  have cn : ‖c‖≤1 := by dsimp [c];rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hW.le,div_le_one hW];exact hN
  have dj : 609/625*l*m≤J := by nlinarith only [hl,mul_le_mul_of_nonneg_left hfl hl0]
  have jp : (58/25*d)*(J+289/500*m)≤J := by
    nlinarith only [mul_le_mul_of_nonneg_right num hm.le,
      mul_le_mul_of_nonneg_left dj (show 0≤1-58/25*d by linarith only [hd1])]
  have d0 : 0≤d := by linarith only [hd]
  have di : d*|M.im|≤M.re := by
    nlinarith only [mul_le_mul_of_nonneg_left hi (show 0≤58/25*d by positivity),
      mul_le_mul_of_nonneg_left jp hA.le,hr]
  have dt : d*|L.im|≤L.re := by
    dsimp [L];rw [Complex.div_ofReal_re,Complex.div_ofReal_im,abs_div,abs_of_pos hsd,
      ←mul_div_assoc,div_le_div_iff_of_pos_right hsd];exact di
  have dn : ‖L‖≤10*L.re := by
    have h := Complex.norm_le_abs_re_add_abs_im L
    rw [abs_of_pos lr] at h
    nlinarith only [h,dt,mul_le_mul_of_nonneg_right hd (abs_nonneg L.im)]
  obtain ⟨w,hw,hw0,hw1,hwedge⟩ := tilted_gaussian_sector_geometry c L hu0
    (show u<1/2 by linarith only [hu1]) cr cn hv hvs d0 (by norm_num : 0≤(11/20:ℝ))
    (by linarith only [hd1]) hev dt hang
  have h := approx_bounds lowerForm_nonneg upperForm_nonneg errorForm_nonneg
  exact endpoint_tilted_sector_ode approx slope 2 (fun z hz => (h z hz).1)
    (fun z hz => (h z hz).2.1) (fun z hz => (h z hz).2.2.1)
    (fun z hz => (h z hz).2.2.2) L c w lr.le lr dn (by linarith only [cr,hu1]) hw hw0 hw1 hwedge

/-- The actual mark and linear drift keep the normalized Gaussian in the certified
wedge even when the real quadratic coefficient is below 54 percent of its mass. -/
theorem EndpointViolation.moderate_sixteen_gaussian_sector {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 1/10≤a) (hA : a≤4/25) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hd : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)) :
    let q := reciprocalFamily a ζ
    let M := ∑j,q j
    let W := ∑j,‖q j‖^2
    let Q := ∑j,q j^2
    85/100≤(Real.sqrt W+‖M‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*M-((t^2/2:ℝ):ℂ)*Q)‖ := by
  let q := reciprocalFamily a ζ
  let M := ∑j,q j
  let W := ∑j,‖q j‖^2
  let J := ∑j,(q j).im^2
  let Q := ∑j,q j^2
  let μ := mean q
  have h0 : 0<m := by omega
  have hmR : 0<(m:ℝ) := by exact_mod_cast h0
  have hM : M=(m:ℂ)*μ := sum_eq_card_mul_mean h0 q
  have hMr : M.re=(m:ℝ)*μ.re := by rw [hM];simp
  have hMi : M.im=(m:ℝ)*μ.im := by rw [hM];simp
  have hW : W=(m:ℝ)*secondMoment q := sum_sq_eq_card_mul_secondMoment h0 q
  obtain ⟨_,_,hreal,hangle,hcurve,hn,_⟩ := v.gaussian_reciprocal_moments h0 ζ hζ
  change 0≤M.re at hreal
  change a*J≤2*(1+a)*M.re at hangle
  change Q.re=W-2*J at hcurve
  change ‖Q‖≤W at hn
  have ha0 := v.radius_pos
  have hf := (v.compact_inner_mass_floor hm ha (by linarith only [hA]) ζ hζ).1
  change 1-a^2≤secondMoment q at hf
  have hf' : 609/625*(m:ℝ)≤W := by
    have hs : 609/625≤secondMoment q := by linarith only [hf,pow_le_pow_left₀ ha0.le hA 2]
    nlinarith only [hW,mul_le_mul_of_nonneg_left hs hmR.le]
  have hW0 : 0<W := by linarith only [hf',hmR]
  by_cases hsmall : J≤23/100*W
  · exact wide_sector_rescale M Q hW0 hreal (by linarith only [hsmall,hcurve]) hn
      (fun L c _ _ => endpoint_wide_gaussian_sector L c)
  have hR : a*J≤58/25*M.re := by
    nlinarith only [hangle,mul_le_mul_of_nonneg_right hA hreal]
  have hR0 : 0<M.re := by
    have hJ : 0<J := by linarith only [hsmall,hW0]
    linarith only [hR,mul_pos ha0 hJ]
  have hbig : J≤29/75*W := by
    change 6*μ.re≤a*secondMoment q at hd
    have hc : 6*M.re≤a*W := by rw [hW,hMr];nlinarith only [mul_le_mul_of_nonneg_left hd hmR.le]
    apply (mul_le_mul_iff_right₀ ha0).mp
    linarith only [hR,hc]
  have him := v.moderate_sixteen_imaginary hm ha hA ζ hζ
  change |μ.im|/a≤J/(m:ℝ)+289/500-(4/5)/((m:ℝ)*a^2) at him
  have hi : |M.im|≤a*(J+289/500*(m:ℝ)) := by
    rw [hMi,abs_mul,abs_of_pos hmR]
    have hh := (div_le_iff₀ ha0).mp (show |μ.im|/a≤J/(m:ℝ)+289/500 by
      linarith only [him,show 0≤(4/5)/((m:ℝ)*a^2) by positivity])
    have hhh := mul_le_mul_of_nonneg_left hh hmR.le
    field_simp at hhh
    nlinarith only [hhh]
  have cell (l u d t : ℝ) (hL : l*W≤J) (hU : J≤u*W) (l0 : 0≤l) (u0 : 0≤u)
      (u1 : u≤2/5) (d0 : 1/9≤d) (d1 : 58/25*d≤1)
      (num : (58/25*d)*(289/500)≤(1-58/25*d)*(609/625*l))
      (t0 : 0≤t) (ts : u≤t^2*(1-u)) (te : (11/20)*t≤1)
      (hang : (1-11/20*d)*t≤11/20+d) :=
    positive_tilt_sector M Q hW0 hmR ha0 hR0 hn hcurve hf' hL hU l0 u0 u1 d0 d1 hR hi num t0 ts te hang
  by_cases hu0 : J≤(340150/1000000)*W
  · apply cell (230000/1000000) (340150/1000000) (120432/1000000) (717981/1000000) (by linarith only [hsmall]) hu0 <;> norm_num
  by_cases hu1 : J≤(374610/1000000)*W
  · apply cell (340150/1000000) (374610/1000000) (157088/1000000) (773953/1000000) (le_of_not_ge hu0) hu1 <;> norm_num
  by_cases hu2 : J≤(383830/1000000)*W
  · apply cell (374610/1000000) (383830/1000000) (166842/1000000) (789259/1000000) (le_of_not_ge hu1) hu2 <;> norm_num
  by_cases hu3 : J≤(386190/1000000)*W
  · apply cell (383830/1000000) (386190/1000000) (169336/1000000) (793202/1000000) (le_of_not_ge hu2) hu3 <;> norm_num
  apply cell (386190/1000000) (29/75) (169966/1000000) (794000/1000000) (le_of_not_ge hu3) hbig <;> norm_num

end Borcea
