import Borcea.EndpointAngularProjectionPhysical
import Borcea.EndpointSixthTiltedImaginary
import Borcea.EndpointBridgeMassFloor
namespace Borcea
open BorceaVariance MeasureTheory Set

/-- All moderate drift on the first fifth has normalized Gaussian mass at least 0.85 from degree 300. -/
theorem EndpointViolation.moderate_twenty_gaussian_sector {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 1/10≤a) (hA : a≤1/5) (ζ : Fin m→ℂ)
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
  have hp := v.radius_pos
  have hm0 : 0<m := by omega
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm0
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
  have hib := v.sixth_tilted_twenty_imaginary hm hA ζ hζ hμ curve
  change |(mean q).im|≤103/100*a at hib
  have him : |M.im|≤(103/96)*a*W := by
    rw [hMi,abs_mul,abs_of_pos hmR]
    nlinarith only [mul_le_mul_of_nonneg_left hib hmR.le,mul_le_mul_of_nonneg_left floor hp.le]
  have hNorm : ‖M‖≤(11/10)*a*W := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : (2:ℕ)≠0)).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    have re := pow_le_pow_left₀ hr (show M.re≤a*W/6 by linarith only [hscale]) 2
    have im := pow_le_pow_left₀ (abs_nonneg _) him 2
    rw [sq_abs] at im; nlinarith only [re,im,sq_nonneg (a*W)]
  have hq (j : Fin m) : ‖q j‖≤1 := by
    have hh : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ]; simp
    have h := v.outside _ (Polynomial.isRoot_of_mem_roots hh)
    rw [v.mark_eq,dist_eq_norm] at h; exact (norm_inv _).trans_le (inv_le_one_of_one_le₀ h.le)
  apply projected_gaussian_sector_mass M Q hw hp hr curv hn hscale hang him hNorm
  intro hj
  apply reciprocal_projected_drift q hq Q rfl rfl _ rfl hw hr hj hn hp hA floor
    (v.segment_factor_budget hm0 ζ hζ hp.le le_rfl)
  dsimp [M]; rw [Complex.re_sum]

end Borcea
