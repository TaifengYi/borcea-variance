import Borcea.EndpointQuarterGaussianSector
import Borcea.EndpointQuarterFockImaginary
import Borcea.EndpointBridgeRatioFloors
namespace Borcea
open BorceaVariance MeasureTheory Set

/-- Physical moment and drift inequalities shared by the quarter-disk Gaussian and finite product estimates. -/
theorem EndpointViolation.quarter_scaled_moments {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (hA : a≤1/4) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hd : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)) :
    let q := reciprocalFamily a ζ
    let M := ∑k,q k
    let W := ∑k,‖q k‖^2
    let J := ∑k,(q k).im^2
    let Q := ∑k,q k^2
    (243/250)*(m:ℝ)≤W ∧ (∀k,‖q k‖≤1) ∧ 6*M.re≤a*W ∧
    a*J≤M.re*(65/32+(1/2)*(1-(243/250)*(J/W))) ∧ J≤(393/1000)*W ∧
    |(mean q).im|≤81/100*a+(3/10)*a*|Q.im|/(m:ℝ)-(3/2)/((m:ℝ)*a) := by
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
  have hW : W=(m:ℝ)*secondMoment q := sum_sq_eq_card_mul_secondMoment hm0 q
  obtain ⟨hwm,_,hr,ang,curv,hn,_⟩ := v.gaussian_reciprocal_moments hm0 ζ hζ
  change W≤(m:ℝ) at hwm
  change 0≤M.re at hr
  change a*J≤2*(1+a)*M.re at ang
  change Q.re=W-2*J at curv
  change ‖Q‖≤W at hn
  have hrho : (mean q).re≤(1/6)*a*secondMoment q := by
    change 6*(mean q).re≤a*secondMoment q at hd; nlinarith only [hd]
  have hf := v.ratio_second_moment_floor hm0 ζ hζ (u:=1/6) (t:=1973/2000) hA
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hrho
  have hs : 243/250≤secondMoment q := by linarith only [hf]
  have floor : (243/250)*(m:ℝ)≤W := by linarith only [hW,mul_le_mul_of_nonneg_left hs hmR.le]
  have hw : 0<W := by linarith only [floor,hmR]
  have hscale : 6*M.re≤a*W := by
    change 6*(mean q).re≤a*secondMoment q at hd
    rw [hMr,hW]; nlinarith only [mul_le_mul_of_nonneg_left hd hmR.le]
  have s1 : secondMoment q≤1 := by
    apply (mul_le_mul_iff_right₀ hmR).mp; simpa only [mul_one,←hW] using hwm
  have hμ : (mean q).re≤a/6 := by
    change 6*(mean q).re≤a*secondMoment q at hd
    nlinarith only [hd,mul_le_mul_of_nonneg_left s1 hp.le]
  have hq (j : Fin m) : ‖q j‖≤1 := by
    have hh : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ]; simp
    have h := v.outside _ (Polynomial.isRoot_of_mem_roots hh)
    rw [v.mark_eq,dist_eq_norm] at h; exact (norm_inv _).trans_le (inv_le_one_of_one_le₀ h.le)
  have hJ0 : 0≤J := Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hJU : J≤W := by
    apply Finset.sum_le_sum
    intro i _
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm (q i)) 2
  let j := J/W
  have jp : 0≤j := div_nonneg hJ0 hw.le
  have ju : j≤1 := (div_le_one hw).mpr hJU
  have jv : J=j*W := by dsimp only [j]; field_simp
  have sch : a*J≤M.re*(65/32+(1/2)*(1-(243/250)*j)) := by
    by_cases hJ : J=0
    · have jz : j=0 := by simp [j,hJ]
      rw [hJ,jz]; nlinarith only [hr]
    have Jpos := lt_of_le_of_ne hJ0 (Ne.symm hJ)
    have hkm : ((243/250)*j)*(m:ℝ)≤J := by nlinarith only [jv,mul_le_mul_of_nonneg_right floor jp]
    have hnum : M.re=∑j,(q j).re := by dsimp only [M]; rw [Complex.re_sum]
    have hks : (243/250)*j≤1 := by linarith only [ju]
    have h := schur_angular_drift q hq hp Jpos (show 0≤(243/250)*j by positivity) hks hkm hr
      (v.segment_factor_budget hm0 ζ hζ hp.le le_rfl) rfl hnum.symm
    apply h.trans (mul_le_mul_of_nonneg_left _ hr)
    nlinarith only [pow_le_pow_left₀ hp.le hA 2,mul_le_mul_of_nonneg_right hA (sub_nonneg.mpr hks)]
  have j2 : J≤(393/1000)*W := by
    by_contra! bad
    have jb : 393/1000≤j := (le_div_iff₀ hw).mpr bad.le
    have cap : 65/32+(1/2)*(1-(243/250)*j)≤235/100 := by linarith only [jb]
    have hle := sch.trans (mul_le_mul_of_nonneg_left cap hr)
    nlinarith only [hle,hscale,mul_lt_mul_of_pos_left bad hp,mul_nonneg hp.le hw.le]
  have curve : (9/50)*(m:ℝ)≤Q.re := by linarith only [curv,j2,floor,hmR.le]
  have hib := v.quarter_fock_imaginary_rebate hm hA ζ hζ hμ curve
  change |(mean q).im|≤81/100*a+(3/10)*a*|Q.im|/(m:ℝ)-(3/2)/((m:ℝ)*a) at hib
  exact ⟨floor,hq,hscale,sch,j2,hib⟩

/-- All moderate drift on the quarter disk has normalized Gaussian mass at least 0.85 from degree 300. -/
theorem EndpointViolation.moderate_quarter_gaussian_sector {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 1/10≤a) (hA : a≤1/4) (ζ : Fin m→ℂ)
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
  have hMi : M.im=(m:ℝ)*(mean q).im := by dsimp only [M]; rw [hsum]; simp
  obtain ⟨hwm,_,hr,ang,curv,hn,_⟩ := v.gaussian_reciprocal_moments hm0 ζ hζ
  change W≤(m:ℝ) at hwm
  change 0≤M.re at hr
  change a*J≤2*(1+a)*M.re at ang
  change Q.re=W-2*J at curv
  change ‖Q‖≤W at hn
  obtain ⟨floor,hq,hscale,sch,j2,hib⟩ := v.quarter_scaled_moments hm hA ζ hζ hd
  change (243/250)*(m:ℝ)≤W at floor
  change |(mean q).im|≤81/100*a+(3/10)*a*|Q.im|/(m:ℝ)-(3/2)/((m:ℝ)*a) at hib
  change 6*M.re≤a*W at hscale
  change J≤(393/1000)*W at j2
  have hw : 0<W := by linarith only [floor,hmR]
  have hang : a*J≤(5/2)*M.re := by nlinarith only [ang,mul_le_mul_of_nonneg_right hA hr]
  have him : |M.im|≤a*W*(5/6+(3/10)*(|Q.im|/W)) := by
    rw [hMi,abs_mul,abs_of_pos hmR]
    have h := mul_le_mul_of_nonneg_left hib hmR.le
    have e : (m:ℝ)*((3/10)*a*|Q.im|/(m:ℝ))=(3/10)*a*|Q.im| := by field_simp
    have f : a*W*(5/6+(3/10)*(|Q.im|/W))=a*W*(5/6)+(3/10)*a*|Q.im| := by field_simp <;> ring
    rw [mul_sub,mul_add,e] at h
    rw [f]
    nlinarith only [h,mul_le_mul_of_nonneg_left floor hp.le,
      mul_nonneg hmR.le (show 0≤(3/2)/((m:ℝ)*a) by positivity)]
  have hNorm : ‖M‖≤(23/20)*a*W := by
    have qn := (Complex.abs_im_le_norm Q).trans hn
    have y1 : |Q.im|/W≤1 := (div_le_one hw).mpr qn
    have bi : |M.im|≤(17/15)*a*W := by
      nlinarith only [him,mul_le_mul_of_nonneg_left y1 (mul_nonneg hp.le hw.le)]
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : (2:ℕ)≠0)).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    have re := pow_le_pow_left₀ hr (show M.re≤a*W/6 by linarith only [hscale]) 2
    have im := pow_le_pow_left₀ (abs_nonneg _) bi 2
    rw [sq_abs] at im; nlinarith only [re,im,sq_nonneg (a*W)]
  apply quarter_gaussian_sector_mass M Q hw hp hr curv hn hscale hang him hNorm sch j2
  intro hj
  apply quarter_projected_drift q hq Q rfl rfl _ rfl hw hr hj hn hp hA floor
    (v.segment_factor_budget hm0 ζ hζ hp.le le_rfl)
  dsimp [M]; rw [Complex.re_sum]

end Borcea
