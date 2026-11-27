import Borcea.EndpointTwentyEightSignedDifference
import Borcea.EndpointModerateTwentyEightGaussian
import Borcea.EndpointTwentyEightPanelJoin
import Borcea.EndpointTwentyEightPanelWindow
import Borcea.EndpointModerateQuarterFrom300
import Borcea.EndpointMiddlePositive1500
import Borcea.EndpointInnerHundredthRadius
import Borcea.EndpointPrimitiveExactGain
namespace Borcea
open BorceaVariance Set MeasureTheory

/-- Moderate reciprocal drift cannot occur on the first seven-twenty-fifths disk from degree 300. -/
theorem EndpointViolation.moderate_twenty_eight_from300 {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 1/10≤a) (hA : a≤7/25) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hd : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)) : False := by
  by_cases inner : a≤1/4
  · exact v.moderate_quarter_from300 hm ha inner ζ hζ hd
  have aL := le_of_not_ge inner
  by_cases large : 1500≤m
  · by_cases hundredth : (mean (reciprocalFamily a ζ)).re≤1/100
    · have ht := (v.hundredth_inner_radius_from300 hm ζ hζ hundredth).2.2.2.1 (by omega)
      rcases ht with h | h <;> linarith only [aL,hA,h]
    · exact v.compact_moderate_hundredth_1500 large ζ hζ ha (by linarith only [hA]) (le_of_not_ge hundredth) hd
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
  obtain ⟨floor,hq,hscale,sch,j2,hib⟩ := v.twenty_eight_scaled_moments hm hA ζ hζ hd
  change (241/250)*(m:ℝ)≤W at floor
  change |(mean q).im|≤393/500*a+(37/100)*a*|Q.im|/(m:ℝ)-(5/2)/((m:ℝ)*a) at hib
  change 6*M.re≤a*W at hscale
  change J≤(2/5)*W at j2
  have hw : 0<W := by linarith only [floor,hmR]
  let j := J/W
  have jp : 0≤j := div_nonneg (Finset.sum_nonneg fun _ _=>sq_nonneg _) hw.le
  let X := a^2*W
  let c := 1/X
  have xp : 0<X := by dsimp only [X]; positivity
  have wmin : (241/250)*299≤W := by
    have H : (299:ℝ)≤m := by exact_mod_cast hm
    linarith only [floor,H]
  have wmax : W≤1500 := hwm.trans (by exact_mod_cast (show m≤1500 by omega))
  have bound := TwentyEightPanels.bounded_mass_cover aL hA wmin wmax (show X=a^2*W from rfl)
  obtain ⟨b,hu,hAu,hx,xl,xu,rd0,rd1,pr,lo,hi⟩ := bound
  have c0 : 0≤c := by dsimp only [c]; positivity
  have xlo : 10≤X := by
    dsimp only [X]
    nlinarith only [mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/4) aL 2) wmin (by norm_num) (sq_nonneg a)]
  have c1 : c≤1/10 := by dsimp only [c]; exact one_div_le_one_div_of_le (by norm_num) xlo
  have y1 := (Complex.abs_im_le_norm Q).trans hn
  have him : |M.im|≤a*W*(593/500-(5/2)*c) := by
    rw [hMi,abs_mul,abs_of_pos hmR]
    have h := mul_le_mul_of_nonneg_left hib hmR.le
    have e : (m:ℝ)*((37/100)*a*|Q.im|/(m:ℝ))=(37/100)*a*|Q.im| := by field_simp
    have f : (m:ℝ)*((5/2)/((m:ℝ)*a))=(5/2)*(a*W*c) := by dsimp only [c,X]; field_simp <;> ring
    rw [mul_sub,mul_add,e,f] at h
    nlinarith only [h,mul_le_mul_of_nonneg_left y1 hp.le,mul_le_mul_of_nonneg_left floor hp.le,
      mul_nonneg hp.le hw.le]
  have hNorm : ‖M‖≤a*W*(241/200-(9/4)*c) := by
    have pos : 0≤241/200-(9/4)*c := by linarith only [c1]
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : (2:ℕ)≠0)).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    have re := pow_le_pow_left₀ hr (show M.re≤a*W/6 by linarith only [hscale]) 2
    have im := pow_le_pow_left₀ (abs_nonneg _) him 2
    rw [sq_abs] at im
    nlinarith only [re,im,sq_nonneg (a*W),mul_nonneg (sq_nonneg (a*W)) c0,
      mul_nonneg (mul_nonneg (sq_nonneg (a*W)) c0) (sub_nonneg.mpr c1)]
  have root : Real.sqrt W≤(b.rootBound:ℝ)*a*W := by
    have ht := rd1.trans (mul_le_mul_of_nonneg_left xl (sq_nonneg _))
    apply (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) (by decide : (2:ℕ)≠0)).mp
    dsimp only [X] at ht
    nlinarith only [Real.sq_sqrt hw.le,mul_le_mul_of_nonneg_right ht hw.le]
  let H := 241/200+(b.rootBound:ℝ)-(9/4)/(b.xu:ℝ)
  have vr : Real.sqrt W+‖M‖≤a*W*H := by
    have hdv := one_div_le_one_div_of_le xp xu
    change 1/(b.xu:ℝ)≤c at hdv
    dsimp only [H]
    have h := mul_le_mul_of_nonneg_left hdv (mul_nonneg hp.le hw.le)
    simp only [div_eq_mul_inv] at h ⊢
    nlinarith only [root,hNorm,h]
  have hH : 0≤H := nonneg_of_mul_nonneg_right ((add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)).trans vr) (mul_pos hp hw)
  let B (u:ℝ) := ∏i,(1-(u:ℂ)*q i)
  have vh : Real.sqrt W+‖M‖≤((m:ℝ)+1)*(a*H) := by
    nlinarith only [vr,mul_le_mul_of_nonneg_right hwm (mul_nonneg hp.le hH),mul_nonneg hp.le hH]
  have prim : (Real.sqrt W+‖M‖)*‖∫u in (0:ℝ)..a,B u‖≤H*(b.prim:ℝ) := by
    have base := mul_le_mul_of_nonneg_right vh (norm_nonneg (∫u in (0:ℝ)..a,B u))
    have integ := v.scaled_primitive_eq_joint ζ hζ
    have gain := v.moderate_primitive_gain_six_twenty_fifths hm ζ hζ (by linarith only [aL]) hd
    have id : (fun u:ℝ => originProduct q 1 u)=B := by
      funext u; dsimp [originProduct,QuadraticTangZhang.originProduct,B]; simp
    change ((m:ℝ)+1)*‖∫u in (0:ℝ)..a,originProduct q 1 u‖=_ at integ
    rw [id] at integ
    have g : ((m:ℝ)+1)*‖∫u in (0:ℝ)..a,B u‖≤1/8 := integ.le.trans gain
    nlinarith only [base,mul_le_mul_of_nonneg_left g (mul_nonneg hp.le hH),
      mul_le_mul_of_nonneg_left pr hH]
  have sharp (hh : 3/10≤j) : j≤(1219/500)*(M.re/(a*W)) := by
    have K : 2549/1250+(14/25)*(1-(241/250)*j)≤1219/500 := by linarith only [hh]
    change a*J≤M.re*(2549/1250+(14/25)*(1-(241/250)*j)) at sch
    have h := sch.trans (mul_le_mul_of_nonneg_left K hr)
    have je : j*W=J := by dsimp only [j]; field_simp
    apply (mul_le_mul_iff_right₀ (mul_pos hp hw)).mp
    have e : a*W*((1219/500)*(M.re/(a*W)))=(1219/500)*M.re := by field_simp
    rw [e]; nlinarith only [h,congrArg (fun z:ℝ=>a*z) je]
  have g := v.moderate_twenty_eight_gaussian_sector hm aL hA ζ hζ hd
  have hnum : M.re=∑k,(q k).re := by dsimp only [M]; rw [Complex.re_sum]
  have kill (high : Bool) (jl : (TwentyEightPanels.lower high:ℝ)≤j) (ju : j≤(TwentyEightPanels.upper high:ℝ))
      (damp : high=true → ∀u, 0≤u → u≤a → ‖B u‖≤Real.exp ((-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q).re)) : False := by
    have w := TwentyEightPanels.row_window q hq b high M Q rfl rfl rfl hw hp aL hu hAu hx xl xu hr curv ang sharp vr jl ju damp prim
    have tr : TwentyEightPanels.cost b high<85/100 := by cases high <;> assumption
    exact (g.trans w).not_gt (by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_lt (K:=ℝ)).mpr tr)
  by_cases mm : j≤29/80
  · exact kill false (by simpa [TwentyEightPanels.lower] using jp) (by simpa [TwentyEightPanels.upper] using mm) (by intro h; contradiction)
  have ju' : j≤2/5 := (div_le_iff₀ hw).mpr j2
  apply kill true (by simpa [TwentyEightPanels.lower] using (le_of_not_ge mm)) (by simpa [TwentyEightPanels.upper] using ju')
  intro _ u u0 ua
  have jj : (29/80)*W≤J := (le_div_iff₀ hw).mp (le_of_not_ge mm)
  have ck := twenty_eight_high_angle_cubic q hq hp hA hw floor rfl rfl hnum.symm hr hscale
    (v.segment_factor_budget hm0 ζ hζ hp.le le_rfl) jj
  exact twenty_eight_cubic_damping q hq u0 (ua.trans hA) (W:=W) rfl ck

end Borcea

#print axioms Borcea.EndpointViolation.moderate_twenty_eight_from300
