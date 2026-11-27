import Borcea.EndpointAngularProjection
import Borcea.EndpointInnerTwentyAngleRows
import Borcea.EndpointSharpTiltGeometry
import Borcea.EndpointSharpTiltODE
import Borcea.EndpointModerateSixteenSector
namespace Borcea
open BorceaVariance Set MeasureTheory EndpointWideGaussian
theorem angular_gaussian_rescale (M Q : ℂ) {W : ℝ} (hW : 0<W)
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



/-- The signed angular projection sharpens the drift constraint precisely on
the boxes where quadratic rotation is substantial. -/
theorem reciprocal_projected_drift {m : ℕ} (q : Fin m→ℂ) (hq : ∀j, ‖q j‖≤1)
    {a W J R : ℝ} (Q : ℂ) (hW : W=∑j,‖q j‖^2) (hJ : J=∑j,(q j).im^2)
    (hR : R=∑j,(q j).re) (hQ : Q=∑j,(q j)^2) (hw : 0<W) (hr : 0≤R)
    (hj : 23/100*W≤J) (hN : ‖Q‖≤W) (ha : 0<a) (hA : a≤1/5)
    (hf : (24/25)*(m:ℝ)≤W) (hEnd : ∑j,‖1-(a:ℂ)*q j‖≤m) :
    a*J^2≤R*((101/50)*J+(2/5)*((59/80)*W+(111/400)*J-(3/4)*|Q.im|)) := by
  let Z := (59/80)*W+(111/400)*J-(3/4)*|Q.im|
  let T := Z/J
  have jp : 0<J := by linarith only [hj,hw]
  have zp : 0≤Z := by dsimp only [Z]; linarith only [hw,hj,(Complex.abs_im_le_norm Q).trans hN]
  have tp : 0≤T := div_nonneg zp jp.le
  have eq : J*T=Z := by dsimp only [T]; field_simp
  have p := projected_angular_third_bound q hq
  change -(∑j,(q j).re*(q j).im^2)≤(9/25)*((m:ℝ)-_ -_)+(4/25+9/16)*(_-_)+_-(3/4)*|_| at p
  rw [←hW,←hJ,←hR,←hQ] at p
  have t3 : -(∑j,(q j).re*(q j).im^2)≤J*T := by rw [eq]; dsimp only [Z]; linarith only [p,hf,hr]
  have denom := endpoint_signed_angular_denominator q hq ha jp hEnd hJ.symm hR.symm t3
  have sq : Real.sqrt (1+2*a*T+a^2)≤1+a*T+a^2/2 := (Real.sqrt_le_left (by positivity)).mpr (by
    nlinarith only [sq_nonneg (a*T+a^2/2)])
  have cap : 1+a*T+Real.sqrt (1+2*a*T+a^2)≤101/50+(2/5)*T := by
    nlinarith only [sq,mul_le_mul_of_nonneg_right hA tp,pow_le_pow_left₀ ha.le hA 2]
  have h := mul_le_mul_of_nonneg_right (denom.trans (mul_le_mul_of_nonneg_left cap hr)) jp.le
  change a*J^2≤R*((101/50)*J+(2/5)*Z)
  nlinarith only [h,congrArg (fun x:ℝ=>R*x) eq]



theorem projected_gaussian_sector_mass (M Q : ℂ) {W J a : ℝ}
    (hw : 0<W) (ha : 0<a) (hr : 0≤M.re) (hc : Q.re=W-2*J) (hn : ‖Q‖≤W)
    (hD : 6*M.re≤a*W) (hAng : a*J≤12/5*M.re)
    (hI : |M.im|≤(103/96)*a*W) (hNorm : ‖M‖≤(11/10)*a*W)
    (hproj : (23/100)*W≤J → a*J^2≤M.re*((101/50)*J+
      (2/5)*((59/80)*W+(111/400)*J-(3/4)*|Q.im|))) :
    85/100≤(Real.sqrt W+‖M‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*M-((t^2/2:ℝ):ℂ)*Q)‖ := by
  by_cases small : J≤23/100*W
  · exact wide_sector_rescale M Q hw hr (by linarith only [hc,small]) hn (fun L c _ _ => endpoint_wide_gaussian_sector L c)
  let j := J/W
  let y := |Q.im|/W
  let r := M.re/(a*W)
  have wp := mul_pos ha hw
  have Jv : J=j*W := by dsimp only [j]; field_simp
  have yv : |Q.im|=y*W := by dsimp only [y]; field_simp
  have rv : M.re=r*(a*W) := by dsimp only [r]; field_simp
  have jp : 23/100≤j := (le_div_iff₀ hw).mpr (le_of_not_ge small)
  have rp : 0≤r := div_nonneg hr wp.le
  have ru : r≤1/6 := (div_le_iff₀ wp).mpr (by linarith only [hD])
  have jr : j≤12/5*r := by
    apply (mul_le_mul_iff_left₀ wp).mp; nlinarith only [hAng,congrArg (fun t:ℝ=>a*t) Jv,rv]
  have ju : j≤2/5 := by linarith only [jr,ru]
  have yp : 0≤y := div_nonneg (abs_nonneg _) hw.le
  have yu : y≤1 := (div_le_one hw).mpr ((Complex.abs_im_le_norm _).trans hn)
  have qrv : Q.re=(1-2*j)*W := by nlinarith only [hc,Jv]
  have yn : (1-2*j)^2+y^2≤1 := by
    have z := pow_le_pow_left₀ (norm_nonneg Q) hn 2
    rw [Complex.sq_norm,Complex.normSq_apply,qrv,←sq Q.im,←sq_abs Q.im,yv] at z
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hw)).mp
    nlinarith only [z]
  have proj := hproj (le_of_not_ge small)
  rw [Jv,yv,rv] at proj
  have dr : j^2≤r*((101/50)*j+(2/5)*(59/80+(111/400)*j-(3/4)*y)) := by
    apply (mul_le_mul_iff_left₀ (mul_pos ha (sq_pos_of_pos hw))).mp; nlinarith only [proj]
  obtain ⟨d,v,d0,d1,v0,v1,dR,ang,tilt⟩ := inner_twenty_drift_angles jp ju yp yu yn rp ru jr dr
  have aRp : 0<M.re := by
    have jpos : 0<J := by linarith only [small,hw]
    linarith only [mul_pos ha jpos,hAng]
  let L := M/(Real.sqrt W:ℂ)
  let c := Q/(W:ℂ)
  have sw := Real.sqrt_pos.mpr hw
  have lr : 0<L.re := by dsimp [L]; rw [Complex.div_ofReal_re]; positivity
  have cn : ‖c‖≤1 := by dsimp [c]; rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hw.le,div_le_one hw]; exact hn
  have cr : c.re=1-2*j := by dsimp only [c]; rw [Complex.div_ofReal_re,qrv,mul_div_cancel_right₀ _ hw.ne']
  have ci : |c.im|=y := by dsimp only [c,y]; rw [Complex.div_ofReal_im,abs_div,abs_of_pos hw]
  have im : d*|M.im|≤M.re := by
    nlinarith only [mul_le_mul_of_nonneg_left hI d0,mul_le_mul_of_nonneg_right dR wp.le,rv]
  have h13 : ‖M‖≤13*M.re := by
    nlinarith only [hNorm,hAng,mul_le_mul_of_nonneg_left (le_of_not_ge small) ha.le,mul_nonneg ha.le hw.le]
  have l13 : ‖L‖≤13*L.re := by
    dsimp only [L]; rw [norm_div,Complex.norm_real,Real.norm_of_nonneg sw.le,Complex.div_ofReal_re,←mul_div_assoc]
    exact div_le_div_of_nonneg_right h13 sw.le
  have lim : d*|L.im|≤L.re := by
    dsimp only [L]; rw [Complex.div_ofReal_re,Complex.div_ofReal_im,abs_div,abs_of_pos sw,←mul_div_assoc]
    exact div_le_div_of_nonneg_right im sw.le
  obtain ⟨w,he,ne,norm,wedge⟩ := tilted_gaussian_sector_of_imaginary c L (by linarith only [cr,ju]) cn v0
    (by simpa only [ci,cr] using ang) d0 (by norm_num : (0:ℝ)≤11/20) (by linarith only [d1])
    (by linarith only [v1]) lim tilt
  have cert := approx_bounds lowerForm_nonneg upperForm_nonneg errorForm_nonneg
  exact angular_gaussian_rescale M Q hw (endpoint_tilted_sector_thirteen approx slope 2
    (fun z hz => (cert z hz).1) (fun z hz => (cert z hz).2.1)
    (fun z hz => (cert z hz).2.2.1) (fun z hz => (cert z hz).2.2.2)
    L c w lr.le lr l13 (by linarith only [cr,ju]) he ne norm wedge)

end Borcea
