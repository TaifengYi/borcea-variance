import Borcea.EndpointTwentyEightAngleRows
import Borcea.EndpointTwentyEightAngularGeometry
namespace Borcea
open BorceaVariance Set MeasureTheory EndpointWideGaussian
theorem twenty_eight_gaussian_sector_mass (M Q : ℂ) {W J a : ℝ}
    (hw : 0<W) (ha : 0<a) (hr : 0≤M.re) (hc : Q.re=W-2*J) (hn : ‖Q‖≤W)
    (hD : 6*M.re≤a*W) (hAng : a*J≤64/25*M.re)
    (hI : |M.im|≤a*W*(189/250+(37/100)*(|Q.im|/W))) (hNorm : ‖M‖≤(29/25)*a*W)
    (sch : a*J≤M.re*(2549/1250+(14/25)*(1-(241/250)*(J/W)))) (hju : J≤(2/5)*W)
    (hproj : (23/100)*W≤J → a*J^2≤M.re*((2549/1250)*J+
      (14/25)*((92/125)*W+(243/1000)*J-(3/4)*|Q.im|))) :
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
  have jr : j≤r*(2549/1250+(14/25)*(1-(241/250)*j)) := by
    apply (mul_le_mul_iff_left₀ wp).mp
    change a*J≤M.re*(2549/1250+(14/25)*(1-(241/250)*j)) at sch
    nlinarith only [sch,congrArg (fun t:ℝ=>a*t) Jv,congrArg (fun t:ℝ=>t*(2549/1250+(14/25)*(1-(241/250)*j))) rv]
  have ju : j≤2/5 := (div_le_iff₀ hw).mpr hju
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
  have dr : j^2≤r*((2549/1250)*j+(14/25)*(92/125+(243/1000)*j-(3/4)*y)) := by
    apply (mul_le_mul_iff_left₀ (mul_pos ha (sq_pos_of_pos hw))).mp; nlinarith only [proj]
  obtain ⟨d,v,d0,d1,v0,v1,dR,ang,tilt⟩ := twenty_eight_drift_angles jp ju yp yu yn rp ru jr dr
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
    change |M.im|≤a*W*(189/250+(37/100)*y) at hI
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
