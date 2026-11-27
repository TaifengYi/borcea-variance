import Borcea.EndpointAngularProjectionPhysical
import Borcea.EndpointAngularSchur
namespace Borcea
theorem twenty_eight_projected_drift {m : ℕ} (q : Fin m→ℂ) (hq : ∀j, ‖q j‖≤1)
    {a W J R : ℝ} (Q : ℂ) (hW : W=∑j,‖q j‖^2) (hJ : J=∑j,(q j).im^2)
    (hR : R=∑j,(q j).re) (hQ : Q=∑j,(q j)^2) (hw : 0<W) (hr : 0≤R)
    (hj : 23/100*W≤J) (hN : ‖Q‖≤W) (ha : 0<a) (hA : a≤7/25)
    (hf : (241/250)*(m:ℝ)≤W) (hRj : (25/256)*J≤R) (hEnd : ∑j,‖1-(a:ℂ)*q j‖≤m) :
    a*J^2≤R*((2549/1250)*J+(14/25)*((92/125)*W+(243/1000)*J-(3/4)*|Q.im|)) := by
  let Z := (92/125)*W+(243/1000)*J-(3/4)*|Q.im|
  let T := Z/J
  have jp : 0<J := by linarith only [hj,hw]
  have zp : 0≤Z := by dsimp only [Z]; linarith only [hw,hj,(Complex.abs_im_le_norm Q).trans hN]
  have tp : 0≤T := div_nonneg zp jp.le
  have eq : J*T=Z := by dsimp only [T]; field_simp
  have p := projected_angular_third_bound q hq
  change -(∑j,(q j).re*(q j).im^2)≤(9/25)*((m:ℝ)-_ -_)+(4/25+9/16)*(_-_)+_-(3/4)*|_| at p
  rw [←hW,←hJ,←hR,←hQ] at p
  have t3 : -(∑j,(q j).re*(q j).im^2)≤J*T := by rw [eq]; dsimp only [Z]; linarith only [p,hf,hr,hRj,hw,hj]
  have denom := endpoint_signed_angular_denominator q hq ha jp hEnd hJ.symm hR.symm t3
  have sq : Real.sqrt (1+2*a*T+a^2)≤1+a*T+a^2/2 := (Real.sqrt_le_left (by positivity)).mpr (by
    nlinarith only [sq_nonneg (a*T+a^2/2)])
  have cap : 1+a*T+Real.sqrt (1+2*a*T+a^2)≤2549/1250+(14/25)*T := by
    nlinarith only [sq,mul_le_mul_of_nonneg_right hA tp,pow_le_pow_left₀ ha.le hA 2]
  have h := mul_le_mul_of_nonneg_right (denom.trans (mul_le_mul_of_nonneg_left cap hr)) jp.le
  change a*J^2≤R*((2549/1250)*J+(14/25)*Z)
  nlinarith only [h,congrArg (fun x:ℝ=>R*x) eq]




end Borcea
