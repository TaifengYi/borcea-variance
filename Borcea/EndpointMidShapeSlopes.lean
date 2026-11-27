import Borcea.EndpointOuterPade

namespace Borcea.EndpointShape

/-- Bounds on the slope of the two-endpoint support line on the first quarter. -/
theorem mid_plane_slopes {a t : ℝ} (ha : 3/2≤a) (hA : a≤6)
    (ht : 0≤t) (hh : t≤1/4) :
    let P := 1-t
    let H := 1+a*t
    let w₀ := (a+1)/a
    let β := Real.log (H/P)/w₀
    0≤β ∧ t≤P*β ∧ 2*H^2*β≤t*a^2*(w₀+17/20) := by
  intro P H w₀ β
  have ap : 0<a := by linarith
  have p : 0<P := by dsimp [P];linarith
  have h : 0<H := by dsimp [H];positivity
  have w : 0<w₀ := by dsimp [w₀];positivity
  have hd : H-P=t*(a+1) := by dsimp only [H,P];ring
  have hp : P≤H := by nlinarith only [hd,mul_nonneg ht (by positivity : 0≤a+1)]
  let x := H/P
  let z := (H-P)/P
  have xp : 0<x := div_pos h p
  have zp : 0≤z := div_nonneg (sub_nonneg.mpr hp) p.le
  have ex : 1+z=x := by dsimp only [x,z];field_simp;ring
  have bw : β*w₀=Real.log x := div_mul_cancel₀ _ w.ne'
  have bpos : 0≤β := div_nonneg (Real.log_nonneg ((le_div_iff₀ p).mpr (by linarith))) w.le
  have den : 0<H+P := by positivity
  have low := Real.le_log_one_add_of_nonneg zp
  rw [ex,←bw] at low
  have zz : z*P=H-P := div_mul_cancel₀ _ p.ne'
  have ez : 2*z/(z+2)=2*(H-P)/(H+P) := by
    rw [div_eq_div_iff (by positivity) den.ne']
    nlinarith only [zz]
  rw [ez,div_le_iff₀ den] at low
  have cp : H+P≤2*a*P := by
    dsimp only [H,P]
    nlinarith only [ha,mul_le_mul_of_nonneg_left hh (show 0≤3*a-1 by linarith)]
  have lower : t≤P*β := by
    apply (mul_le_mul_iff_right₀ (show 0<2*(a+1) by positivity)).mp
    calc
      2*(a+1)*t = 2*(H-P) := by rw [hd];ring
      _ ≤ β*w₀*(H+P) := low
      _ ≤ β*w₀*(2*a*P) := mul_le_mul_of_nonneg_left cp (mul_nonneg bpos w.le)
      _ = _ := by dsimp only [w₀];field_simp <;> ring
  let X := (a+4)/3
  let Y := (a+4)/4
  have Xp : 0<X := by dsimp [X];positivity
  have Yp : 0<Y := by dsimp [Y];positivity
  have hY : H≤Y := by dsimp only [H,Y];nlinarith only [mul_le_mul_of_nonneg_left hh ap.le]
  have xX : x≤X := by
    apply (div_le_iff₀ p).mpr
    dsimp only [H,P,X]
    nlinarith only [mul_le_mul_of_nonneg_left hh (show 0≤4*a+4 by positivity)]
  have fmono : x*(5+x)/(1+2*x)≤X*(5+X)/(1+2*X) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr xX) (show 0≤5+x+X+2*x*X by positivity)]
  have poly : Y*(X*(5+X)/(1+2*X))≤1+37*a/20 := by
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    dsimp only [Y,X]
    have a2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3/2) ha 2
    nlinarith only [ha,a2,mul_le_mul_of_nonneg_right hA (sq_nonneg a)]
  have cost : H*(x*(5+x)/(1+2*x))≤1+37*a/20 :=
    (mul_le_mul hY fmono (by positivity) Yp.le).trans poly
  have up := exterior_log_pade zp
  rw [ex,←bw] at up
  have expUp : β*w₀≤z*(6+z)/(2*(3+2*z)) := by
    have eq : z-z^2/(2+4/3*z)=z*(6+z)/(2*(3+2*z)) := by
      field_simp;ring
    linarith only [up,eq]
  have ez' : z*(6+z)/(2*(3+2*z)) =
      (H-P)*(5+x)/(2*P*(1+2*x)) := by
    rw [←zz,←ex]
    field_simp <;> ring
  rw [ez',hd] at expUp
  refine ⟨bpos,lower,?_⟩
  apply (mul_le_mul_iff_right₀ w).mp
  calc
    w₀*(2*H^2*β) = 2*H^2*(β*w₀) := by ring
    _ ≤ 2*H^2*(t*(a+1)*(5+x)/(2*P*(1+2*x))) :=
      mul_le_mul_of_nonneg_left expUp (by positivity)
    _ = (t*(a+1))*(H*(x*(5+x)/(1+2*x))) := by
      have xP : x*P=H := div_mul_cancel₀ _ p.ne'
      rw [←xP]
      field_simp <;> ring
    _ ≤ (t*(a+1))*(1+37*a/20) := mul_le_mul_of_nonneg_left cost (by positivity)
    _ = w₀*(t*a^2*(w₀+17/20)) := by dsimp only [w₀];field_simp <;> ring

end Borcea.EndpointShape
