import Borcea.EndpointAdjointLinearWeight
import Borcea.EndpointInterior300Prices

namespace Borcea.ScaledDrift.Interior300
open BorceaVariance

theorem gaussian_normalized_weights (M Q : ℂ) {W X g c x t h : ℝ} (wp : 0<W)
    (xp : 0<X) (xx : X^2=W) (gp : 0<g) (cp : 0<c) (gl : g*X≤M.re)
    (ql : c*W≤Q.re) (qn : ‖Q‖≤W) (xn : 0≤x) (xt : x≤t*X) (th : t*X≤h) :
    let d := 1/(g+c*x)
    let V := X+‖M‖
    V*‖markedGaussianAdjoint M Q t‖ ≤ min (1+1/c+min d (9/10+(11/25)/c)) (1+d+d^2+h*d) := by
  intro d V
  let K := ‖markedGaussianAdjoint M Q t‖
  let z := x/X
  let D := M.re+z*Q.re
  have rp := (mul_pos gp xp).trans_le gl
  have qp := (mul_pos cp wp).trans_le ql
  have zn : 0≤z := div_nonneg xn xp.le
  have zt : z≤t := (div_le_iff₀ xp).mpr xt
  have tn := zn.trans zt
  have dn : 0<d := by dsimp [d];positivity
  have Dp : 0<D := by dsimp [D];positivity
  have mx : x*W/X=x*X := by rw [←xx,pow_two];field_simp
  have zx : z*W=x*X := by dsimp only [z];rw [div_mul_eq_mul_div,mx]
  have slope : X*(g+c*x)≤D := by
    dsimp only [D]
    nlinarith only [gl,mul_le_mul_of_nonneg_left ql zn,congrArg (fun s:ℝ=>c*s) zx]
  have inv : X/D≤d := by
    dsimp only [d]
    rw [div_le_div_iff₀ Dp (by positivity)]
    linarith only [slope]
  have ek := markedGaussianAdjoint_reciprocal M Q rp.le qp zn zt Dp
  change K≤1/D at ek
  have K0 : 0≤K := norm_nonneg _
  have kn : X*K≤d := by
    apply (mul_le_mul_of_nonneg_left ek xp.le).trans
    simpa only [mul_one_div] using inv
  have mg := markedGaussianAdjoint_drift M Q rp.le qp tn
  change ‖M‖*K≤_ at mg
  have cq : ‖Q‖/Q.re≤1/c := by
    rw [div_le_div_iff₀ qp cp]
    nlinarith only [ql,mul_le_mul_of_nonneg_right qn cp.le]
  have km := markedGaussianAdjoint_mass M Q rp.le qp tn
  change K≤_ at km
  have kM : X*K≤9/10+(11/25)/c := by
    apply (mul_le_mul_of_nonneg_left km xp.le).trans
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,div_pow,xx,Real.sq_sqrt (by positivity)]
    calc
      _ = W*Real.pi/(2*Q.re) := by field_simp
      _ ≤ Real.pi/(2*c) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [mul_le_mul_of_nonneg_right ql Real.pi_pos.le]
      _ ≤ (9/10+(11/25)/c)^2 := by
        rw [show (9/10:ℝ)+(11/25)/c=((9/10)*c+11/25)/c by field_simp,div_pow,
          div_le_div_iff₀ (by positivity) (sq_pos_of_pos cp)]
        nlinarith only [mul_nonneg cp.le (sq_nonneg ((9/10)*c-11/25)),
          mul_le_mul_of_nonneg_right Real.pi_lt_d2.le (sq_nonneg c)]
  apply le_min
  · dsimp only [V]; change (X+‖M‖)*K≤_
    linarith only [mg,cq,le_min kn kM]
  · have lin := markedGaussianAdjoint_linear_drift M Q rp qp zn zt
    change ‖M‖*K≤1+‖Q‖*(t/D+1/D^2) at lin
    have e1 : W*(t/D)≤h*d := by
      have H := mul_le_mul th inv (div_nonneg xp.le Dp.le) ((mul_nonneg tn xp.le).trans th)
      calc
        _ = (t*X)*(X/D) := by rw [←xx];ring
        _ ≤ _ := H
    have e2 : W*(1/D^2)≤d^2 := by
      have H := pow_le_pow_left₀ (div_nonneg xp.le Dp.le) inv 2
      simpa only [div_pow,xx,mul_one_div] using H
    have bd := mul_le_mul_of_nonneg_right qn (show 0≤t/D+1/D^2 by positivity)
    dsimp only [V]; change (X+‖M‖)*K≤_
    nlinarith only [lin,bd,e1,e2,kn]

theorem end_weight_sound (M Q : ℂ) (b : Box) (j₀ A : ℚ) {W X a : ℝ}
    (wp : 0<W) (xp : 0<X) (xx : X^2=W) (gp : 0<(b.lo:ℝ)) (cp : 0<1-2*(b.imag:ℝ))
    (gl : (b.lo:ℝ)*X≤M.re) (ql : (1-2*(b.imag:ℝ))*W≤Q.re) (qn : ‖Q‖≤W)
    (hp : 0≤a) (hA : a≤A) (angular : (j₀:ℝ)*a*W≤2*(1+a)*M.re) :
    (X+‖M‖)*‖markedGaussianAdjoint M Q a‖≤(endWeight b j₀ A:ℝ) := by
  let c := 1-2*(b.imag:ℝ)
  let g := M.re/X
  have rp := (mul_pos gp xp).trans_le gl
  have gx : g*X=M.re := div_mul_cancel₀ _ xp.ne'
  have bg : (b.lo:ℝ)≤g := (le_div_iff₀ xp).mpr gl
  have gpos := gp.trans_le bg
  have t0 : 0≤a*X := mul_nonneg hp xp.le
  have all := gaussian_normalized_weights M Q wp xp xx gp cp gl ql qn (x:=0) (by norm_num) t0 le_rfl
  simp only [mul_zero,add_zero] at all
  have first := all.trans (min_le_left _ _)
  unfold endWeight
  split_ifs with jp
  · rw [Rat.cast_min]
    apply le_min
    · simpa only [angularWeight,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,
        Rat.cast_one,Rat.cast_ofNat,Rat.cast_min] using first
    have data := gaussian_normalized_weights M Q wp xp xx gpos cp gx.le ql qn (x:=0) (by norm_num) t0 le_rfl
    simp only [mul_zero,add_zero] at data
    apply data.trans (le_trans (min_le_right _ _) _)
    have ju : 0<(j₀:ℝ) := by exact_mod_cast jp
    have t : (a*X)*(1/g)≤2*(1+(A:ℝ))/j₀ := by
      rw [mul_one_div,div_le_div_iff₀ gpos ju]
      apply (mul_le_mul_iff_left₀ xp).mp
      nlinarith only [angular,mul_le_mul_of_nonneg_right hA rp.le,
        congrArg (fun y:ℝ=>y*(2*(1+(A:ℝ)))) gx,congrArg (fun y:ℝ=>a*(j₀:ℝ)*y) xx]
    have inv := one_div_le_one_div_of_le gp bg
    have sq := pow_le_pow_left₀ (one_div_nonneg.mpr gpos.le) inv 2
    push_cast
    simp only [div_pow,one_pow] at sq ⊢
    linarith only [inv,sq,t]
  · simpa only [angularWeight,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,
      Rat.cast_one,Rat.cast_ofNat,Rat.cast_min] using first

end Borcea.ScaledDrift.Interior300
