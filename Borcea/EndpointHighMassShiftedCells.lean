import Borcea.EndpointShiftedGaussianWindow
namespace Borcea
open BorceaVariance Set MeasureTheory

private theorem static_shifted_price (A K k d : ℚ) (L : ℕ) (b G E T : ℚ)
    (test : b*(3*A^2+A*K*(1/(2*k^2)+(1/(1+G*(L:ℚ)/128)^128)/(2*d^2))+
      (1/(1+E*(L:ℚ)/128)^128)/T)<85/100) :
    (b:ℝ)*(3*(A:ℝ)^2+(A:ℝ)*(K:ℝ)*(1/(2*(k:ℝ)^2)+(1/(1+(G:ℝ)*(L:ℝ)/128)^128)/(2*(d:ℝ)^2))+
      (1/(1+(E:ℝ)*(L:ℝ)/128)^128)/(T:ℝ))<85/100 := by
  simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat,Rat.cast_natCast] using
    (Rat.cast_lt (K:=ℝ)).mpr test

theorem high_mass_window_price {a X b A K k d G E T L B : ℝ} (ha : 0≤a) (hA : a≤A)
    (hx : L≤X) (hL : 0≤L) (hb : b≤B) (hB : 0≤B) (hK : 0≤K)
    (hd : 0<d) (hk : 0<k) (hg : 0<G) (he : 0<E) (ht : 0<T)
    (test : B*(3*A^2+A*K*(1/(2*k^2)+(1/(1+G*L/128)^128)/(2*d^2))+
      (1/(1+E*L/128)^128)/T)<85/100) :
    b*(3*a^2+a*K*(1/(2*k^2)+Real.exp (-G*X)/(2*d^2))+Real.exp (-E*X)/T)<85/100 := by
  have g := ModerateSixteen.exp_neg_bound hg hL hx
  have e := ModerateSixteen.exp_neg_bound he hL hx
  have a0 := ha.trans hA
  have ep := div_le_div_of_nonneg_right g (show 0≤2*d^2 by positivity)
  apply lt_of_le_of_lt _ test
  apply mul_le_mul hb _ (by positivity) hB
  apply add_le_add _ (div_le_div_of_nonneg_right e ht.le)
  apply add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hA 2) (by norm_num))
  exact mul_le_mul (mul_le_mul_of_nonneg_right hA hK) (add_le_add_right ep _) (by positivity) (by positivity)


theorem shifted_inner_window_36 {m : ℕ} (q : Fin m→ℂ) (hq : ∀j, ‖q j‖≤1)
    {a W J : ℝ} (M Q : ℂ) (hM : M=∑j,q j) (hQ : Q=∑j,q j^2) (hW : W=∑j,‖q j‖^2)
    (hw : 0<W) (hp : 0<a) (ha : a≤(9/50)) (hX : 36≤a^2*W)
    (hr : 0≤M.re) (hc : Q.re=W-2*J) (hj0 : 0≤J) (hj : J≤(59/150)*W)
    (hang : a*J≤(59/25)*M.re) (hV : Real.sqrt W+‖M‖≤a*W*(37/25)) (hm : W≤(m:ℝ))
    (hprim : ((m:ℝ)+1)*‖∫u : ℝ in 0..a,∏j,(1-(u:ℂ)*q j)‖≤a*Real.exp (1-a)) :
    (Real.sqrt W+‖M‖)*‖∫u : ℝ in Ioi 0,Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)‖<85/100 := by
  have hden : (9/25)*a*W≤M.re+a*Q.re := by
    nlinarith only [hang,mul_le_mul_of_nonneg_left hj hp.le,
      congrArg (fun x:ℝ=>a*x) hc,mul_nonneg hp.le hw.le]
  have hsat : (13/50)*W*a^2≤M.re*a+Q.re*a^2/2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hang hp.le,
      mul_le_mul_of_nonneg_right hj (sq_nonneg a),congrArg (fun x:ℝ=>x*a^2) hc,mul_nonneg hw.le (sq_nonneg a)]
  have phase (u:ℝ) (u0 : 0≤u) (ua : u≤a) :
      (11/25)*W*u^2+(407/1000)*W*u^3≤M.re*u+Q.re*u^2/2 ∨
      (37/250)*W*u^2+(407/1000)*W*u^3+(103/2000)*(a^2*W)≤M.re*u+Q.re*u^2/2 := by
    have w := mul_nonneg hw.le (sq_nonneg u)
    have s := congrArg (fun x : ℝ=>x*u^2) hc
    by_cases uh : u≤(9/20)*a
    · left
      have hju : u*J≤(9/20)*(59/25)*M.re := by nlinarith only [mul_le_mul_of_nonneg_right uh hj0,hang]
      have umax : u≤(9/20)*(9/50) := by linarith only [uh,ha]
      nlinarith only [s,w,mul_le_mul_of_nonneg_right hju u0,mul_le_mul_of_nonneg_right hj (sq_nonneg u),
        mul_le_mul_of_nonneg_right umax w]
    · right
      have delta : 0≤u^2-a*u/(59/25) := by nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_ge uh) u0,mul_nonneg hp.le u0]
      have chord := mul_nonneg (sub_nonneg.mpr (le_of_not_ge uh)) (sub_nonneg.mpr ua)
      nlinarith only [s,w,mul_le_mul_of_nonneg_right hj delta,mul_le_mul_of_nonneg_right hang u0,
        mul_le_mul_of_nonneg_left chord hw.le,mul_le_mul_of_nonneg_right (ua.trans ha) w,mul_nonneg hw.le (sq_nonneg a)]
  have up := shifted_gaussian_product_window q hq M Q hM hQ hW hp (by linarith only [ha]) hw
    (by norm_num : 0<((407/1000):ℝ)) (by linarith only [ha]) (by norm_num : 0<((11/25):ℝ))
    (by norm_num : 0<((37/250):ℝ)) (by linarith only [hc,hj,hw]) hr (by norm_num) hden hsat phase
    (by norm_num) hV hm hprim
  apply up.trans_lt
  apply high_mass_window_price hp.le ha hX (by norm_num) (le_refl _) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Nat.cast_ofNat] using static_shifted_price (9/50) (407/1000) (11/25) (37/250) 36 (37/25) (103/2000) (13/50) (9/25) (by decide +kernel)

theorem shifted_inner_window_46 {m : ℕ} (q : Fin m→ℂ) (hq : ∀j, ‖q j‖≤1)
    {a W J : ℝ} (M Q : ℂ) (hM : M=∑j,q j) (hQ : Q=∑j,q j^2) (hW : W=∑j,‖q j‖^2)
    (hw : 0<W) (hp : 0<a) (ha : a≤(1/5)) (hX : 46≤a^2*W)
    (hr : 0≤M.re) (hc : Q.re=W-2*J) (hj0 : 0≤J) (hj : J≤(2/5)*W)
    (hang : a*J≤(12/5)*M.re) (hV : Real.sqrt W+‖M‖≤a*W*(73/50)) (hm : W≤(m:ℝ))
    (hprim : ((m:ℝ)+1)*‖∫u : ℝ in 0..a,∏j,(1-(u:ℂ)*q j)‖≤a*Real.exp (1-a)) :
    (Real.sqrt W+‖M‖)*‖∫u : ℝ in Ioi 0,Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)‖<85/100 := by
  have hden : (9/25)*a*W≤M.re+a*Q.re := by
    nlinarith only [hang,mul_le_mul_of_nonneg_left hj hp.le,
      congrArg (fun x:ℝ=>a*x) hc,mul_nonneg hp.le hw.le]
  have hsat : (13/50)*W*a^2≤M.re*a+Q.re*a^2/2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hang hp.le,
      mul_le_mul_of_nonneg_right hj (sq_nonneg a),congrArg (fun x:ℝ=>x*a^2) hc,mul_nonneg hw.le (sq_nonneg a)]
  have phase (u:ℝ) (u0 : 0≤u) (ua : u≤a) :
      (54/125)*W*u^2+(5/12)*W*u^3≤M.re*u+Q.re*u^2/2 ∨
      (263/2000)*W*u^2+(5/12)*W*u^3+(103/2000)*(a^2*W)≤M.re*u+Q.re*u^2/2 := by
    have w := mul_nonneg hw.le (sq_nonneg u)
    have s := congrArg (fun x : ℝ=>x*u^2) hc
    by_cases uh : u≤(9/20)*a
    · left
      have hju : u*J≤(9/20)*(12/5)*M.re := by nlinarith only [mul_le_mul_of_nonneg_right uh hj0,hang]
      have umax : u≤(9/20)*(1/5) := by linarith only [uh,ha]
      nlinarith only [s,w,mul_le_mul_of_nonneg_right hju u0,mul_le_mul_of_nonneg_right hj (sq_nonneg u),
        mul_le_mul_of_nonneg_right umax w]
    · right
      have delta : 0≤u^2-a*u/(12/5) := by nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_ge uh) u0,mul_nonneg hp.le u0]
      have chord := mul_nonneg (sub_nonneg.mpr (le_of_not_ge uh)) (sub_nonneg.mpr ua)
      nlinarith only [s,w,mul_le_mul_of_nonneg_right hj delta,mul_le_mul_of_nonneg_right hang u0,
        mul_le_mul_of_nonneg_left chord hw.le,mul_le_mul_of_nonneg_right (ua.trans ha) w,mul_nonneg hw.le (sq_nonneg a)]
  have up := shifted_gaussian_product_window q hq M Q hM hQ hW hp (by linarith only [ha]) hw
    (by norm_num : 0<((5/12):ℝ)) (by linarith only [ha]) (by norm_num : 0<((54/125):ℝ))
    (by norm_num : 0<((263/2000):ℝ)) (by linarith only [hc,hj,hw]) hr (by norm_num) hden hsat phase
    (by norm_num) hV hm hprim
  apply up.trans_lt
  apply high_mass_window_price hp.le ha hX (by norm_num) (le_refl _) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Nat.cast_ofNat] using static_shifted_price (1/5) (5/12) (54/125) (263/2000) 46 (73/50) (103/2000) (13/50) (9/25) (by decide +kernel)

end Borcea
