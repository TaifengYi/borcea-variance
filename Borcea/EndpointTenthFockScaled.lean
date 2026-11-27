import Borcea.EndpointTenthFock
import Borcea.EndpointTenthRadialFock
import Borcea.EndpointTenthPickBounds
import Borcea.EndpointTenthReciprocalDefect

namespace Borcea
open BorceaVariance Polynomial

private theorem pick_nonnegative {L W : ℝ} (hL : 0≤L) (hW : 0≤W) : 0≤probePick L W := by
  have hh := probePick_majorizes hL hW (by norm_num : (0:ℝ)≤1)
  simp only [mul_zero,zero_pow (by decide : (2:ℕ)≠0),sub_zero,mul_one,zero_add] at hh
  exact hW.trans hh

/-- Dimensionless ordinary signed derivative on the real path, with a
circle of radius a*k. The constants apply to every mark in the tenth disk. -/
theorem EndpointViolation.tenth_fock_scaled {m : ℕ} (hm : 148≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a≤1/10) {t k : ℝ} (ht : 0≤t) (ht1 : t≤1) (hk : 0<k) (hk1 : k≤7/5)
    (γ : ℂ) :
    let mass := (m:ℝ)*a^2
    let x := a*(1-t)
    let P := rootPoly z
    ‖P.derivative.eval (x:ℂ)-(m:ℂ)*(a:ℂ)*γ*P.eval (x:ℂ)‖/((m:ℝ)+1) ≤
      Real.exp (1+k/10+mass*((1-t)^2+k^2)/2) *
        probePick ‖1+(mass:ℂ)*(t:ℂ)*(γ-((1-t:ℝ):ℂ))‖ (t/k)/(100*mass) := by
  let mass := (m:ℝ)*a^2
  let x := a*(1-t)
  have ha0 := v.radius_pos
  have hmR : 0<(m:ℝ) := by exact_mod_cast (by omega : 0<m)
  have hx : 0≤x := mul_nonneg ha0.le (sub_nonneg.mpr ht1)
  have hxa : x≤a := by dsimp only [x]; nlinarith only [mul_nonneg ha0.le ht]
  have hr : 0<a*k := mul_pos ha0 hk
  have hkx : x+a*k≤6/25 := by
    nlinarith only [hxa,ha,mul_le_mul ha hk1 hk.le (by norm_num)]
  have hw := v.fock_signed_endpoint hm (by linarith) hx hxa hr hkx ((m:ℂ)*(a:ℂ)*γ)
  have hLin : (1:ℂ)+((x-a:ℝ):ℂ)*((m:ℂ)*(x:ℂ)-(m:ℂ)*(a:ℂ)*γ) =
      1+(mass:ℂ)*(t:ℂ)*(γ-((1-t:ℝ):ℂ)) := by dsimp only [x,mass]; push_cast; ring
  have hW : (a-x)/(a*k)=t/k := by dsimp only [x]; field_simp; ring
  rw [hLin,hW] at hw
  have hE : 1-a+x+a*k+(m:ℝ)*(x^2+(a*k)^2)/2 ≤ 1+k/10+mass*((1-t)^2+k^2)/2 := by
    dsimp only [x,mass] at *
    nlinarith only [mul_nonneg ha0.le ht,mul_le_mul_of_nonneg_right ha hk.le]
  have hP := pick_nonnegative (norm_nonneg (1+(mass:ℂ)*(t:ℂ)*(γ-((1-t:ℝ):ℂ))))
    (div_nonneg ht hk.le)
  have hv := hw.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hE) hP)
  have hX : 0<mass := mul_pos hmR (sq_pos_of_pos ha0)
  have hden : 100*mass≤(m:ℝ)+1 := by
    dsimp only [mass]
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0.le ha 2) hmR.le]
  exact (div_le_div_of_nonneg_right hv (by positivity : 0≤(m:ℝ)+1)).trans
    (div_le_div_of_nonneg_left (mul_nonneg (Real.exp_pos _).le hP) (by positivity) hden)

end Borcea


