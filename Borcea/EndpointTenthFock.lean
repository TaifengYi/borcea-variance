import Borcea.EndpointUnmarkedProbe

namespace Borcea
open BorceaVariance Polynomial Metric
open scoped ComplexConjugate

/-- The Gaussian disk with the marked occurrence omitted, applied to a signed
linear combination of the value and derivative at its center. -/
theorem EndpointViolation.unmarked_gaussian_derivative {m : ℕ} (hm : 148≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a≤1) (w A B : ℂ) {r : ℝ} (hr : 0<r) (hwr : ‖w‖+r≤6/25) :
    let Q := unmarkedPolynomial z i
    ‖A*Q.eval w+B*Q.derivative.eval w‖ ≤
      Real.exp (1-a+‖w‖+r+(m:ℝ)*(‖w‖^2+r^2)/2) *
        probePick ‖A+B*((m:ℂ)*conj w)‖ (‖B‖/r) := by
  apply tilted_polynomial_probe (unmarkedPolynomial z i) w ((m:ℂ)*conj w) A B (Real.exp_pos _) hr
  intro t ht
  have ht' : ‖t‖<r := by simpa using (mem_ball.mp ht)
  have hwt : ‖w+t‖≤‖w‖+r := (norm_add_le _ _).trans (by linarith)
  have h := v.unmarked_gaussian hm ha (w+t) (hwt.trans hwr)
  rw [norm_mul,Complex.norm_exp]
  apply (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans
  rw [←Real.exp_add,Real.exp_le_exp]
  have hid : ‖w+t‖^2 = ‖w‖^2+‖t‖^2+2*(conj w*t).re := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.conj_re,Complex.conj_im]; ring
  rw [hid,mul_assoc,Complex.neg_re,Complex.mul_re (m:ℂ),Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
  nlinarith only [hwt,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht'.le 2)
    (Nat.cast_nonneg (α:=ℝ) m)]

/-- The signed Fock endpoint for the ordinary-root polynomial. -/
theorem EndpointViolation.fock_signed_endpoint {m : ℕ} (hm : 148≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a≤1) {x r : ℝ} (hx : 0≤x) (hxa : x≤a) (hr : 0<r) (hxr : x+r≤6/25)
    (v₀ : ℂ) :
    let P := rootPoly z
    ‖P.derivative.eval (x:ℂ)-v₀*P.eval (x:ℂ)‖ ≤
      Real.exp (1-a+x+r+(m:ℝ)*(x^2+r^2)/2) *
        probePick ‖1+((x-a:ℝ):ℂ)*((m:ℂ)*(x:ℂ)-v₀)‖ ((a-x)/r) := by
  let Q := unmarkedPolynomial z i
  have hpoly : rootPoly z = (X-C (a:ℂ))*Q := by
    rw [rootPoly,←Finset.mul_prod_erase Finset.univ (fun j=>X-C (z j)) (Finset.mem_univ i),v.mark_eq]
    rfl
  have hEq : (rootPoly z).derivative.eval (x:ℂ)-v₀*(rootPoly z).eval (x:ℂ)=
      (1-((x-a:ℝ):ℂ)*v₀)*Q.eval (x:ℂ)+((x-a:ℝ):ℂ)*Q.derivative.eval (x:ℂ) := by
    rw [hpoly]
    simp only [derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,eval_add,
      eval_mul,eval_one,eval_sub,eval_X,eval_C,Complex.ofReal_sub]
    ring
  have h := v.unmarked_gaussian_derivative hm ha (x:ℂ) (1-((x-a:ℝ):ℂ)*v₀) ((x-a:ℝ):ℂ)
    hr (by simpa [Real.norm_of_nonneg hx] using hxr)
  simp only [Complex.norm_real,Real.norm_of_nonneg hx,Real.norm_of_nonpos (sub_nonpos.mpr hxa),
    neg_sub,Complex.conj_ofReal] at h
  dsimp only
  rw [hEq]
  apply h.trans_eq
  congr 3
  ring

end Borcea




