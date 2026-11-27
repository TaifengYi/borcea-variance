import Borcea.EndpointSectorFormData
import Borcea.EndpointGaussianRational

namespace Borcea.EndpointGaussian
open EndpointSectorPolynomial

def den (v : Pair) (t x y : ℝ) : ℂ := ⟨v.1.eval t x y, v.2.eval t x y⟩

theorem den_add (v w : Pair) (t x y : ℝ) :
    den (add v w) t x y = den v t x y + den w t x y := rfl
theorem den_mul (v w : Pair) (t x y : ℝ) :
    den (mul v w) t x y = den v t x y * den w t x y := by
  apply Complex.ext <;> simp [den,mul,Expr.eval,Complex.mul_re,Complex.mul_im]
theorem den_real (e : Expr) (t x y : ℝ) :
    den (realE e) t x y = (e.eval t x y:ℂ) := by apply Complex.ext <;> simp [den,realE,Expr.eval]
theorem den_sqnorm (v : Pair) (t x y : ℝ) :
    (sqnorm v).eval t x y = ‖den v t x y‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]; simp [Expr.eval,sqnorm,den,pow_two]

set_option maxHeartbeats 3000000 in
private theorem den_P {t x y : ℝ} (hh : h.eval t x y = 1) :
    den P t x y = numerator (den zvar t x y) := by
  apply Complex.ext <;>
    simp only [den,P,terms,List.foldr_cons,List.foldr_nil,monomial,Expr.eval,hh,one_pow,
      one_mul,numerator,Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im,
      Complex.re_ofNat,Complex.im_ofNat,Complex.zero_re,Complex.zero_im,
      zero_mul,mul_zero,add_zero,sub_zero,zero_add] <;> push_cast <;> ring
set_option maxHeartbeats 3000000 in
private theorem den_E {t x y : ℝ} (hh : h.eval t x y = 1) :
    den E t x y = remainder (den zvar t x y) := by
  apply Complex.ext <;>
    simp only [den,E,terms,List.foldr_cons,List.foldr_nil,monomial,Expr.eval,hh,one_pow,
      one_mul,remainder,Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im,
      Complex.neg_re,Complex.neg_im,Complex.re_ofNat,Complex.im_ofNat,Complex.one_re,Complex.one_im,
      Complex.zero_re,Complex.zero_im,zero_mul,mul_zero,add_zero,sub_zero,zero_add] <;> push_cast <;> ring

/-- Exact integer inequalities for the numerator, denominator and differential residual
of the rational approximation, evaluated on the upper half of the sector. -/
theorem upper_wedge_polynomials
    (hl : ∀ t x y : ℝ, 0 ≤ t → 0 ≤ x → 0 ≤ y → 0 ≤ lowerForm.eval t x y)
    (hu : ∀ t x y : ℝ, 0 ≤ t → 0 ≤ x → 0 ≤ y → 0 ≤ upperForm.eval t x y)
    (he : ∀ t x y : ℝ, 0 ≤ t → 0 ≤ x → 0 ≤ y → 0 ≤ errorForm.eval t x y)
    {z : ℂ} (hi : 0 ≤ z.im) (hz : -z.im/3 ≤ z.re) :
    4950^2 * (‖z+4‖^2)^12 ≤ ‖(5+(3-4*Complex.I)*z)*numerator z‖^2 ∧
    ‖numerator z‖^2 ≤ 2000^2 * (‖z+4‖^2)^12 ∧
    ‖remainder z‖^2 ≤ 81*(‖z+4‖^2)^13 := by
  let t : ℝ := 1/3
  let y : ℝ := z.im/3
  let x : ℝ := (z.re+y)/3
  have ht : 0 ≤ t := by norm_num [t]
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hx : 0 ≤ x := by dsimp [x,y]; linarith
  have hh : h.eval t x y = 1 := by norm_num [h,t,Expr.eval]
  have hvar : den zvar t x y = z := by apply Complex.ext <;> dsimp [den,zvar,Expr.eval,x,y] <;> ring
  have hb : den base t x y = z+4 := by rw [base,den_add,den_real,hvar]; simp [Expr.eval,hh]
  have hw : den weight t x y = 5+(3-4*Complex.I)*z := by
    rw [weight,den_add,den_real,den_mul,hvar]
    have k : den (.C 3,.C (-4)) t x y = 3-4*Complex.I := by apply Complex.ext <;> norm_num [den,Expr.eval]
    rw [k]; simp [Expr.eval,hh]
  have hlo := hl t x y ht hx hy
  have hup := hu t x y ht hx hy
  have her := he t x y ht hx hy
  simp only [lowerForm,upperForm,errorForm,Expr.eval,den_sqnorm,den_mul,hw,hb,den_P hh,den_E hh,
    hvar,hh,one_pow,one_mul,sub_nonneg] at hlo hup her
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hup, by exact_mod_cast her⟩

end Borcea.EndpointGaussian
