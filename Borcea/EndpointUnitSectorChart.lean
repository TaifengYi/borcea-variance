import Borcea.EndpointUnitSectorData
import Borcea.EndpointWideSectorBounds

namespace Borcea.EndpointWideGaussian
open EndpointSectorPolynomial
open scoped ComplexConjugate

theorem unit_approx_of_triangle (right : Bool) (p q r s g v : ℤ)
    (ok : ∀ t x y : ℝ,0≤t→0≤x→0≤y→0≤(unitTriangle right p q r s g v).eval t x y)
    (z : ℂ) (hz : z+5≠0) {t x y : ℝ} (ht : 0≤t) (hx : 0≤x) (hy : 0≤y)
    (sum : t+x+y=1) (re : 2*z.re=p*t+r*x+g*y) (im : 2*z.im=q*t+s*x+v*y) :
    1035/1000≤(1+‖z‖)*‖approx z‖ := by
  let A := (linear 40 40 40).eval (t/800) (x/800) (y/800)
  let B := (linear (20*p+11*q) (20*r+11*s) (20*g+11*v)).eval (t/800) (x/800) (y/800)
  let C := (linear (20*q) (20*s) (20*v)).eval (t/800) (x/800) (y/800)
  have hh : h.eval A B C=1 := by dsimp [h,A,linear,Expr.eval];push_cast;linarith only [sum]
  have hv : den zvar A B C=z := by
    apply Complex.ext <;> dsimp [den,zvar,A,B,C,linear,Expr.eval] <;> push_cast <;> linarith only [re,im]
  have hb : den base A B C=z+5 := by rw [base,den_add,den_real,hv];simp [Expr.eval,hh]
  let E := den (unitWeight right) A B C
  have he : ‖E‖≤1+‖z‖ := by
    cases right
    · change ‖den weight A B C‖≤_
      rw [weight,den_add,den_real,den_mul,hv,hh]
      have id : den (.C 0,.C (-1)) A B C= -Complex.I := by apply Complex.ext <;> norm_num [den,Expr.eval]
      rw [id]; simpa only [Complex.ofReal_one,norm_one,norm_mul,norm_neg,Complex.norm_I,one_mul] using
        norm_add_le (1:ℂ) (-Complex.I*z)
    · change ‖den (add (realE h) zvar) A B C‖≤_
      rw [den_add,den_real,hh,hv];simpa using norm_add_le (1:ℂ) z
  have pt := ok (t/800) (x/800) (y/800) (by positivity) (by positivity) (by positivity)
  simp only [unitTriangle,Expr.eval_subst] at pt
  change 0≤(unitForm right).eval A B C at pt
  simp only [unitForm,Expr.eval,den_sqnorm,den_mul,den_P hh,hv,hb,sub_nonneg] at pt
  have hN : 1035000000*‖z+5‖^18 ≤ ‖E*numerator z‖ := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (norm_nonneg _)
    calc
      _ = 1035000000^2*(‖z+5‖^2)^18 := by ring
      _ ≤ _ := by exact_mod_cast pt
  rw [norm_mul] at hN
  have ww := hN.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  rw [approx,norm_div,norm_mul,Complex.norm_ofNat,norm_pow,←mul_div_assoc,
    le_div_iff₀ (by positivity [norm_pos_iff.mpr hz])]
  linarith only [ww]

end Borcea.EndpointWideGaussian
