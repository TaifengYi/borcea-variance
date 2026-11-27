import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

namespace Borcea.EndpointGaussian

def numerator (z : ℂ) : ℂ :=
  (21027121998 + z * (46304149993 + z * (46918791239 + z * (29022993530 + z * (12205845045 + z * (3661228286 + z * (797072000 + z * (125667000 + z * (14032000 + z * (1055000 + z * (48000 + z * 1000)))))))))))

def remainder (z : ℂ) : ℂ :=
  (-4 + z * (-3 + z * (0 + z * (1 + z * (1 + z * (-411712 + z * (429811 + z * -91286)))))))

noncomputable def approx (z : ℂ) := numerator z / (1000*(z+4)^12)

noncomputable def slope (z : ℂ) :=
  z * approx z - 1 + remainder z / (1000*(z+4)^13)

theorem hasDerivAt_approx {z : ℂ} (hz : z+4 ≠ 0) : HasDerivAt approx (slope z) z := by
  let p' : ℂ := (46304149993 + z * (93837582478 + z * (87068980590 + z * (48823380180 + z * (18306141430 + z * (4782432000 + z * (879669000 + z * (112256000 + z * (9495000 + z * (480000 + z * 11000))))))))))
  let f : Polynomial ℂ := (Polynomial.C 21027121998 + Polynomial.X * (Polynomial.C 46304149993 + Polynomial.X * (Polynomial.C 46918791239 + Polynomial.X * (Polynomial.C 29022993530 + Polynomial.X * (Polynomial.C 12205845045 + Polynomial.X * (Polynomial.C 3661228286 + Polynomial.X * (Polynomial.C 797072000 + Polynomial.X * (Polynomial.C 125667000 + Polynomial.X * (Polynomial.C 14032000 + Polynomial.X * (Polynomial.C 1055000 + Polynomial.X * (Polynomial.C 48000 + Polynomial.X * Polynomial.C 1000)))))))))))
  have hf (u : ℂ) : f.eval u = numerator u := by
    simp only [f,numerator,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  have hdval : f.derivative.eval z = p' := by
    simp [f,p',Polynomial.derivative_mul]; ring
  have hp := f.hasDerivAt z
  simp_rw [hf,hdval] at hp
  have hlin : HasDerivAt (fun u : ℂ => u+4) 1 z := (hasDerivAt_id' z).add_const 4
  have hd := HasDerivAt.fun_pow hlin 12
  have hdn : 1000*(z+4)^12 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hz)
  change HasDerivAt (fun z => numerator z / (1000*(z+4)^12)) (slope z) z
  apply HasDerivAt.congr_deriv (hp.div (hd.const_mul 1000) hdn)
  dsimp [slope,approx,numerator,remainder,p']
  field_simp [hz]
  <;> ring

end Borcea.EndpointGaussian
