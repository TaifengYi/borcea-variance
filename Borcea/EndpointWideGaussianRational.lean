import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

namespace Borcea.EndpointWideGaussian

def numerator (z : ℂ) : ℂ :=
  (4781310611724853515625 + z * (13396915147399902343750 + z * (17917176386871337890625 + z * (15198423283966064453125 + z * (9155151283020019531250 + z * (4151898277915039062500 + z * (1465964630573730468750 + z * (411058357628662109375 + z * (92549860201396484375 + z * (16807879218056640625 + z * (2459663711388671875 + z * (288146740215546875 + z * (26671680465750000 + z * (1908553216431250 + z * (101901656036875 + z * (3823670894000 + z * (89988468000 + z * 1000000000)))))))))))))))))

def remainder (z : ℂ) : ℂ :=
  (-5528945922851562500 + z * (-3098648834228515625 + z * (-1712794799804687500 + z * (1545334777832031250 + z * (2178991394042968750 + z * (1761292750244140625 + z * (941465023193359375 + z * (388855856884765625 + z * (126887831542968750 + z * (33520221279296875 + z * (7285979066015625 + z * (1294621436171875 + z * (190963807125000 + z * (22707296128125 + z * (2222144996250 + z * (166568142375 + z * (10012557125 + z * (386766000 + z * 11532000))))))))))))))))))

noncomputable def approx (z : ℂ) := numerator z / (1000000000*(z+5)^18)

noncomputable def slope (z : ℂ) :=
  z * approx z - 1 + remainder z / (1000000000*(z+5)^19)

theorem hasDerivAt_approx {z : ℂ} (hz : z+5 ≠ 0) : HasDerivAt approx (slope z) z := by
  let p' : ℂ := (13396915147399902343750 + z * (35834352773742675781250 + z * (45595269851898193359375 + z * (36620605132080078125000 + z * (20759491389575195312500 + z * (8795787783442382812500 + z * (2877408503400634765625 + z * (740398881611171875000 + z * (151270912962509765625 + z * (24596637113886718750 + z * (3169614142371015625 + z * (320060165589000000 + z * (24811191813606250 + z * (1426623184516250 + z * (57355063410000 + z * (1439815488000 + z * 17000000000))))))))))))))))
  let f : Polynomial ℂ := (Polynomial.C 4781310611724853515625 + Polynomial.X * (Polynomial.C 13396915147399902343750 + Polynomial.X * (Polynomial.C 17917176386871337890625 + Polynomial.X * (Polynomial.C 15198423283966064453125 + Polynomial.X * (Polynomial.C 9155151283020019531250 + Polynomial.X * (Polynomial.C 4151898277915039062500 + Polynomial.X * (Polynomial.C 1465964630573730468750 + Polynomial.X * (Polynomial.C 411058357628662109375 + Polynomial.X * (Polynomial.C 92549860201396484375 + Polynomial.X * (Polynomial.C 16807879218056640625 + Polynomial.X * (Polynomial.C 2459663711388671875 + Polynomial.X * (Polynomial.C 288146740215546875 + Polynomial.X * (Polynomial.C 26671680465750000 + Polynomial.X * (Polynomial.C 1908553216431250 + Polynomial.X * (Polynomial.C 101901656036875 + Polynomial.X * (Polynomial.C 3823670894000 + Polynomial.X * (Polynomial.C 89988468000 + Polynomial.X * Polynomial.C 1000000000)))))))))))))))))
  have hf (u : ℂ) : f.eval u = numerator u := by
    simp only [f,numerator,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  have hdval : f.derivative.eval z = p' := by
    simp [f,p',Polynomial.derivative_mul]; ring
  have hp := f.hasDerivAt z
  simp_rw [hf,hdval] at hp
  have hlin : HasDerivAt (fun u : ℂ => u+5) 1 z := (hasDerivAt_id' z).add_const 5
  have hd := HasDerivAt.fun_pow hlin 18
  have hdn : 1000000000*(z+5)^18 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hz)
  change HasDerivAt (fun z => numerator z / (1000000000*(z+5)^18)) (slope z) z
  apply HasDerivAt.congr_deriv (hp.div (hd.const_mul 1000000000) hdn)
  dsimp [slope,approx,numerator,remainder,p']
  field_simp [hz]
  <;> ring

end Borcea.EndpointWideGaussian
