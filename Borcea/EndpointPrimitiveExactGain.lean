import Borcea.EndpointModerateDeterminantGain

namespace Borcea
open BorceaVariance MeasureTheory

theorem EndpointViolation.scaled_primitive_eq_joint {m : ℕ}
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    let q := reciprocalFamily a ζ
    ((m:ℝ)+1)*‖∫u in (0:ℝ)..a,originProduct q 1 u‖=a*‖jointProduct (fun k=>z (i.succAbove k)) q‖ := by
  intro q
  let F (u : ℝ) := originProduct q 1 u
  have eint := intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=1) F a
  simp only [mul_one,mul_zero,Complex.real_smul] at eint
  have e := congrArg norm (physical_origin_identity z i v.mark_eq v.simple ζ hζ)
  rw [norm_mul,norm_mul,Complex.norm_natCast,norm_pow,norm_neg,norm_one,one_pow,one_mul,Nat.cast_add,Nat.cast_one] at e
  have id t : F (a*t)=originProduct q a t := by
    dsimp [F,originProduct,QuadraticTangZhang.originProduct];push_cast;ring_nf
  simp_rw [id] at eint
  have he := congrArg norm eint
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg v.radius_pos.le] at he
  change ((m:ℝ)+1)*‖∫u in (0:ℝ)..a,F u‖=_
  change ((m:ℝ)+1)*‖∫t in (0:ℝ)..1,originProduct q a t‖=_ at e
  change a*‖∫t in (0:ℝ)..1,originProduct q a t‖=‖∫u in (0:ℝ)..a,F u‖ at he
  nlinarith only [congrArg (fun r:ℝ=>((m:ℝ)+1)*r) he,congrArg (fun r:ℝ=>a*r) e]

end Borcea
