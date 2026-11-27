import Borcea.EndpointTenthSignedPrimitive
import Borcea.EndpointSignedRemainder
import Borcea.EndpointBridgeFockDeterminant

namespace Borcea
open BorceaVariance Polynomial MeasureTheory

theorem EndpointViolation.shifted_primitive_signed_remainder {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (h : ℝ) :
    let P := rootPoly z
    let q := reciprocalFamily a ζ
    1≤‖P.derivative.eval ((a-h:ℝ):ℂ)-(m:ℂ)*mean q*P.eval ((a-h:ℝ):ℂ)‖/‖P.derivative.eval (z i)‖+
      ‖originRemainder q h‖ := by
  let q := reciprocalFamily a ζ
  let I := ∫ t in (0:ℝ)..1, originProduct q h t
  let D := (rootPoly z).derivative.eval (z i)
  have hid := marked_integral_identity z i ((a-h:ℝ):ℂ) v.simple
  have hs : ((a-h:ℝ):ℂ)-z i= -(h:ℂ) := by rw [v.mark_eq]; push_cast; ring
  rw [hs,←hζ] at hid
  have hprod (t : ℝ) : (((List.ofFn ζ : List ℂ):Multiset ℂ).map
      (fun w=>1+(z i-w)⁻¹*(-(h:ℂ)*(t:ℂ)))).prod=originProduct q h t := by
    simp only [Multiset.map_coe,List.map_ofFn,Multiset.prod_coe,List.prod_ofFn,
      Function.comp_def,originProduct,QuadraticTangZhang.originProduct,q,reciprocalFamily,v.mark_eq]
    apply Finset.prod_congr rfl
    intro j _
    ring
  simp_rw [hprod] at hid
  change (-(h:ℂ)*D)*I=_ at hid
  have hv := v.derivative_product_at_shift ζ hζ h 1
  rw [mul_one] at hv
  let E := originProduct q h 1+(m:ℂ)*(h:ℂ)*mean q*I
  have hsigned : (rootPoly z).derivative.eval ((a-h:ℝ):ℂ)-
      (m:ℂ)*mean q*(rootPoly z).eval ((a-h:ℝ):ℂ) = D*E := by
    rw [hv,←hid]; dsimp only [E,q,D]; ring
  have hrem := differential_identity hm q h
  change E+originRemainder q h=1 at hrem
  have htri := norm_add_le E (originRemainder q h)
  rw [hrem,norm_one] at htri
  dsimp only
  rw [hsigned,norm_mul]
  change 1≤‖D‖*‖E‖/‖D‖+_
  rw [mul_div_cancel_left₀ _ (norm_pos_iff.mpr v.simple).ne']
  exact htri

/-- The signed omitted-factor sum is retained before taking its norm
throughout a truncated physical-radius primitive. -/
theorem EndpointViolation.retained_signed_prefix {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {H : ℝ} (hH : 0≤H) :
    let μ := mean (reciprocalFamily a ζ)
    let x := a*(1-H)
    let P := rootPoly z
    1≤‖P.derivative.eval (x:ℂ)-(m:ℂ)*μ*P.eval (x:ℂ)‖/‖P.derivative.eval (z i)‖+
      ∫t in (0:ℝ)..H,t*(a^2*‖QuadraticTangZhang.originErrorSum (reciprocalFamily a ζ) a t‖) := by
  let q := reciprocalFamily a ζ
  let E (b t : ℝ) := QuadraticTangZhang.originErrorSum q b t
  have eq (t : ℝ) : E (a*H) t=E a (H*t) := by
    simp only [E,QuadraticTangZhang.originErrorSum,Complex.ofReal_mul,mul_assoc]
  have hf : Continuous (fun t : ℝ=>t*‖E (a*H) t‖) := by
    dsimp only [E,QuadraticTangZhang.originErrorSum];fun_prop
  have he : ‖originRemainder q (a*H)‖≤(a*H)^2*(∫t in (0:ℝ)..1,t*‖E (a*H) t‖) := by
    unfold originRemainder QuadraticTangZhang.originRemainder
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg v.radius_pos.le hH)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply intervalIntegral.norm_integral_le_of_norm_le (by norm_num) _ (hf.intervalIntegrable _ _)
    apply Filter.Eventually.of_forall
    intro t ht
    simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1.le,E,le_refl]
  have hs := intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=1)
    (fun t:ℝ=>t*‖E a t‖) H
  simp only [smul_eq_mul,mul_one,mul_zero,mul_assoc,intervalIntegral.integral_const_mul] at hs
  have hp := v.shifted_primitive_signed_remainder hm ζ hζ (a*H)
  dsimp only at hp ⊢
  rw [show a-a*H=a*(1-H) by ring] at hp
  apply hp.trans (add_le_add le_rfl (he.trans_eq _))
  change _=∫t in (0:ℝ)..H,t*(a^2*‖E a t‖)
  simp_rw [show ∀t:ℝ,t*(a^2*‖E a t‖)=a^2*(t*‖E a t‖) by intro t;ring]
  rw [intervalIntegral.integral_const_mul,←hs]
  simp only [eq]
  ring

end Borcea
