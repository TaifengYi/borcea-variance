import Borcea.EndpointShiftedPrimitive

namespace Borcea
open BorceaVariance Polynomial

theorem EndpointViolation.derivative_product_at_shift {m : ℕ}
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (h t : ℝ) :
    (rootPoly z).derivative.eval ((a-h*t:ℝ):ℂ) =
      (rootPoly z).derivative.eval (z i)*originProduct (reciprocalFamily a ζ) h t := by
  have hh := congrArg (eval (-((h:ℂ)*(t:ℂ))))
    (shifted_poly_eq_reciprocal_product (rootPoly z).derivative (z i) v.simple)
  simp only [eval_comp,eval_add,eval_X,eval_C,eval_mul,eval_multiset_prod,Multiset.map_map,
    Function.comp_def,eval_one] at hh
  rw [←hζ] at hh
  simp only [Multiset.map_coe,List.map_ofFn,Multiset.prod_coe,List.prod_ofFn,Function.comp_def] at hh
  rw [show ((a-h*t:ℝ):ℂ)= -((h:ℂ)*(t:ℂ))+z i by rw [v.mark_eq]; push_cast; ring,hh]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  simp only [v.mark_eq,reciprocalFamily]
  ring

/-- The exact signed boundary term of the direct primitive test at a real
displacement. This retains the cancellation between the endpoint derivative
and the primitive before the norm is taken. -/
theorem EndpointViolation.shifted_primitive_signed_exact {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (h : ℝ) :
    let P := rootPoly z
    let q := reciprocalFamily a ζ
    1≤‖P.derivative.eval ((a-h:ℝ):ℂ)-(m:ℂ)*mean q*P.eval ((a-h:ℝ):ℂ)‖/‖P.derivative.eval (z i)‖+
      h^2*(∫ t in (0:ℝ)..1, t*directMajorant q h t) := by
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
  exact htri.trans (add_le_add le_rfl (originRemainder_norm_le_direct_integral q h))

theorem EndpointViolation.shifted_primitive_signed {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (h : ℝ) :
    let P := rootPoly z
    let q := reciprocalFamily a ζ
    1≤‖P.derivative.eval ((a-h:ℝ):ℂ)-(m:ℂ)*mean q*P.eval ((a-h:ℝ):ℂ)‖/((m:ℝ)+1)+
      h^2*(∫ t in (0:ℝ)..1, t*directMajorant q h t) := by
  let D := (rootPoly z).derivative.eval (z i)
  have hd : (m:ℝ)+1≤‖D‖ := by
    dsimp only [D]
    rw [norm_derivative_eq_critical_product]
    have hp : 1≤((rootPoly z).derivative.roots.map (dist (z i))).prod := by
      apply Multiset.one_le_prod
      intro x hx
      obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hx
      exact (v.outside _ (Polynomial.isRoot_of_mem_roots hw)).le
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hp (show 0≤(m:ℝ)+1 by positivity)]
  have hh := v.shifted_primitive_signed_exact hm ζ hζ h
  dsimp only at hh ⊢
  exact hh.trans (add_le_add (div_le_div_of_nonneg_left (norm_nonneg _)
    (by positivity : 0<(m:ℝ)+1) hd) le_rfl)

end Borcea
