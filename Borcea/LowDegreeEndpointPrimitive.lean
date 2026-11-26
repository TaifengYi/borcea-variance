import Borcea.LowDegreeQuadrature

namespace Borcea.LowDegreeCover.EndpointTerms
open BorceaVariance Polynomial FiniteExclusions FiniteCells MeasureTheory

noncomputable def rootMass {m : ℕ} (w : Configuration m) : ℝ := ∏ j, ‖w.z j‖
noncomputable def derivativeAtZero {m : ℕ} (w : Configuration m) : ℝ :=
  ‖(rootPoly w.z).derivative.eval 0‖

/-- The two endpoint terms in the direct integral identity retain their
ordinary derivative and ordinary product before any scalar comparison. -/
theorem endpoint_primitive {m : ℕ} (hm : 0<m) (w : Configuration m) (c : Cell) (hw : w.inCell c)
    {I : ℚ} (hI : (∫t in (0:ℝ)..1,t*directMajorant w.q w.a t)≤(I:ℝ)) :
    1≤(upperRoot c.box.sh:ℝ)^m/((m:ℝ)+1)*
      (derivativeAtZero w+(m:ℝ)*(c.box.rh:ℝ)*rootMass w)+(c.box.ah:ℝ)^2*(I:ℝ) := by
  let z := fun k => w.z (w.mark.succAbove k)
  let J := jointProduct z w.q
  let s := secondMoment w.q
  have h0 : 0<((m:ℝ)+1) := by positivity
  have C := physical_joint_product_bound hm w.z w.mark w.atMark w.q (le_refl (rootMass w))
  have S := physical_origin_identity w.z w.mark w.atMark w.simple w.critical w.enumeration
  have core := origin_core_integral_bound w.q w.a J S C
  have D := norm_derivative_eq_critical_product w.z 0
  have Dval : derivativeAtZero w = ((m:ℝ)+1)*(∏j,‖w.critical j‖) := by
    simpa [derivativeAtZero,← w.enumeration,dist_eq_norm,List.map_ofFn,List.prod_ofFn,Function.comp_def] using D
  have fac (j : Fin m) : (1:ℂ)-(w.a:ℂ)*1*w.q j = (-w.critical j)*w.q j := by
    have hne := norm_pos_iff.mp (zero_lt_one.trans (w.far j))
    change 1-(w.a:ℂ)*1*((w.a:ℂ)-w.critical j)⁻¹ = -w.critical j*((w.a:ℂ)-w.critical j)⁻¹
    field_simp [hne] <;> ring
  have origin : ‖originProduct w.q w.a 1‖ = (∏j,‖w.critical j‖)*(∏j,‖w.q j‖) := by
    simp only [originProduct,QuadraticTangZhang.originProduct,Complex.ofReal_one,fac,Finset.prod_mul_distrib,norm_mul,norm_prod,norm_neg]
  have p := QuadraticTangZhang.prod_norm_sq_le_mean Finset.univ w.q
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  simp only [Finset.card_univ,Fintype.card_fin,sum_sq_eq_card_mul_secondMoment hm w.q,
    mul_div_cancel_left₀ _ hm'.ne',norm_prod] at p
  have s0 := QuadraticTangZhang.secondMoment_nonneg w.q
  have R0 : 0≤(upperRoot c.box.sh:ℝ) := by exact_mod_cast (upperRoot_spec c.box.sh).1
  obtain ⟨_,ua,_,ur,_,us⟩ := Cell.box_contains hw
  have su : Real.sqrt (secondMoment w.q)≤(upperRoot c.box.sh:ℝ) :=
    (Real.sqrt_le_left R0).mpr (us.trans (by exact_mod_cast (upperRoot_spec c.box.sh).2))
  have eqsq : ((Real.sqrt (secondMoment w.q))^m)^2=(secondMoment w.q)^m := by
    rw [←pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt s0]
  have pq : (∏j,‖w.q j‖)≤(Real.sqrt (secondMoment w.q))^m :=
    le_of_pow_le_pow_left₀ (by decide : 2≠0) (pow_nonneg (Real.sqrt_nonneg _) _) (p.trans_eq eqsq.symm)
  have up := pow_le_pow_left₀ (Real.sqrt_nonneg _) su m
  have EO := calc
    ‖originProduct w.q w.a 1‖ = (∏j,‖w.critical j‖)*(∏j,‖w.q j‖) := origin
    _ ≤ (∏j,‖w.critical j‖)*(upperRoot c.box.sh:ℝ)^m :=
      mul_le_mul_of_nonneg_left (pq.trans up) (Finset.prod_nonneg (fun j _=>norm_nonneg _))
    _ = (upperRoot c.box.sh:ℝ)^m/((m:ℝ)+1)*derivativeAtZero w := by rw [Dval]; field_simp <;> ring
  have mass0 : 0≤rootMass w := Finset.prod_nonneg (fun j _=>norm_nonneg _)
  have upC := mul_le_mul (mul_le_mul_of_nonneg_left ur mass0) up (pow_nonneg (Real.sqrt_nonneg _) m)
    (mul_nonneg mass0 ((norm_nonneg _).trans ur))
  have EC := core.trans (mul_le_mul_of_nonneg_left upC (by positivity))
  have rem := originRemainder_norm_le_direct_integral w.q w.a
  have int0 : 0≤∫ t in (0:ℝ)..1, t*directMajorant w.q w.a t := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro t ht
    dsimp [directMajorant]
    positivity [ht.1]
  have ER := rem.trans (mul_le_mul (pow_le_pow_left₀ w.nonneg ua 2) hI int0 (sq_nonneg _))
  have tri := norm_add_le (originProduct w.q w.a 1+(m:ℂ)*(w.a:ℂ)*mean w.q*
    (∫t in (0:ℝ)..1,originProduct w.q w.a t)) (originRemainder w.q w.a)
  rw [differential_identity hm,norm_one] at tri
  have both := norm_add_le (originProduct w.q w.a 1) ((m:ℂ)*(w.a:ℂ)*mean w.q*
    (∫t in (0:ℝ)..1,originProduct w.q w.a t))
  push_cast only [Nat.cast_add,Nat.cast_one] at EC
  calc
    1 ≤ _ := tri
    _ ≤ _ := add_le_add (both.trans (add_le_add EO EC)) ER
    _ = _ := by ring

end Borcea.LowDegreeCover.EndpointTerms