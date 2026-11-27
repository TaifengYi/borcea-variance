import Borcea.EndpointMiddleSignedIntegral

namespace Borcea
open BorceaVariance MeasureTheory

/-- The cubic term left after extracting the first two moments from
the logarithmic derivative, expressed without division at a zero. -/
noncomputable def adjointCubic {m : ℕ} (q : Fin m → ℂ) (u : ℝ) : ℂ :=
  ∑ j, q j^3 * ∏ k ∈ Finset.univ.erase j, (1-(u:ℂ)*q k)

/-- The exact second-order differential identity on the marked segment.
It holds at every real parameter, including zeros of the product. -/
theorem origin_hasDerivAt_adjoint {m : ℕ} (q : Fin m → ℂ) (u : ℝ) :
    HasDerivAt (fun t : ℝ => originProduct q 1 t)
      (-((∑ j,q j)+(u:ℂ)*∑ j,q j^2)*originProduct q 1 u-(u:ℂ)^2*adjointCubic q u) u := by
  let f (j : Fin m) (t : ℝ) := (1:ℂ)-(t:ℂ)*q j
  have hd (j : Fin m) : HasDerivAt (f j) (-q j) u := by
    simpa only [f,Pi.sub_def,Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul,zero_sub] using!
      ((hasDerivAt_const u (1:ℂ)).sub ((Complex.ofRealCLM.hasDerivAt (x:=u)).mul_const (q j)))
  have h := HasDerivAt.fun_finsetProd (u:=Finset.univ) (fun j _ => hd j)
  have hf (t : ℝ) : originProduct q 1 t=∏ j,f j t := by
    simp only [originProduct,QuadraticTangZhang.originProduct,Complex.ofReal_one,one_mul,f]
  simp only [hf]
  apply h.congr_deriv
  rw [show -((∑ j,q j)+(u:ℂ)*∑ j,q j^2)*(∏ j,f j u) =
      ∑ j, -(q j+(u:ℂ)*q j^2)*(∏ k,f k u) by
    rw [←Finset.sum_mul,Finset.sum_neg_distrib,Finset.sum_add_distrib,←Finset.mul_sum]]
  unfold adjointCubic
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [←Finset.prod_erase_mul Finset.univ (fun k => f k u) (Finset.mem_univ j)]
  change (∏ k ∈ Finset.univ.erase j,f k u)*(-q j) =
    -(q j+(u:ℂ)*q j^2)*((∏ k ∈ Finset.univ.erase j,f k u)*f j u) -
    (u:ℂ)^2*(q j^3*∏ k ∈ Finset.univ.erase j,f k u)
  dsimp only [f]; ring

/-- Integration against a test adjoint with residual `e` transfers the
physical primitive to a cubic deleted-product integral. -/
theorem marked_adjoint_identity {m : ℕ} (q : Fin m → ℂ) (a : ℝ)
    (K e : ℝ → ℂ) (he : Continuous e)
    (hK : ∀ t : ℝ, HasDerivAt K
      (((∑ j,q j)+(t:ℂ)*∑ j,q j^2)*K t-1+e t) t) :
    K 0 = originProduct q 1 a*K a + (∫ t in (0:ℝ)..a,originProduct q 1 t)
      - (∫ t in (0:ℝ)..a,originProduct q 1 t*e t)
      + (∫ t in (0:ℝ)..a,(t:ℂ)^2*adjointCubic q t*K t) := by
  let F := fun t : ℝ => originProduct q 1 t
  let G := fun t : ℝ => (t:ℂ)^2*adjointCubic q t*K t
  have hf : Continuous F := by dsimp [F,originProduct,QuadraticTangZhang.originProduct]; fun_prop
  have hk : Continuous K := continuous_iff_continuousAt.mpr fun t => (hK t).continuousAt
  have hg : Continuous G := by dsimp [G,adjointCubic]; fun_prop
  have hd (t : ℝ) : HasDerivAt (fun u => F u*K u) (-F t+F t*e t-G t) t := by
    apply ((origin_hasDerivAt_adjoint q t).mul (hK t)).congr_deriv
    dsimp only [F,G]; ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=a) (fun t _ => hd t)
    (((hf.neg.add (hf.mul he)).sub hg).intervalIntegrable 0 a)
  rw [intervalIntegral.integral_sub (f:=fun t => -F t+F t*e t) (g:=G)
      ((hf.neg.add (hf.mul he)).intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    intervalIntegral.integral_add (f:=fun t => -F t) (g:=fun t => F t*e t)
      (hf.neg.intervalIntegrable _ _) ((hf.mul he).intervalIntegrable _ _),
    intervalIntegral.integral_neg] at h
  have h0 : F 0=1 := by simp [F,originProduct,QuadraticTangZhang.originProduct]
  rw [h0,one_mul] at h
  change K 0=F a*K a+(∫ t in (0:ℝ)..a,F t)-(∫ t in (0:ℝ)..a,F t*e t)+(∫ t in (0:ℝ)..a,G t)
  linear_combination h

/-- Absolute cubic remainder on the unit parametrization of the physical ray. -/
theorem adjointCubic_scaled_bound {m : ℕ} (q : Fin m → ℂ) (hq : ∀j, ‖q j‖≤1)
    {a : ℝ} (ha : 0≤a) (t : ℝ) :
    ‖adjointCubic (fun j => (a:ℂ)*q j) t‖≤a^3*directMajorant q a t := by
  unfold adjointCubic directMajorant
  apply (norm_sum_le _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul,norm_pow,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha,mul_pow]
  have h := pow_le_pow_of_le_one (norm_nonneg (q j)) (hq j) (by decide : 2≤3)
  simp only [show ∀ k : Fin m,(t:ℂ)*((a:ℂ)*q k)=(a:ℂ)*(t:ℂ)*q k by intro k; ring]
  rw [←mul_assoc]
  simpa only [norm_prod] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (pow_nonneg ha 3))
    (norm_nonneg (∏ k ∈ Finset.univ.erase j,(1-(a:ℂ)*(t:ℂ)*q k)))

/-- The archived adjoint inequality, including an explicit allowance for
a differentiable test function with nonzero adjoint residual. -/
theorem EndpointViolation.marked_adjoint_necessary {m : ℕ}
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (K e : ℝ → ℂ) (he : Continuous e)
    (hK : let q := fun j => (a:ℂ)*reciprocalFamily a ζ j
      ∀ t : ℝ, HasDerivAt K (((∑ j,q j)+(t:ℂ)*∑ j,q j^2)*K t-1+e t) t) :
    let q := reciprocalFamily a ζ
    ‖K 0‖ ≤ ‖originProduct q a 1‖*‖K 1‖ + ‖jointProduct (fun k => z (i.succAbove k)) q‖/((m:ℝ)+1)
      + (∫ t in (0:ℝ)..1,‖originProduct q a t‖*‖e t‖)
      + a^3*(∫ t in (0:ℝ)..1,t^2*directMajorant q a t*‖K t‖) := by
  let q := reciprocalFamily a ζ
  let Q := fun j => (a:ℂ)*q j
  let F := fun t : ℝ => originProduct q a t
  let J := jointProduct (fun k => z (i.succAbove k)) q
  let G := fun t : ℝ => (t:ℂ)^2*adjointCubic Q t*K t
  have hp := v.radius_pos
  have hq j : ‖q j‖≤1 := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    have h := v.outside _ (Polynomial.isRoot_of_mem_roots hj)
    rw [v.mark_eq,dist_eq_norm] at h
    exact (norm_inv _).trans_le (inv_le_one_of_one_le₀ h.le)
  have hk : Continuous K := continuous_iff_continuousAt.mpr fun t => (hK t).continuousAt
  have hf (t : ℝ) : originProduct Q 1 t=F t := by
    unfold F originProduct QuadraticTangZhang.originProduct
    simp only [Complex.ofReal_one,one_mul,Q]; apply Finset.prod_congr rfl
    intro j _; ring
  have h := marked_adjoint_identity Q 1 K e he hK
  simp only [hf] at h
  have hI : ‖∫ t in (0:ℝ)..1,F t‖ = ‖J‖/((m:ℝ)+1) := by
    have hP := congrArg norm (physical_origin_identity z i v.mark_eq v.simple ζ hζ)
    simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul] at hP
    push_cast at hP
    rw [eq_div_iff (by positivity : (m:ℝ)+1≠0)]
    change ‖(m:ℂ)+1‖*‖∫ t in (0:ℝ)..1,F t‖ = ‖J‖ at hP
    rw [show (m:ℂ)+1=(((m:ℝ)+1:ℝ):ℂ) by push_cast; rfl,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at hP
    rwa [mul_comm]
  have hE := intervalIntegral.norm_integral_le_integral_norm (μ:=volume) (f:=fun t => F t*e t) (by norm_num : (0:ℝ)≤1)
  simp only [norm_mul] at hE
  have hc : Continuous G := by dsimp [G,adjointCubic]; fun_prop
  have hG : ‖∫ t in (0:ℝ)..1,G t‖≤a^3*(∫ t in (0:ℝ)..1,t^2*directMajorant q a t*‖K t‖) := by
    rw [←intervalIntegral.integral_const_mul]
    apply (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans
    apply intervalIntegral.integral_mono_on (by norm_num) (hc.norm.intervalIntegrable _ _)
      ((by unfold directMajorant; fun_prop : Continuous (fun t : ℝ => a^3*(t^2*directMajorant q a t*‖K t‖))).intervalIntegrable _ _)
    intro t ht
    dsimp only [G]
    rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht.1]
    nlinarith only [mul_le_mul_of_nonneg_right (adjointCubic_scaled_bound q hq hp.le t)
      (mul_nonneg (sq_nonneg t) (norm_nonneg (K t)))]
  change ‖K 0‖≤‖F 1‖*‖K 1‖+‖J‖/((m:ℝ)+1)+_+_
  rw [h]
  apply (norm_add_le _ _).trans
  apply add_le_add _ hG
  apply (norm_sub_le _ _).trans
  apply add_le_add _ hE
  simpa only [norm_mul,hI] using norm_add_le (F 1*K 1) (∫ t in (0:ℝ)..1,F t)

end Borcea
