import Borcea.EndpointTenthFockScaled
import Borcea.EndpointTenthSignedPrimitive
import Borcea.EndpointTenthImaginaryDrift

namespace Borcea
open BorceaVariance Polynomial

/-- The two reciprocal drift bounds give a norm bound for the unmarked
ordinary-root contribution to the physical integral test. -/
theorem EndpointViolation.tenth_drift_norm_le {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a≤1/10) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    ‖mean (reciprocalFamily a ζ)‖≤2*a := by
  let μ := mean (reciprocalFamily a ζ)
  obtain ⟨_,_,hI0,_,hr,hr1,_⟩ := v.tenth_fock_parameters hm ha ζ hζ
  have h0 : 0≤μ.re := by
    have hh := (show 0≤(∑ j,(reciprocalFamily a ζ j).im^2)/(m:ℝ)/(22/10) from by positivity).trans hr
    simpa only [div_mul_cancel₀ _ v.radius_pos.ne'] using mul_nonneg hh v.radius_pos.le
  have h1 : μ.re≤a := (div_le_one v.radius_pos).mp hr1
  have hi := v.tenth_imaginary_drift_le hm ha ζ hζ
  change |μ.im|≤8/5*a at hi
  have hd := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at hd
  have hnorm := Complex.sq_norm μ
  simp only [Complex.normSq_apply] at hnorm
  change ‖μ‖≤2*a
  nlinarith only [hnorm,hd,pow_le_pow_left₀ h0 h1 2,norm_nonneg μ,v.radius_pos,sq_nonneg a]

/-- The zero-signed Fock probe controls the derivative ratio on the
integration path. In the formula the factor from the marked zero remains signed. -/
theorem EndpointViolation.tenth_fock_product_bound {m : ℕ} (hm : 148≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a≤1/10) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {t k : ℝ} (ht : 0≤t) (ht1 : t≤1) (hk : 0<k) (hk1 : k≤7/5) :
    let mass := (m:ℝ)*a^2
    ‖originProduct (reciprocalFamily a ζ) a t‖ ≤
      Real.exp (1+k/10+mass*((1-t)^2+k^2)/2)*
        probePick |1-mass*t*(1-t)| (t/k)/(100*mass) := by
  let mass := (m:ℝ)*a^2
  let q := reciprocalFamily a ζ
  have hd := v.tenth_fock_scaled hm ha ht ht1 hk hk1 0
  dsimp only at hd
  simp only [mul_zero,zero_mul,sub_zero,zero_sub,mul_neg,←sub_eq_add_neg] at hd
  have hh : (1:ℂ)-(mass:ℂ)*(t:ℂ)*((1-t:ℝ):ℂ)=((1-mass*t*(1-t):ℝ):ℂ) := by push_cast; ring
  change _ ≤ Real.exp _*probePick ‖(1:ℂ)-(mass:ℂ)*(t:ℂ)*((1-t:ℝ):ℂ)‖ (t/k)/(100*mass) at hd
  rw [hh,Complex.norm_real,Real.norm_eq_abs] at hd
  have hder := congrArg norm (v.derivative_product_at_shift ζ hζ a t)
  rw [norm_mul,show a-a*t=a*(1-t) by ring] at hder
  have hmark : (m:ℝ)+1≤‖(rootPoly z).derivative.eval (z i)‖ := by
    rw [norm_derivative_eq_critical_product]
    have hh : 1≤((rootPoly z).derivative.roots.map (dist (z i))).prod := by
      apply Multiset.one_le_prod
      intro y hy
      obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hy
      exact (v.outside _ (Polynomial.isRoot_of_mem_roots hw)).le
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hh (show 0≤(m:ℝ)+1 by positivity)]
  refine le_trans ?_ hd
  apply (le_div_iff₀ (by positivity : 0<(m:ℝ)+1)).mpr
  nlinarith only [hder,mul_le_mul_of_nonneg_right hmark (norm_nonneg (originProduct q a t))]

theorem EndpointViolation.tenth_product_le_one {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {t : ℝ} (ht : 0≤t) (ht1 : t≤1) : ‖originProduct (reciprocalFamily a ζ) a t‖ ≤ 1 := by
  let q := reciprocalFamily a ζ
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm
  have hbudget := v.segment_factor_budget hm ζ hζ (mul_nonneg v.radius_pos.le ht)
    (mul_le_of_le_one_right v.radius_pos.le ht1)
  have hg : factorMean q (a*t) 1≤1 := by
    simpa only [factorMean,Complex.ofReal_one,mul_one,div_le_one hmp,q] using hbudget
  have hh := originProduct_endpoint_bound hm q (a*t) hg
  simpa [originProduct,QuadraticTangZhang.originProduct,Complex.ofReal_mul,q] using hh

end Borcea

