import Borcea.LargeRadialClosureGaussian
import Mathlib.Analysis.Complex.RealDeriv

namespace Borcea
open Set MeasureTheory

private theorem reciprocal_product_deriv (s : Multiset ℂ) (u : ℝ)
    (hn : ∀q∈s,1-(u:ℂ)*q≠0) :
    HasDerivAt (fun t : ℝ => (s.map (fun q => 1-(t:ℂ)*q)).prod)
      (-(s.map (fun q => q/(1-(u:ℂ)*q))).sum*(s.map (fun q => 1-(u:ℂ)*q)).prod) u := by
  induction s using Multiset.induction_on with
  | empty => simp [hasDerivAt_const]
  | cons x s ih =>
    have dx := (((hasDerivAt_id u).ofReal_comp).mul_const x).const_sub (1:ℂ)
    have ds := ih (fun q hq => hn q (Multiset.mem_cons_of_mem hq))
    simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons]
    apply (dx.mul ds).congr_deriv
    have h := hn x (by simp)
    simp only [id_eq,Complex.ofReal_one,one_mul]
    linear_combination (s.map (fun q => 1-(u:ℂ)*q)).prod * (div_mul_cancel₀ x h)

private theorem reciprocal_product_series (s : Multiset ℂ) (u : ℂ)
    (hn : ∀q∈s,1-u*q≠0) :
    (s.map (fun q => q/(1-u*q))).sum =
    s.sum + u*(s.map (fun q => q^2)).sum + u^2*(s.map (fun q => q^3/(1-u*q))).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons]
    rw [ih (fun q hq => hn q (Multiset.mem_cons_of_mem hq))]
    have hx := hn x (by simp)
    have hi : x/(1-u*x) = x+u*x^2+u^2*(x^3/(1-u*x)) := by
      apply (mul_right_cancel₀ hx)
      linear_combination (div_mul_cancel₀ x hx) - u^2*(div_mul_cancel₀ (x^3) hx)
    linear_combination hi

/-- Removing the linear exponential by differentiation gives the cubic
remainder of the logarithmic derivative without any factor of the drift. -/
theorem reciprocal_gaussian_error_deriv (s : Multiset ℂ) (u : ℝ)
    (hn : ∀q∈s,1-(u:ℂ)*q≠0) :
    let M := s.sum
    let Q := (s.map (fun q => q^2)).sum
    let B (t : ℝ) := (s.map (fun q => 1-(t:ℂ)*q)).prod
    let F (t : ℝ) := Complex.exp (-(t:ℂ)*M-((t^2/2:ℝ):ℂ)*Q)
    let E (t : ℝ) := B t-F t
    let R := (s.map (fun q => q^3/(1-(u:ℂ)*q))).sum
    HasDerivAt E (-M*E u-((u:ℂ)*Q*E u+(u:ℂ)^2*R*B u)) u := by
  dsimp only
  have hT := (hasDerivAt_id u).ofReal_comp
  have h₂ := (((hasDerivAt_id u).pow 2).div_const 2).ofReal_comp
  have hF := ((hT.neg.mul_const s.sum).sub (h₂.mul_const (s.map (fun q => q^2)).sum)).cexp
  apply ((reciprocal_product_deriv s u hn).sub hF).congr_deriv
  rw [reciprocal_product_series s _ hn]
  simp only [id_eq,Pi.sub_apply,Pi.neg_apply,Pi.pow_apply]
  push_cast
  ring

/-- The logarithmic derivative remainder has second-order reciprocal mass. -/
theorem reciprocal_cubic_sum_bound (s : Multiset ℂ) (hs : ∀q∈s,‖q‖≤1)
    {u H : ℝ} (hu : 0≤u) (huh : u≤H) (hH : H<1) :
    ‖(s.map (fun q => q^3/(1-(u:ℂ)*q))).sum‖≤
      (s.map (fun q => ‖q‖^2)).sum/(1-H) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hx := hs x (by simp)
    have hx1 : ‖(u:ℂ)*x‖≤H := by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hu]
      exact (mul_le_of_le_one_right hu hx).trans huh
    have hlow : 1-H≤‖1-(u:ℂ)*x‖ := by
      have hh := norm_sub_norm_le (1:ℂ) ((u:ℂ)*x)
      rw [norm_one] at hh
      linarith only [hh,hx1]
    have hq : ‖x^3/(1-(u:ℂ)*x)‖ ≤ ‖x‖^2/(1-H) := by
      rw [norm_div,norm_pow]
      exact div_le_div₀ (by positivity)
        (by simpa only [pow_succ,mul_one] using mul_le_mul_of_nonneg_left hx (sq_nonneg ‖x‖))
        (by linarith) hlow
    simp only [Multiset.map_cons,Multiset.sum_cons,add_div]
    exact (norm_add_le _ _).trans (add_le_add hq (ih (fun q hq => hs q (Multiset.mem_cons_of_mem hq))))

/-- Integration by parts controls the full linear drift times the local
Gaussian comparison error by a scalar integral and an endpoint value. -/
theorem gaussian_error_parts_bound (s : Multiset ℂ) (hs : ∀q∈s,‖q‖≤1)
    {H : ℝ} (h0 : 0≤H) (hH : H<1) (e b : ℝ→ℝ) (he : Continuous e) (hb : Continuous b)
    (herr : ∀u∈Icc 0 H, ‖(s.map (fun q => 1-(u:ℂ)*q)).prod-
      Complex.exp (-(u:ℂ)*s.sum-((u^2/2:ℝ):ℂ)*(s.map (fun q => q^2)).sum)‖≤e u)
    (hprod : ∀u∈Icc 0 H, ‖(s.map (fun q => 1-(u:ℂ)*q)).prod‖≤b u) :
    let W := (s.map (fun q => ‖q‖^2)).sum
    let E (u : ℝ) := (s.map (fun q => 1-(u:ℂ)*q)).prod-
      Complex.exp (-(u:ℂ)*s.sum-((u^2/2:ℝ):ℂ)*(s.map (fun q => q^2)).sum)
    ‖s.sum‖*‖∫ u in 0..H, E u‖ ≤ e H+
      ∫ u in 0..H, (u*W*e u+u^2*(W/(1-H))*b u) := by
  let W := (s.map (fun q => ‖q‖^2)).sum
  let Q := (s.map (fun q => q^2)).sum
  let B (u : ℝ) := (s.map (fun q => 1-(u:ℂ)*q)).prod
  let F (u : ℝ) := Complex.exp (-(u:ℂ)*s.sum-((u^2/2:ℝ):ℂ)*Q)
  let E (u : ℝ) := B u-F u
  let R (u : ℝ) := (s.map (fun q => q^3/(1-(u:ℂ)*q))).sum
  let J (u : ℝ) := (u:ℂ)*Q*E u+(u:ℂ)^2*R u*B u
  have hW : 0≤W := Multiset.sum_nonneg (fun x hx => by
    obtain ⟨q,_,rfl⟩ := Multiset.mem_map.mp hx; exact sq_nonneg _)
  have hQ : ‖Q‖≤W := by
    dsimp only [Q,W]
    apply (norm_multiset_sum_le (s.map (fun q => q^2))).trans_eq
    rw [Multiset.map_map]
    congr 2
    funext q
    exact norm_pow q 2
  have hden (u : ℝ) (hu : u∈Icc 0 H) (q : ℂ) (hq : q∈s) : 1-(u:ℂ)*q≠0 := by
    apply sub_ne_zero.mpr
    intro h
    have hn : ‖(u:ℂ)*q‖≤H := by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hu.1]
      exact (mul_le_of_le_one_right hu.1 (hs q hq)).trans hu.2
    rw [←h,norm_one] at hn; linarith
  have hcB : Continuous B := continuous_multiset_prod s (fun q _ => by fun_prop)
  have hcF : Continuous F := by dsimp [F]; fun_prop
  have hcE : Continuous E := hcB.sub hcF
  have hcR : ContinuousOn R (Icc 0 H) := continuousOn_multiset_sum s (fun q hq =>
    continuousOn_const.div (by fun_prop) (fun u hu => hden u hu q hq))
  have hcJ : ContinuousOn J (Icc 0 H) := by dsimp [J]; fun_prop
  have hJi : IntervalIntegrable J volume 0 H := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le h0]
  have hmi := (hcE.const_mul (-s.sum)).intervalIntegrable 0 H (μ:=volume)
  have hd (u : ℝ) (hu : u∈uIcc 0 H) : HasDerivAt E (-s.sum*E u-J u) u :=
    reciprocal_gaussian_error_deriv s u (hden u (by rwa [uIcc_of_le h0] at hu))
  have hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hmi.sub hJi)
  rw [intervalIntegral.integral_sub hmi hJi,intervalIntegral.integral_const_mul] at hfund
  have hE0 : E 0=0 := by simp [E,B,F]
  rw [hE0,sub_zero] at hfund
  have hv : -(s.sum*(∫u in 0..H,E u)) = E H + ∫u in 0..H,J u := by
    linear_combination hfund
  have hpoint (u : ℝ) (hu : u∈Icc 0 H) : ‖J u‖ ≤ u*W*e u + u^2*(W/(1-H))*b u := by
    apply (norm_add_le _ _).trans (add_le_add _ _)
    · simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg hu.1]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hQ hu.1) (herr u hu) (norm_nonneg _) (by positivity [hu.1])
    · simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hu.1]
      apply mul_le_mul (mul_le_mul_of_nonneg_left (reciprocal_cubic_sum_bound s hs hu.1 hu.2 hH) (sq_nonneg u))
        (hprod u hu) (norm_nonneg _) (by positivity)
  have hJ := intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) h0
    (Filter.Eventually.of_forall (fun u (hu : u∈Ioc 0 H) => hpoint u ⟨hu.1.le,hu.2⟩))
    ((by fun_prop : Continuous (fun u : ℝ => u*W*e u+u^2*(W/(1-H))*b u)).intervalIntegrable 0 H)
  change ‖s.sum‖*‖∫u in 0..H,E u‖ ≤ _
  rw [←norm_mul,←norm_neg (s.sum*(∫u in 0..H,E u)),hv]
  exact (norm_add_le _ _).trans (add_le_add (herr H ⟨h0,le_rfl⟩) hJ)

end Borcea
