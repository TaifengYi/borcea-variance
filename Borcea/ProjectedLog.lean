import Borcea.AngularProbe
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Quadratic projected-logarithm bound from the degree-149 angular verifier,
proved by an integral formula for the remainder of the logarithm. -/

namespace Borcea

open Set MeasureTheory

private noncomputable def logRemainderIntegral (t : ℝ) := ∫ x in (0:ℝ)..1, x/(1-t*x)

private lemma positive_log_denominator {t x : ℝ} (ht : t < 1) (hx : x ∈ Icc (0:ℝ) 1) :
    0 < 1-t*x := by
  by_cases hx0 : x=0
  · simp [hx0]
  · have h := mul_pos (sub_pos.mpr ht) (lt_of_le_of_ne hx.1 (Ne.symm hx0))
    linarith [hx.2]

private lemma log_integrand_continuous {t : ℝ} (ht : t < 1) :
    ContinuousOn (fun x : ℝ => x/(1-t*x)) (uIcc (0:ℝ) 1) := by
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
  exact continuousOn_id.div ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)))
    fun _ hx => (positive_log_denominator ht hx).ne'

private lemma log_remainder_integral {t : ℝ} (ht : t < 1) :
    -Real.log (1-t)-t = t^2*logRemainderIntegral t := by
  let F := fun x : ℝ => -Real.log (1-t*x)-t*x
  have hd (x) (hx : x ∈ uIcc (0:ℝ) 1) : HasDerivAt F (t^2*(x/(1-t*x))) x := by
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
    have hp := (positive_log_denominator ht hx).ne'
    have htx := (hasDerivAt_id x).const_mul t
    have H := (((htx.const_sub (1:ℝ)).log hp).neg).sub htx
    convert! H using 1
    change t^2*(x/(1-t*x)) = -(-(t*1)/(1-t*x))-t*1
    field_simp; ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuousOn_const.mul (log_integrand_continuous ht)).intervalIntegrable)
  rw [intervalIntegral.integral_const_mul] at hi
  simpa [F, logRemainderIntegral] using hi.symm

private lemma log_remainder_mono {t h : ℝ} (ht : t ≤ h) (hh : h < 1) :
    logRemainderIntegral t ≤ logRemainderIntegral h := by
  apply intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
    (log_integrand_continuous (ht.trans_lt hh)).intervalIntegrable
    (log_integrand_continuous hh).intervalIntegrable
  intro x hx
  apply div_le_div_of_nonneg_left hx.1 (positive_log_denominator hh hx)
  linarith [mul_le_mul_of_nonneg_right ht hx.1]

/-- The quadratic cap tangent at `d` and exact at the right endpoint `R`.
It applies to every real projection up to `R`. -/
theorem projected_log_quadratic {S d R x : ℝ} (hd : d < R) (hx : x ≤ R)
    (hp : 0 < 1+S-2*R) :
    let A := 1+S-2*d
    let h := 2*(R-d)/A
    (-Real.log (1+S-2*x))/2 ≤ -Real.log A/2 + (x-d)/A +
      ((-Real.log (1-h)-h)/(2*(R-d)^2))*(x-d)^2 := by
  let A := 1+S-2*d
  let h := 2*(R-d)/A
  let t := 2*(x-d)/A
  have hA : 0 < A := by dsimp [A]; linarith
  have hhu : h < 1 := by dsimp [h]; rw [div_lt_one hA]; dsimp [A]; linarith
  have hth : t ≤ h := (div_le_div_iff_of_pos_right hA).mpr (by linarith)
  have htu := hth.trans_lt hhu
  have hf := mul_le_mul_of_nonneg_left (log_remainder_mono hth hhu) (sq_nonneg t)
  rw [← log_remainder_integral htu] at hf
  have hK := log_remainder_integral hhu
  have hlog : Real.log (1+S-2*x) = Real.log A + Real.log (1-t) := by
    rw [← Real.log_mul hA.ne' (sub_pos.mpr htu).ne']
    congr 1
    dsimp [t]; field_simp [hA.ne']; dsimp [A]; ring
  have hratio : ((-Real.log (1-h)-h)/(2*(R-d)^2))*(x-d)^2 =
      t^2*logRemainderIntegral h/2 := by
    rw [hK]
    dsimp [t,h]
    field_simp [(sub_pos.mpr hd).ne',hA.ne']
  change -Real.log (1+S-2*x)/2 ≤ -Real.log A/2+(x-d)/A+
    ((-Real.log (1-h)-h)/(2*(R-d)^2))*(x-d)^2
  rw [hratio,hlog]
  have hlin : (x-d)/A = t/2 := by dsimp [t]; ring
  linarith

open Metric

/-- The projected-logarithm inequality for all reciprocal atoms in the
closed unit disk. On its boundary the scalar quadratic is exact in the
first two complex powers. The maximum modulus principle then extends
the bound to interior atoms. -/
theorem projected_log_atom (v q : ℂ) {S d R : ℝ} (hv : ‖v‖ < 1) (hq : ‖q‖ ≤ 1)
    (hS : S ≤ ‖v‖^2) (hR : ‖v‖ ≤ R) (hd : d < R) (hp : 0 < 1+S-2*R) :
    let A := 1+S-2*d
    let h := 2*(R-d)/A
    let K := (-Real.log (1-h)-h)/(2*(R-d)^2)
    (-Real.log ‖1-v*q‖) ≤ -Real.log A/2 + ((v*q).re-d)/A +
      K*((‖v‖^2+((v*q)^2).re)/2-2*d*(v*q).re+d^2) := by
  let A := 1+S-2*d
  let h := 2*(R-d)/A
  let K := (-Real.log (1-h)-h)/(2*(R-d)^2)
  let H := fun z : ℂ => ((-Real.log A/2-d/A+K*(‖v‖^2/2+d^2):ℝ):ℂ) +
    ((1/A-2*K*d:ℝ):ℂ)*(v*z) + ((K/2:ℝ):ℂ)*(v*z)^2
  let F := fun z : ℂ => Complex.exp (-(H z))/(1-v*z)
  have hre (z : ℂ) : (H z).re = -Real.log A/2 + ((v*z).re-d)/A +
      K*((‖v‖^2+((v*z)^2).re)/2-2*d*(v*z).re+d^2) := by
    simp only [H,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  have hden (z : ℂ) (hz : ‖z‖ ≤ 1) : 1-v*z ≠ 0 := by
    have hh : ‖v*z‖ < 1 := (norm_mul v z).trans_lt (by nlinarith [mul_nonneg (norm_nonneg v) (sub_nonneg.mpr hz)])
    intro hzero
    rw [← sub_eq_zero.mp hzero,norm_one] at hh
    exact hh.false
  have hiff (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖F z‖ ≤ 1 ↔ -Real.log ‖1-v*z‖ ≤ (H z).re := by
    rw [show ‖F z‖ = _ from norm_div _ _,Complex.norm_exp,Complex.neg_re,div_le_one (norm_pos_iff.mpr (hden _ hz)),
      ← Real.log_le_log_iff (Real.exp_pos _) (norm_pos_iff.mpr (hden _ hz)),Real.log_exp]
    constructor <;> intro hx <;> linarith
  have hbound (z : ℂ) (hz : ‖z‖ = 1) : ‖F z‖ ≤ 1 := by
    apply (hiff z hz.le).mpr
    let u := v*z
    have hu : ‖u‖=‖v‖ := by simp [u,hz]
    have hproj : u.re ≤ R := (Complex.re_le_norm u).trans (hu.le.trans hR)
    have hreal : ‖1-u‖^2 = 1+‖v‖^2-2*u.re := by
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub]
      simp [Complex.normSq_eq_norm_sq,hu]
    have hidentity (y : ℂ) : (‖y‖^2+(y^2).re)/2=y.re^2 := by
      rw [Complex.sq_norm y,Complex.normSq_apply,pow_two y,Complex.mul_re y y]
      ring
    have hsq := hidentity u
    rw [hu] at hsq
    have hl := Real.log_le_log (by linarith : 0 < 1+S-2*u.re)
      (by linarith [hreal] : 1+S-2*u.re ≤ ‖1-u‖^2)
    rw [Real.log_pow] at hl
    have hsc := projected_log_quadratic hd hproj hp
    change -Real.log (1+S-2*u.re)/2 ≤ -Real.log A/2 + (u.re-d)/A+K*(u.re-d)^2 at hsc
    rw [hre]
    change -Real.log ‖1-u‖ ≤ -Real.log A/2 + (u.re-d)/A+
      K*((‖v‖^2+(u^2).re)/2-2*d*u.re+d^2)
    rw [hsq,show u.re^2-2*d*u.re+d^2=(u.re-d)^2 by ring]
    apply le_trans _ hsc
    norm_num at hl
    linarith only [hl]
  have hF : DiffContOnCl ℂ F (ball 0 1) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ one_ne_zero]
    intro z hz
    have hpz : DifferentiableAt ℂ H z := by dsimp [H]; fun_prop
    exact (hpz.neg.cexp.div ((differentiableAt_id.const_mul v).const_sub _)
      (hden z (by simpa using (mem_closedBall.mp hz)))).differentiableWithinAt
  have HF := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hF
    (fun z hz => hbound z (by simpa [frontier_ball _ one_ne_zero,mem_sphere] using hz))
    (show q ∈ closure (ball (0:ℂ) 1) by simpa [closure_ball _ one_ne_zero,mem_closedBall] using hq)
  simpa only [hre,A,h,K] using (hiff q hq).mp HF

/-- The projected-logarithm probe after summing over the critical reciprocal
distribution. Only its first and second analytic moments enter the bound. -/
theorem projected_log_sum {m : ℕ} (v : ℂ) (q : Fin m → ℂ) (μ β : ℂ) {S d R : ℝ}
    (hv : ‖v‖ < 1) (hq : ∀ i, ‖q i‖ ≤ 1) (hS : S ≤ ‖v‖^2) (hR : ‖v‖ ≤ R)
    (hd : d < R) (hp : 0 < 1+S-2*R)
    (hμ : ∑ i, q i = (m:ℂ)*μ) (hβ : ∑ i, (q i)^2 = (m:ℂ)*β) :
    let A := 1+S-2*d
    let h := 2*(R-d)/A
    let K := (-Real.log (1-h)-h)/(2*(R-d)^2)
    (∑ i, -Real.log ‖1-v*q i‖) ≤ (m:ℝ)*(-Real.log A/2) +
      ((v*((m:ℂ)*μ)).re-m*d)/A +
      K*((m*‖v‖^2+(v^2*((m:ℂ)*β)).re)/2-2*d*(v*((m:ℂ)*μ)).re+m*d^2) := by
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun (i:Fin m) _ =>
    projected_log_atom v (q i) hv (hq i) hS hR hd hp)
  dsimp only at hsum ⊢
  simp only [mul_pow,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_div,
    ← Finset.mul_sum,← Complex.re_sum, Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,hμ,hβ] at hsum
  simpa only [mul_div_assoc] using hsum

/-- A projected-logarithm upper bound for the modulus drop of the actual
probe polynomial. The enumeration repeats every root with its multiplicity.
Substituting the derivative for `P` recovers the native angular comparison. -/
theorem projected_log_polynomial {m : ℕ} (P : Polynomial ℂ) (a v μ β : ℂ)
    (ξ : Fin m → ℂ) (hξ : P.roots = (List.ofFn ξ : Multiset ℂ))
    (ha : P.eval a ≠ 0) (hsep : ∀ w ∈ P.roots, 1 ≤ dist a w) {S d R : ℝ}
    (hv : ‖v‖ < 1) (hS : S ≤ ‖v‖^2) (hR : ‖v‖ ≤ R) (hd : d < R) (hp : 0 < 1+S-2*R)
    (hμ : ∑ i, (a-ξ i)⁻¹ = (m:ℂ)*μ) (hβ : ∑ i, ((a-ξ i)⁻¹)^2 = (m:ℂ)*β) :
    let A := 1+S-2*d
    let h := 2*(R-d)/A
    let K := (-Real.log (1-h)-h)/(2*(R-d)^2)
    Real.log ‖P.eval a‖-Real.log ‖P.eval (a-v)‖ ≤ (m:ℝ)*(-Real.log A/2) +
      ((v*((m:ℂ)*μ)).re-m*d)/A +
      K*((m*‖v‖^2+(v^2*((m:ℂ)*β)).re)/2-2*d*(v*((m:ℂ)*μ)).re+m*d^2) := by
  let q := fun i => (a-ξ i)⁻¹
  have hq (i : Fin m) : ‖q i‖ ≤ 1 := by
    have he := hsep (ξ i) (by rw [hξ]; simp [List.mem_ofFn])
    rw [dist_eq_norm] at he
    exact (norm_inv _).trans_le (inv_le_one_of_one_le₀ he)
  have hb := projected_log_sum v q μ β hv hq hS hR hd hp hμ hβ
  rw [log_probe_identity P a v ha hsep hv,hξ]
  simpa only [Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn,
    Function.comp_def,Finset.sum_neg_distrib,q,div_eq_mul_inv] using hb

end Borcea
