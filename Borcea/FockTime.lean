import Borcea.Analytic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Time-resolved endpoint and integral inequality for the degree-149
positive-angular verifier. The index `N` selects any initial portion of
the time mesh, as in the early-exit rule in `positive.cpp`. -/

namespace Borcea

open Polynomial Set MeasureTheory

/-- The second reciprocal resolvent gives the derivative of the marked
endpoint pair along the whole segment. -/
theorem fock_pair_derivative {m : ℕ} (P : Polynomial ℂ) (a u : ℂ) (ξ : Fin m → ℂ)
    (hc : P.derivative.roots = (List.ofFn ξ : Multiset ℂ)) (ha : P.derivative.eval a ≠ 0)
    (hsep : ∀ w ∈ P.derivative.roots, 1 ≤ dist a w) (hu : ‖u‖ < 1) :
    let q := fun j => (a-ξ j)⁻¹
    let E := P.derivative - C (∑ j, q j)*P
    E.derivative.eval (a-u) =
      P.derivative.eval (a-u)*u*(∑ j, (q j)^2/(1-u*q j)) := by
  classical
  let D := P.derivative
  let q := fun j => (a-ξ j)⁻¹
  have hD : D ≠ 0 := by intro h; exact ha (by change D.eval a=0; simp [h])
  have hzero : D.eval (a-u) ≠ 0 := by
    intro h
    have hx := hsep (a-u) ((Polynomial.mem_roots hD).mpr h)
    rw [dist_eq_norm,sub_sub_cancel] at hx
    exact hu.not_ge hx
  have he := (IsAlgClosed.splits D).eval_derivative_eq_eval_mul_sum hzero
  change D.roots = _ at hc
  rw [hc] at he
  simp only [Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn,Function.comp_def] at he
  have hid (j : Fin m) : 1/((a-u)-ξ j)-q j = u*((q j)^2/(1-u*q j)) := by
    have hx : ξ j ∈ D.roots := by rw [hc]; simp [List.mem_ofFn]
    have hdist := hsep (ξ j) hx
    have hne : a-ξ j ≠ 0 := sub_ne_zero.mpr (dist_pos.mp (by linarith))
    have hv : (a-u)-ξ j ≠ 0 := by
      intro h
      rw [← sub_eq_zero.mp h,dist_eq_norm,sub_sub_cancel] at hdist
      exact hu.not_ge hdist
    have hd : 1-u*q j ≠ 0 := by
      dsimp [q]; intro eq
      field_simp [hne] at eq
      apply hv; linear_combination eq
    dsimp only [q] at hd ⊢
    have hv' : a-ξ j-u ≠ 0 := by rwa [sub_right_comm]
    field_simp [hne,hv,hv',hd]
    ring
  dsimp only
  rw [map_sub, derivative_C_mul,eval_sub,eval_C_mul]
  change D.derivative.eval (a-u)-(∑ j,q j)*D.eval (a-u)=_
  rw [he,mul_comm (∑ j, q j),← mul_sub,← Finset.sum_sub_distrib]
  simp_rw [hid,← Finset.mul_sum]
  ring

private lemma time_mesh_bound (f : ℝ → ℂ) (hf : Continuous f) (N : ℕ)
    (t B : ℕ → ℝ) (ht : ∀ j < N, t j ≤ t (j+1))
    (hb : ∀ j < N, ∀ x ∈ Icc (t j) (t (j+1)), ‖f x‖ ≤ B j*x) :
    ‖∫ x in t 0..t N, f x‖ ≤ ∑ j ∈ Finset.range N, B j*((t (j+1))^2-(t j)^2)/2 := by
  rw [← intervalIntegral.sum_integral_adjacent_intervals
    (fun j (_ : j<N) => hf.intervalIntegrable (t j) (t (j+1)))]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) (ht _ hj')
    (Filter.Eventually.of_forall fun x (hx : x ∈ Ioc (t j) (t (j+1))) => hb j hj' x ⟨hx.1.le,hx.2⟩)
    ((continuous_const.mul continuous_id).intervalIntegrable (t j) (t (j+1)))
  rw [intervalIntegral.integral_const_mul,integral_id] at h
  exact h.trans_eq (by ring)

/-- The actual polynomial satisfies the weighted time-strip inequality.
Each `B j` bounds the product of derivative modulus and reciprocal
resolvent over its closed time strip. A strict reverse numerical
comparison therefore excludes the assumed unit critical separation. -/
theorem fock_time_bound {m : ℕ} (P : Polynomial ℂ) (a v : ℂ) (ξ : Fin m → ℂ)
    (hc : P.derivative.roots = (List.ofFn ξ : Multiset ℂ)) (ha : P.derivative.eval a ≠ 0)
    (hroot : P.eval a = 0) (hsep : ∀ w ∈ P.derivative.roots, 1 ≤ dist a w)
    (N : ℕ) (t B : ℕ → ℝ) (ht0 : t 0=0) (ht : Monotone t)
    (hv : ‖v‖*t N < 1)
    (hB : ∀ j < N, ∀ x ∈ Icc (t j) (t (j+1)),
      let q := fun i => (a-ξ i)⁻¹
      ‖P.derivative.eval (a-v*(x:ℂ))‖ * ‖∑ i, (q i)^2/(1-v*(x:ℂ)*q i)‖ ≤ B j) :
    ‖P.derivative.eval a‖ ≤
      ‖P.derivative.eval (a-v*(t N:ℂ))-(∑ j, (a-ξ j)⁻¹)*P.eval (a-v*(t N:ℂ))‖ +
      ∑ j ∈ Finset.range N, (‖v‖^2*B j)*((t (j+1))^2-(t j)^2)/2 := by
  let S := ∑ j, (a-ξ j)⁻¹
  let E := P.derivative - C S*P
  let w := fun x : ℝ => a-v*(x:ℂ)
  let g := fun x : ℝ => -v*E.derivative.eval (w x)
  have hg : Continuous g := by dsimp [g,w]; fun_prop
  have hE (x : ℝ) : HasDerivAt (fun x : ℝ => E.eval (w x)) (g x) x := by
    have h := (E.hasDerivAt (w x)).comp (x:ℂ) (((hasDerivAt_id (x:ℂ)).const_mul v).const_sub a)
    simpa [Function.comp_def,g,w,mul_comm] using h.comp_ofReal
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=t 0) (b:=t N)
    (fun x _ => hE x) (hg.intervalIntegrable _ _)
  have hEa : E.eval (w (t 0)) = P.derivative.eval a := by simp [E,w,ht0,hroot]
  rw [hEa] at hFTC
  have hlim := time_mesh_bound g hg N t (fun j => ‖v‖^2*B j) (fun j _ => ht (by omega)) (by
    intro j hj x hx
    have hxn : 0 ≤ x := by have hz := ht (Nat.zero_le j); rw [ht0] at hz; exact hz.trans hx.1
    have hxt : x ≤ t N := hx.2.trans (ht (by omega))
    have hnorm : ‖v*(x:ℂ)‖ = ‖v‖*x := by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hxn]
    have hux : ‖v*(x:ℂ)‖ < 1 := by rw [hnorm]; exact (mul_le_mul_of_nonneg_left hxt (norm_nonneg v)).trans_lt hv
    have hpair := fock_pair_derivative P a (v*x) ξ hc ha hsep hux
    change E.derivative.eval (w x) = _ at hpair
    rw [show g x = -v*E.derivative.eval (w x) from rfl,hpair,norm_mul,norm_neg,norm_mul,norm_mul,hnorm]
    nlinarith only [mul_le_mul_of_nonneg_left (hB j hj x hx) (mul_nonneg (sq_nonneg ‖v‖) hxn)])
  have heq : P.derivative.eval a = E.eval (w (t N)) - (∫ x in t 0..t N,g x) := by
    rw [hFTC]; abel
  apply (congrArg norm heq).le.trans
  apply (norm_sub_le _ _).trans
  simpa only [E,eval_sub,eval_C_mul,w,S] using
    add_le_add_right hlim ‖E.eval (w (t N))‖

end Borcea
