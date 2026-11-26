import Borcea.Integral
import BorceaVariance.CriticalPoints
import Mathlib.Analysis.SpecialFunctions.Log.Summable

namespace Borcea
open Polynomial BorceaVariance

/-- A disk of radius one free of critical points forces unconditional
separation of every other ordinary root from the mark. -/
theorem marked_pair_separation {m : ℕ} (z : Fin (m+1) → ℂ) (i j : Fin (m+1)) (hj : j ≠ i)
    (hf : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (z i) w) :
    Real.log 2 ≤ (m:ℝ)*dist (z i) (z j) := by
  classical
  have hreg : (rootPoly z).derivative.eval (z i) ≠ 0 := by
    intro h; have hh := hf _ h; simp only [dist_self] at hh; linarith
  let Y := z j-z i
  have hY : Y ≠ 0 := by
    intro h; apply hreg; rw [derivative_eval_mark]; apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
    exact sub_eq_zero.mpr (sub_eq_zero.mp h).symm
  have hcard : (rootPoly z).derivative.roots.card = m := by
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_derivative]; simp [rootPoly]
  have he := multiset_fin_enumeration (rootPoly z).derivative.roots
  rw [hcard] at he
  obtain ⟨ζ,hζ⟩ := he
  let q (k : Fin m) := (z i-ζ k)⁻¹
  have hq (k) : ‖q k‖ ≤ 1 := by
    have hw : ζ k ∈ (rootPoly z).derivative.roots := by rw [← hζ]; simp
    have hh := hf _ (Polynomial.isRoot_of_mem_roots hw)
    rw [dist_eq_norm] at hh
    exact (norm_inv _).le.trans (inv_le_one_of_one_le₀ hh)
  let F (t : ℝ) := ∏ k, (1+q k*(Y*(t:ℂ)))
  have hI := marked_integral_identity z i (z j) hreg
  rw [← hζ] at hI
  simp only [Multiset.map_coe,List.map_ofFn,Multiset.prod_coe,List.prod_ofFn,Function.comp_def] at hI
  have hroot : (rootPoly z).eval (z j) = 0 := by
    simp only [rootPoly,eval_prod,eval_sub,eval_X,eval_C]; exact Finset.prod_eq_zero (Finset.mem_univ _) (sub_self _)
  rw [hroot] at hI
  have hzero : (∫ t : ℝ in (0:ℝ)..1, F t) = 0 := (mul_eq_zero.mp hI).resolve_left (mul_ne_zero hY hreg)
  by_contra! hbad
  have heq : ‖Y‖ = dist (z i) (z j) := by rw [dist_comm,dist_eq_norm]
  rw [← heq] at hbad
  let C := Real.exp ((m:ℝ)*‖Y‖)-1
  have hC : C < 1 := by have hh := Real.exp_lt_exp.mpr hbad; rw [Real.exp_log (by norm_num)] at hh; dsimp [C]; linarith
  have hb (t : ℝ) (ht : t ∈ Set.uIoc (0:ℝ) 1) : ‖F t-1‖ ≤ C := by
    rw [Set.uIoc_of_le (by norm_num)] at ht
    have hterm (k : Fin m) : ‖q k*(Y*(t:ℂ))‖ ≤ ‖Y‖ := by
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1.le]
      calc
        _ ≤ 1*(‖Y‖*1) := mul_le_mul (hq k) (mul_le_mul_of_nonneg_left ht.2 (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) ht.1.le) zero_le_one
        _ = _ := by ring
    have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hterm k)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
    exact (Finset.norm_prod_one_add_sub_one_le Finset.univ (fun k => q k*(Y*(t:ℂ)))).trans
      (sub_le_sub_right (Real.exp_le_exp.mpr hsum) _)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hb
  have hfint : IntervalIntegrable F MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable; dsimp [F]; fun_prop
  rw [intervalIntegral.integral_sub hfint intervalIntegrable_const,hzero] at hint
  norm_num at hint
  linarith

end Borcea
