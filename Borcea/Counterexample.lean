import Borcea.Normalization
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Normalization at a closest critical point for the finite-exponent proof. -/

namespace Borcea

open Polynomial

/-- Under a complex similarity, derivative evaluation scales by the
`(n-1)`st power of the linear coefficient. Multiplicities are preserved. -/
theorem derivative_eval_affine {n : ℕ} (z : Fin n → ℂ) (k c w : ℂ) :
    (rootPoly (fun j => k * (z j - c))).derivative.eval (k*(w-c)) =
      k^(n-1) * (rootPoly z).derivative.eval w := by
  classical
  simp only [rootPoly, derivative_prod_finset, eval_finsetSum, eval_prod, map_sub,
    derivative_X, derivative_C, sub_zero, mul_one, eval_sub, eval_X, eval_C,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    _ = ∏ j ∈ Finset.univ.erase i, k*(w-z j) := by
      refine Finset.prod_congr rfl (fun j _ => ?_)
      ring
    _ = _ := by simp [Finset.prod_mul_distrib]

/-- A strict violation yields a centroid-zero configuration with a nonnegative
real mark, nearest critical distance one, and a center with total cost below the degree. -/
theorem normalize_counterexample {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p)
    (z : Fin n → ℂ) (i : Fin n) (hbad : ¬ MarkedBound p z i) :
    ∃ (y : Fin n → ℂ) (a : ℝ) (c : ℂ), 0 ≤ a ∧ y i = (a : ℂ) ∧
      (∑ j, y j) = 0 ∧ (∑ j, dist (y j) c ^ p) < n ∧
      (∀ ξ, (rootPoly y).derivative.eval ξ = 0 → 1 ≤ dist (y i) ξ) ∧
      ∃ ξ, (rootPoly y).derivative.eval ξ = 0 ∧ dist (y i) ξ = 1 := by
  classical
  unfold MarkedBound at hbad
  push Not at hbad
  obtain ⟨c, hc⟩ := hbad
  let P := rootPoly z
  have hd : P.natDegree = n := by simp [P,rootPoly]
  have hd' : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have hcard : P.derivative.roots.card = n-1 := by
    rw [← (IsAlgClosed.splits P.derivative).natDegree_eq_card_roots, natDegree_derivative, hd]
  have hne : P.derivative.roots ≠ 0 := by
    intro h; rw [h, Multiset.card_zero] at hcard; omega
  obtain ⟨v,hv,hmin⟩ := Multiset.exists_min_image (dist (z i)) hne
  have hvroot : P.derivative.eval v = 0 := (Polynomial.mem_roots hd').mp hv
  let d := dist (z i) v
  have hcost := hc v hvroot
  have hdpos : 0 < d := by
    refine lt_of_le_of_ne dist_nonneg (fun he => ?_)
    change 0 = dist (z i) v at he
    rw [← he, Real.zero_rpow hp.ne'] at hcost
    exact (not_lt_of_ge (by positivity)) hcost
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  let μ := (∑ j, z j) / (n : ℂ)
  obtain ⟨u,hu,hui⟩ := exists_rotating_unit (z i - μ)
  let k : ℂ := u / (d : ℂ)
  let T (w : ℂ) := k*(w-μ)
  have hu0 : u ≠ 0 := by intro he; simp [he] at hu
  have hd0 : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdpos.ne'
  have hk : k ≠ 0 := div_ne_zero hu0 hd0
  have hscale (v w : ℂ) : dist (T v) (T w) = dist v w / d := by
    simp only [T, dist_eq_norm, ← mul_sub, sub_sub_sub_cancel_right, norm_mul, k, norm_div,
      hu, Complex.norm_real, Real.norm_of_nonneg hdpos.le, one_div]
    ring
  refine ⟨T ∘ z, ‖z i-μ‖ / d, T c, div_nonneg (norm_nonneg _) hdpos.le, ?_, ?_, ?_, ?_, ?_⟩
  · simp [T,k,div_mul_eq_mul_div,hui]
  · change (∑ j, k*(z j - μ)) = 0
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, Fintype.card_fin]
    dsimp [μ]
    rw [mul_comm (n : ℂ), div_mul_cancel₀ _ hn0, sub_self, mul_zero]
  · change (∑ j, dist (T (z j)) (T c) ^ p) < _
    simp_rw [hscale, Real.div_rpow dist_nonneg hdpos.le]
    rw [← Finset.sum_div, div_lt_iff₀ (Real.rpow_pos_of_pos hdpos _), mul_comm]
    exact (div_lt_iff₀ hnpos).mp hcost
  · intro ξ hξ
    let w := ξ / k + μ
    have hw : T w = ξ := by simp [T,w, hk, mul_comm k]
    have hident := derivative_eval_affine z k μ w
    change (rootPoly (T ∘ z)).derivative.eval (T w) = k^(n-1)*P.derivative.eval w at hident
    rw [hw,hξ] at hident
    have hcritical : P.derivative.eval w = 0 :=
      (mul_eq_zero.mp hident.symm).resolve_left (pow_ne_zero _ hk)
    change 1 ≤ dist (T (z i)) ξ
    rw [← hw,hscale, le_div_iff₀ hdpos, one_mul]
    exact hmin w ((Polynomial.mem_roots hd').mpr hcritical)
  · refine ⟨T v, ?_, ?_⟩
    · change (rootPoly (fun j => k*(z j-μ))).derivative.eval (k*(v-μ)) = 0
      rw [derivative_eval_affine, show (rootPoly z).derivative.eval v = 0 from hvroot, mul_zero]
    · change dist (T (z i)) (T v) = 1
      rw [hscale]
      exact div_self hdpos.ne'

/-- The normalized search with its strict moment budget is equivalent to the
original marked problem at fixed degree and exponent. -/
theorem degreeBound_iff_no_normalized_counterexample {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp : 0 < p) :
    DegreeBound n p ↔ ¬ ∃ (z : Fin n → ℂ) (i : Fin n) (a : ℝ) (c : ℂ),
      0 ≤ a ∧ z i = (a : ℂ) ∧ (∑ j, z j) = 0 ∧ (∑ j, dist (z j) c ^ p) < n ∧
      (∀ ξ, (rootPoly z).derivative.eval ξ = 0 → 1 ≤ dist (z i) ξ) ∧
      ∃ ξ, (rootPoly z).derivative.eval ξ = 0 ∧ dist (z i) ξ = 1 := by
  constructor
  · rintro h ⟨z,i,_,c,_,_,_,hcost,houtside,_⟩
    obtain ⟨w,hw,hbound⟩ := h z i c
    have hd := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) (houtside w hw) hp.le
    rw [Real.one_rpow] at hd
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact (not_lt_of_ge (hd.trans hbound)) ((div_lt_one hn').mpr hcost)
  · intro hh z i
    by_contra hz
    obtain ⟨y,a,c,ht⟩ := normalize_counterexample hn hp z i hz
    exact hh ⟨y,i,a,c,ht⟩

end Borcea
