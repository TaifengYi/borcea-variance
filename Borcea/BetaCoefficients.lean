import Sendov.Analytic.Maclaurin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! All orders of the elementary-symmetric coefficient estimate in the
finite beta comparison. The induction extends the Bernoulli argument in
Terence Tao's `Sendov.Analytic.Maclaurin` (imported from the credited
BorceaVariance package) from the penultimate order to each order. -/

namespace Borcea

private lemma beta_esymm_cons (a : ℝ) (t : Multiset ℝ) (k : ℕ) :
    (a ::ₘ t).esymm (k+1) = t.esymm (k+1) + a*t.esymm k := by
  simp only [Multiset.esymm,Multiset.powersetCard_cons,Multiset.map_add,Multiset.sum_add,
    Multiset.map_map,← Multiset.sum_map_mul_left]
  congr 1
  congr 1
  apply Multiset.map_congr rfl
  intro s _
  simp

private lemma beta_power_tangent (k : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u^(k+1) + ((k:ℝ)+1)*(v-u)*u^k ≤ v^(k+1) := by
  obtain rfl|hp := hu.eq_or_lt
  · cases k <;> simp [pow_nonneg hv]
  have h := one_add_mul_sub_le_pow (show -1 ≤ v/u by linarith [div_nonneg hv hp.le]) (k+1)
  have hh := mul_le_mul_of_nonneg_right h (pow_nonneg hp.le (k+1))
  rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hp.ne')] at hh
  rw [Nat.cast_add,Nat.cast_one] at hh
  refine le_trans ?_ hh
  apply le_of_eq
  rw [pow_succ]
  field_simp

/-- Maclaurin's comparison with the arithmetic mean, for all orders and
possibly repeated nonnegative real entries. -/
theorem beta_esymm_mean (t : Multiset ℝ) (ht : ∀ x ∈ t, 0 ≤ x) (k : ℕ) :
    t.esymm k ≤ (t.card.choose k:ℝ)*(t.sum/t.card)^k := by
  induction t using Multiset.induction_on generalizing k with
  | empty => cases k <;> simp [Multiset.esymm,Multiset.powersetCard_zero_right]
  | cons a t ih =>
    obtain ⟨ha,ht'⟩ := Multiset.forall_mem_cons.mp ht
    cases k with
    | zero => simp [Multiset.esymm]
    | succ k =>
      set N := t.card
      let u := t.sum/(N:ℝ)
      let v := (a+(N:ℝ)*u)/((N:ℝ)+1)
      have hN : 0 < (N:ℝ)+1 := by positivity
      have hu : 0 ≤ u := div_nonneg (Multiset.sum_nonneg ht') (Nat.cast_nonneg N)
      have hv : 0 ≤ v := div_nonneg (add_nonneg ha (mul_nonneg (Nat.cast_nonneg N) hu)) hN.le
      have hn : t.sum=(N:ℝ)*u := by
        by_cases he : N=0
        · have hz : t=0 := Multiset.card_eq_zero.mp he; simp [hz,N,u]
        · dsimp [u]; field_simp
      have h1 := ih ht' (k+1)
      have h2 := mul_le_mul_of_nonneg_left (ih ht' k) ha
      change t.esymm (k+1) ≤ (N.choose (k+1):ℝ)*u^(k+1) at h1
      change a*t.esymm k ≤ a*((N.choose k:ℝ)*u^k) at h2
      rw [beta_esymm_cons,Multiset.sum_cons,Multiset.card_cons,hn]
      change _ ≤ ((N+1).choose (k+1):ℝ) * (((a+(N:ℝ)*u)/((N+1:ℕ):ℝ))^(k+1))
      rw [Nat.cast_add,Nat.cast_one]
      change _ ≤ ((N+1).choose (k+1):ℝ)*v^(k+1)
      apply (add_le_add h1 h2).trans
      have hb : (N.choose (k+1):ℝ)+(N.choose k:ℝ)=((N+1).choose (k+1):ℝ) := by
        exact_mod_cast (add_comm _ _).trans (Nat.choose_succ_succ' N k).symm
      have hck : ((N:ℝ)+1)*(N.choose k:ℝ)=((N+1).choose (k+1):ℝ)*((k:ℝ)+1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq N k
      have hvu : ((N:ℝ)+1)*(v-u)=a-u := by dsimp [v]; field_simp; ring
      have he : (N.choose k:ℝ)*(a-u)=((N+1).choose (k+1):ℝ)*((k:ℝ)+1)*(v-u) := by
        rw [← hck,← hvu]; ring
      apply le_trans _ (mul_le_mul_of_nonneg_left (beta_power_tangent k hu hv)
        (Nat.cast_nonneg ((N+1).choose (k+1))))
      apply le_of_eq
      rw [pow_succ]
      linear_combination u^k*u*hb + u^k*he

/-- Absolute elementary-symmetric coefficients normalized as in
the small reciprocal group of the finite beta witness. -/
theorem beta_coefficient_abs {H : ℕ} (b : Fin H → ℂ) (k : ℕ) :
    ‖∑ s ∈ Finset.univ.powersetCard k, ∏ j ∈ s, b j‖ ≤
      (H.choose k:ℝ)*((∑ j, ‖b j‖)/H)^k := by
  let v := Finset.univ.val.map (fun j => ‖b j‖)
  have hv : ∀ x ∈ v, 0 ≤ x := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hx
    exact norm_nonneg _
  have he := beta_esymm_mean v hv k
  simp only [v,Finset.esymm_map_val,Multiset.card_map,Finset.card_val,Finset.card_univ,
    Fintype.card_fin] at he
  apply (norm_sum_le _ _).trans
  rw [Fin.univ_val_map,Multiset.sum_coe,List.sum_ofFn] at he
  simpa only [norm_prod] using he

end Borcea
