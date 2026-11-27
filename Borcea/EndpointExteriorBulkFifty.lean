import Borcea.ExteriorPositive
import Borcea.CriticalMoments

/-! Product decay on the entire exterior bulk interval of the radial argument. -/

namespace Borcea

private lemma exterior_exp_majorant {u : ℝ} (hu : 3/2 ≤ u) :
    1+u ≤ Real.exp (917/1500*u) := by
  have h := Real.sum_le_exp_of_nonneg (x := 917/1000) (by norm_num) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have h0 : (5/2:ℝ) ≤ Real.exp (917/1000) := by linarith
  have hx := Real.add_one_le_exp (917/1500*(u-3/2))
  have he : 917/1500*u = 917/1000 + 917/1500*(u-3/2) := by ring
  rw [he, Real.exp_add]
  calc
    _ ≤ (5/2:ℝ) * (917/1500*(u-3/2)+1) := by linarith
    _ ≤ _ := mul_le_mul h0 hx (by linarith) (Real.exp_pos _).le

private lemma exterior_factor {a u : ℝ} (ha : 27 ≤ a) (hu : 3/2 ≤ u) (hua : u ≤ a)
    (w : ℂ) (hd : 1 ≤ ‖(a:ℂ)-w‖) :
    ‖1-(u:ℂ)/((a:ℂ)-w)‖ ≤ Real.exp (-(u/a) + (4/5)*(u/a)*‖w‖) := by
  have hap : 0 < a := by linarith
  have hup : 0 ≤ u := by linarith
  have hk := div_nonneg hup hap.le
  have hkle : u/a ≤ 1 := (div_le_one hap).mpr hua
  have hd0 : (a:ℂ)-w ≠ 0 := norm_pos_iff.mp (by linarith)
  have hane : (a:ℂ) ≠ 0 := by exact_mod_cast hap.ne'
  by_cases hv : ‖w‖ ≤ 5*a/6
  · have hw : a ≤ ‖(a:ℂ)-w‖ + ‖w‖ := by
      simpa [abs_of_nonneg hap.le] using norm_sub_le_norm_sub_add_norm_sub (a:ℂ) w (0:ℂ)
    have hinv : ‖(a:ℂ)-w‖⁻¹ ≤ 4/5 := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      linarith
    have hrewrite : 1-(u:ℂ)/((a:ℂ)-w) =
        ((1-u/a:ℝ):ℂ) - ((u/a:ℝ):ℂ) * (w / ((a:ℂ)-w)) := by
      push_cast
      field_simp
      ring
    rw [hrewrite]
    apply (norm_sub_le _ _).trans
    simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hkle), abs_of_nonneg hup, abs_of_nonneg hap.le]
    apply le_trans _ (Real.add_one_le_exp _)
    rw [div_eq_mul_inv ‖w‖]
    nlinarith only [mul_le_mul_of_nonneg_left hinv (mul_nonneg hk (norm_nonneg w))]
  · have hx : ‖1-(u:ℂ)/((a:ℂ)-w)‖ ≤ 1+u := by
      apply (norm_sub_le _ _).trans
      rw [norm_one,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hup]
      exact add_le_add_right (div_le_self hup hd) _
    apply hx.trans ((exterior_exp_majorant hu).trans (Real.exp_le_exp.mpr _))
    have h1 : u/a ≤ u/27 := div_le_div_of_nonneg_left hup (by norm_num) ha
    have h2 : (u/a)*(5*a/6) = 5*u/6 := by field_simp
    have h3 := mul_le_mul_of_nonneg_left (le_of_not_ge hv) hk
    nlinarith only [h1, h2, h3, hup]

private lemma exterior_product {a u : ℝ} (ha : 27 ≤ a) (hu : 3/2 ≤ u) (hua : u ≤ a)
    (s : Multiset ℂ) (hsep : ∀ w ∈ s, 1 ≤ ‖(a:ℂ)-w‖) :
    ‖(s.map (fun w => 1-(u:ℂ)/((a:ℂ)-w))).prod‖ ≤
      Real.exp (-(s.card:ℝ)*(u/a) + (4/5)*(u/a)*(s.map norm).sum) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons w s ih =>
    have h1 := exterior_factor ha hu hua w (hsep w (by simp))
    have h2 := ih (fun v hv => hsep v (Multiset.mem_cons_of_mem hv))
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one, Multiset.sum_cons, norm_mul]
    apply (mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le).trans
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    exact le_of_eq (by ring)

/-- Every exterior mark at distance at least twenty-seven has exponential decay on
the bulk interval, for both the full critical product and every product
with one occurrence removed. Multiplicities are retained. -/
theorem exterior_bulk_decay_fifty {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) {a u : ℝ}
    (ha : 27 ≤ a) (hu : 3/2 ≤ u) (hua : u ≤ a) (hmean : ∑ i, ‖z i‖ = n)
    (hsep : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (a:ℂ) w) :
    let s := (rootPoly z).derivative.roots
    let F := fun w : ℂ => 1-(u:ℂ)/((a:ℂ)-w)
    ‖(s.map F).prod‖ ≤ Real.exp (-(1/5)*((n:ℝ)-1)*(u/a)) ∧
    ∀ w ∈ s, ‖((s.erase w).map F).prod‖ ≤ Real.exp ((1-(1/5)*((n:ℝ)-1))*(u/a)) := by
  classical
  let s := (rootPoly z).derivative.roots
  have hnR : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hk : 0 ≤ u/a := div_nonneg (by linarith) (by linarith)
  have hc : (s.card:ℝ) = (n:ℝ)-1 := by
    dsimp [s]
    rw [BorceaVariance.roots_card, Polynomial.natDegree_derivative]
    simp [rootPoly, Nat.cast_sub (by omega : 1 ≤ n)]
  have hnorm := critical_convex_average hn z
    (convexOn_norm (convex_univ : Convex ℝ (Set.univ : Set ℂ)))
    (fun _ => Set.mem_univ _) (Set.mem_univ _) norm_zero
  rw [hmean, div_self (by linarith : (n:ℝ) ≠ 0), div_le_one (by linarith)] at hnorm
  change (s.map norm).sum ≤ (n:ℝ)-1 at hnorm
  have h' (w : ℂ) (hw : w ∈ s) : 1 ≤ ‖(a:ℂ)-w‖ := by
    simpa only [dist_eq_norm] using hsep w (Polynomial.isRoot_of_mem_roots hw)
  constructor
  · apply (exterior_product ha hu hua s h').trans (Real.exp_le_exp.mpr _)
    rw [hc]
    nlinarith only [mul_le_mul_of_nonneg_left hnorm hk]
  · intro w hw
    change w ∈ s at hw
    apply (exterior_product ha hu hua (s.erase w)
      (fun v hv => h' v (Multiset.mem_of_mem_erase hv))).trans (Real.exp_le_exp.mpr _)
    have he := Multiset.cons_erase hw
    have hc' := congrArg (fun t : Multiset ℂ => (t.card:ℝ)) he
    have hs' := congrArg (fun t : Multiset ℂ => (t.map norm).sum) he
    simp only [Multiset.card_cons, Nat.cast_add, Nat.cast_one] at hc'
    simp only [Multiset.map_cons, Multiset.sum_cons] at hs'
    rw [hc] at hc'
    have hs : ((s.erase w).map norm).sum ≤ (n:ℝ)-1 := by linarith [norm_nonneg w]
    nlinarith only [mul_le_mul_of_nonneg_left hs hk,
      congrArg (fun t => t*(u/a)) hc']

/-- The common decay rate 0.026 from the outer integral estimate in
`radial_six.tex`. Its stated condition (n−1)/a ≥ 350 and a ≥ 6 implies
the weaker degree threshold used here. -/
theorem exterior_bulk_radial_fifty {n : ℕ} (hn : 101 ≤ n) (z : Fin n → ℂ) {a u : ℝ}
    (ha : 27 ≤ a) (hu : 3/2 ≤ u) (hua : u ≤ a) (hmean : ∑ i, ‖z i‖ = n)
    (hsep : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (a:ℂ) w) :
    let s := (rootPoly z).derivative.roots
    let F := fun w : ℂ => 1-(u:ℂ)/((a:ℂ)-w)
    let bound := Real.exp (-(19/100)*((n:ℝ)-1)*(u/a))
    ‖(s.map F).prod‖ ≤ bound ∧ ∀ w ∈ s, ‖((s.erase w).map F).prod‖ ≤ bound := by
  obtain ⟨h, h'⟩ := exterior_bulk_decay_fifty (by omega : 2 ≤ n) z ha hu hua hmean hsep
  have hnR : 101 ≤ (n:ℝ) := by exact_mod_cast hn
  have hk : 0 ≤ u/a := div_nonneg (by linarith) (by linarith)
  constructor
  · apply h.trans (Real.exp_le_exp.mpr _)
    apply mul_le_mul_of_nonneg_right _ hk; linarith
  · intro w hw
    apply (h' w hw).trans (Real.exp_le_exp.mpr _)
    apply mul_le_mul_of_nonneg_right _ hk; linarith

end Borcea
