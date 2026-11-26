import Borcea.CriticalMoments
import Borcea.DirectPrimitive
import Borcea.Monotonicity

/-! Counting the critical points within distance four of the mark gives an
angle-independent direct-primitive exclusion on the degree-149 radial band. -/

namespace Borcea

open BorceaVariance

private theorem cutoff_stats {m : ℕ} (hm : 0 < m) (ζ : Fin m → ℂ) {a : ℝ}
    (ha : 0 ≤ a) (hA : a ≤ 27/5) (hf : ∀ j, 1 ≤ ‖(a:ℂ)-ζ j‖)
    (hbudget : ∑ j, ‖ζ j‖ ≤ m) (L : Finset (Fin m))
    (hsmall : ∀ j ∈ Lᶜ, ‖reciprocalFamily a ζ j‖ ≤ 1/4)
    (hcard : 200*(L.card:ℝ) ≤ 23*m) :
    factorMean (reciprocalFamily a ζ) a 1 ≤ 401/500 ∧
      secondMoment (reciprocalFamily a ζ) ≤ 171/1000 := by
  classical
  let q := reciprocalFamily a ζ
  let F (j : Fin m) := ‖(1:ℂ)-(a:ℂ)*q j‖
  have hq (j : Fin m) : ‖q j‖ ≤ 1 := by
    simpa [q,reciprocalFamily] using inv_le_one_of_one_le₀ (hf j)
  have hfact (j : Fin m) : F j = ‖ζ j‖*‖q j‖ := by
    have hi := reciprocal_mul a ζ (fun k => norm_pos_iff.mp (zero_lt_one.trans_le (hf k))) j
    have hj : 1-(a:ℂ)*q j = -ζ j*q j := by dsimp [q]; linear_combination -hi
    simp only [F,hj,norm_mul,norm_neg]
  have htop (j : Fin m) : F j ≤ 1+a := calc
    _ ≤ ‖(1:ℂ)‖+‖(a:ℂ)*q j‖ := norm_sub_le _ _
    _ ≤ _ := by simp [abs_of_nonneg ha]; exact mul_le_of_le_one_right ha (hq j)
  have hlow (j : Fin m) (hj : j ∈ Lᶜ) : F j ≤ (1/4)*‖ζ j‖ := by
    rw [hfact,mul_comm]
    exact mul_le_mul_of_nonneg_right (hsmall j hj) (norm_nonneg _)
  have hhi (j : Fin m) (_ : j ∈ L) : F j ≤ (1/4)*‖ζ j‖+24/5 := by
    by_cases hz : ‖ζ j‖ ≤ a+1
    · have he := mul_le_of_le_one_right (norm_nonneg (ζ j)) (hq j)
      rw [← hfact] at he
      linarith
    · linarith [htop j]
  have upper := add_le_add (Finset.sum_le_sum hhi) (Finset.sum_le_sum hlow)
  rw [L.sum_add_sum_compl] at upper
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at upper
  have hb := L.sum_add_sum_compl (fun j => ‖ζ j‖)
  have hM : 0 < (m:ℝ) := by exact_mod_cast hm
  constructor
  · unfold factorMean
    simp only [Complex.ofReal_one,mul_one]
    apply (div_le_iff₀ hM).mpr
    change ∑ j, F j ≤ _
    linarith only [upper,hcard,hbudget,hb]
  · have h1 := Finset.sum_le_sum (s:=L) (fun j _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hq j) 2)
    have h2 := Finset.sum_le_sum (s:=Lᶜ) (fun j hj =>
      pow_le_pow_left₀ (norm_nonneg _) (hsmall j hj) 2)
    change (∑ j ∈ Lᶜ, ‖q j‖^2) ≤ _ at h2
    have hh := add_le_add h1 h2
    rw [L.sum_add_sum_compl,sum_sq_eq_card_mul_secondMoment hm] at hh
    simp only [Finset.sum_const,nsmul_eq_mul,one_pow,mul_one] at hh
    have hc : (L.card:ℝ)+(Lᶜ.card:ℝ)=(m:ℝ) := by exact_mod_cast
      (show L.card+Lᶜ.card=m by rw [Finset.card_add_card_compl,Fintype.card_fin])
    apply (mul_le_mul_iff_right₀ hM).mp
    nlinarith only [hh,hc,hcard]

private theorem cutoff_cost {m : ℕ} (hm : 148 ≤ m) {a s r : ℝ} (ha : 0 ≤ a)
    (hA : a ≤ 27/5) (hs0 : 0 ≤ s) (hs : s ≤ 171/1000) (hr : r ≤ 1) :
    (401/500:ℝ)^m + ((m:ℝ)/((m:ℝ)+1))*(1*r*(Real.sqrt s)^m) +
      a^2*s/((1-401/500-(401/500)/((m:ℝ)-1))^2*((m:ℝ)+1)) < 1 := by
  have hmR : 148 ≤ (m:ℝ) := by exact_mod_cast hm
  have hγ : (19/100:ℝ) ≤ 1-401/500-(401/500)/((m:ℝ)-1) := by
    have : (401/500)/((m:ℝ)-1) ≤ 8/1000 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith
  have hden := mul_le_mul (pow_le_pow_left₀ (by norm_num) hγ 2)
    (show (149:ℝ) ≤ m+1 by linarith) (by norm_num) (sq_nonneg _)
  have hnum := mul_le_mul (pow_le_pow_left₀ ha hA 2) hs hs0 (by norm_num)
  have rem := div_le_div₀ (by norm_num : 0 ≤ (27/5:ℝ)^2*(171/1000)) hnum (by norm_num) hden
  have hsqrt : Real.sqrt s ≤ 1/2 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
  have hroot := (pow_le_pow_left₀ (Real.sqrt_nonneg s) hsqrt m).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 30 ≤ m by omega))
  have hleft := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 401/500) (by norm_num)
    (show 30 ≤ m by omega)
  have hmr : ((m:ℝ)/((m:ℝ)+1))*r ≤ 1 :=
    (mul_le_of_le_one_right (by positivity) hr).trans ((div_le_one (by positivity)).mpr (by linarith))
  have hmid := (mul_le_of_le_one_left (pow_nonneg (Real.sqrt_nonneg s) m) hmr).trans hroot
  rw [one_mul,← mul_assoc]
  norm_num at rem hmid hleft
  linarith only [rem,hmid,hleft]

/-- In degrees at least 149 and for all angles, a strict failure at any
normalized marked radius in [0,5.4] needs more than 23/200 of the critical
occurrences strictly within distance four. At degree 149 at least 18
critical occurrences must therefore be present in that open disk. -/
theorem radial_count_markedBound {m : ℕ} (hm : 148 ≤ m) (z : Fin (m+1) → ℂ)
    (i : Fin (m+1)) {a : ℝ} (hi : z i = (a:ℂ)) (ha : 0 ≤ a) (hA : a ≤ 27/5)
    (hmean : ∑ j, ‖z j‖ = (m+1:ℕ))
    (hmedian : ∀ c : ℂ, (∑ j, ‖z j‖) ≤ ∑ j, dist (z j) c)
    (hcount : 200*((rootPoly z).derivative.roots.filter (fun ξ => dist (a:ℂ) ξ < 4)).card ≤ 23*m)
    {p : ℝ} (hp : 1 ≤ p) : MarkedBound p z i := by
  classical
  apply MarkedBound.mono (p:=1) _ (by norm_num) hp
  suffices he : ∃ ξ, (rootPoly z).derivative.eval ξ=0 ∧ dist (a:ℂ) ξ ≤ 1 by
    obtain ⟨ξ,hξ,hd⟩ := he
    intro c
    refine ⟨ξ,hξ,?_⟩
    simp only [Real.rpow_one,hi]
    apply hd.trans
    rw [le_div_iff₀ (by positivity),one_mul,← hmean]
    exact hmedian c
  by_contra! hf
  have hcard : (rootPoly z).derivative.roots.card=m := by
    rw [BorceaVariance.roots_card,Polynomial.natDegree_derivative]
    simp [rootPoly]
  have he := multiset_fin_enumeration (rootPoly z).derivative.roots
  rw [hcard] at he
  obtain ⟨ζ,hζ⟩ := he
  have hfz (j : Fin m) : 1 ≤ ‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [← hζ]; simp
    simpa only [dist_eq_norm] using (hf _ (Polynomial.isRoot_of_mem_roots hj)).le
  let L := Finset.univ.filter (fun j => dist (a:ℂ) (ζ j) < 4)
  have hl : 200*(L.card:ℝ) ≤ 23*m := by
    rw [← hζ,← Fin.univ_val_map, Multiset.filter_map, Multiset.card_map] at hcount
    exact_mod_cast hcount
  have hb := critical_convex_average (by omega : 2 ≤ m+1) z
    (convexOn_norm (convex_univ : Convex ℝ (Set.univ : Set ℂ)))
    (fun _ => Set.mem_univ _) (Set.mem_univ _) norm_zero
  rw [hmean,div_self (by positivity),← hζ] at hb
  simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,Multiset.map_coe,Multiset.sum_coe,
    List.map_ofFn,List.sum_ofFn,Function.comp_def] at hb
  obtain ⟨hκ,hs⟩ := cutoff_stats (by omega : 0 < m) ζ ha hA hfz
    ((div_le_one (by exact_mod_cast (show 0 < m by omega))).mp hb) L (by
      intro j hj
      have hd : 4 ≤ ‖(a:ℂ)-ζ j‖ := by
        simpa [L,dist_eq_norm] using (Finset.mem_compl.mp hj)
      rw [reciprocalFamily,norm_inv,inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hd) hl
  have hγ : 0 < 1-401/500-(401/500)/((m:ℝ)-1) := by
    have hmR : 148 ≤ (m:ℝ) := by exact_mod_cast hm
    have : (401/500)/((m:ℝ)-1) ≤ 1/100 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith
  have hM : ∏ j, ‖z j‖ ≤ 1 := by
    have hg := prod_le_mean_pow Finset.univ (fun j => ‖z j‖) (by simp) (fun _ _ => norm_nonneg _)
    simpa [hmean,show (m:ℝ)+1 ≠ 0 by positivity] using hg
  have hd : (rootPoly z).derivative.eval (z i) ≠ 0 := by
    intro h
    have bad := hf _ h
    rw [hi,dist_self] at bad
    linarith
  have bound := direct_linear_physical_test (by omega : 2 ≤ m) z i hi hd ζ hζ hκ hγ hM
  let q := reciprocalFamily a ζ
  have hvar : ‖mean q‖^2 ≤ secondMoment q :=
    sub_nonneg.mp (centeredVariance_nonneg (by omega : 0 < m) q)
  exact (cutoff_cost hm ha hA (QuadraticTangZhang.secondMoment_nonneg q) hs
    (show ‖mean q‖ ≤ 1 by nlinarith [sq_nonneg (‖mean q‖-1)])).not_ge bound

end Borcea
