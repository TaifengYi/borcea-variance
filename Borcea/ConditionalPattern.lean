import Borcea.ConditionalCompression

namespace Borcea

private lemma compress_same_sign {n : ℕ} (s : Finset (Fin n)) (y : Fin n → ℝ)
    (hs : 2 ≤ s.card) {q : ℝ} (hq : 2 < q)
    {p : ℝ} (hsgn : (p ≤ 0 ∧ ∀ j ∈ s, 0 ≤ y j) ∨ (0 ≤ p ∧ ∀ j ∈ s, y j ≤ 0)) :
    ∃ l h : ℝ, ((p ≤ l ∧ l ≤ h) ∨ (h ≤ l ∧ l ≤ p)) ∧
      (s.card-1:ℝ)*l+h = ∑ j ∈ s, y j ∧
      (s.card-1:ℝ)*l^2+h^2 = ∑ j ∈ s, y j^2 ∧
      (∑ j ∈ s, |y j|^q) ≤ (s.card-1:ℝ)*|l|^q+|h|^q := by
  rcases hsgn with ⟨hpp,hp⟩ | ⟨hpn,hn⟩
  · obtain ⟨l,h,hl,hlh,hsum,hsq,hobj⟩ := nonnegative_moment_one_high s y hs hp hq
    have ho : ∑ j ∈ s, |y j|^q = ∑ j ∈ s, (y j)^q := by
      exact Finset.sum_congr rfl fun j hj => by rw [abs_of_nonneg (hp j hj)]
    refine ⟨l,h,Or.inl ⟨hpp.trans hl,hlh⟩,hsum,hsq,?_⟩
    simpa only [ho,abs_of_nonneg hl,abs_of_nonneg (hl.trans hlh)] using hobj
  · obtain ⟨l,h,hl,hlh,hsum,hsq,hobj⟩ := nonnegative_moment_one_high s (fun j => -y j) hs
      (fun j hj => neg_nonneg.mpr (hn j hj)) hq
    have ho : ∑ j ∈ s, |y j|^q = ∑ j ∈ s, (-y j)^q := by
      exact Finset.sum_congr rfl fun j hj => by rw [abs_of_nonpos (hn j hj)]
    rw [Finset.sum_neg_distrib] at hsum
    simp only [neg_sq] at hsq
    refine ⟨-l,-h,Or.inr ⟨neg_le_neg hlh,(neg_nonpos.mpr hl).trans hpn⟩,?_,?_,?_⟩
    · linarith only [hsum]
    · simpa only [neg_sq] using hsq
    · simpa only [ho,abs_neg,abs_of_nonneg hl,abs_of_nonneg (hl.trans hlh)] using hobj

/-- At fixed marked modulus, centroid and quadratic moment, the q-moment is
bounded by that of two real extreme coordinates and a common value on all
remaining unmarked coordinates. The common value lies between the extremes. -/
theorem conditional_moment_pattern {n : ℕ} (hn : 4 ≤ n) (z : Fin n → ℂ) (i : Fin n)
    (hz : (∑ j, z j) = 0) {q : ℝ} (hq : 2 < q) :
    ∃ e l h : ℝ, ((e ≤ l ∧ l ≤ h) ∨ (h ≤ l ∧ l ≤ e)) ∧
      ‖z i‖ + e + ((n:ℝ)-3)*l+h = 0 ∧
      ‖z i‖^2 + e^2 + ((n:ℝ)-3)*l^2+h^2 = ∑ j, ‖z j‖^2 ∧
      (∑ j, ‖z j‖^q) ≤ ‖z i‖^q+|e|^q+((n:ℝ)-3)*|l|^q+|h|^q := by
  classical
  obtain ⟨y,hi,hy,hquad,hobj,⟨k,hsgn⟩,_⟩ := conditional_moment_real_reduction z i hz hq
  let T := Finset.univ.erase i
  have hcT : T.card = n-1 := by simp [T]
  have hcard : (T.card:ℝ) = n-1 := by rw [hcT,Nat.cast_sub (by omega)]; norm_num
  have split (f : Fin n → ℝ) : f i + ∑ j ∈ T, f j = ∑ j, f j := Finset.add_sum_erase _ _ (Finset.mem_univ i)
  by_cases heq : k=i
  · subst k
    have hsign : (((0:ℝ) ≤ 0) ∧ ∀ j ∈ T, 0 ≤ y j) ∨ (((0:ℝ) ≤ 0) ∧ ∀ j ∈ T, y j ≤ 0) := by
      rcases hsgn with h | h
      · exact Or.inl ⟨le_rfl,fun j hj => h.2 _ (Finset.mem_erase.mp hj).1⟩
      · exact Or.inr ⟨le_rfl,fun j hj => h.2 _ (Finset.mem_erase.mp hj).1⟩
    obtain ⟨l,h,hlh,hs,he,ho⟩ := compress_same_sign T y (by omega) hq hsign
    rw [hcard] at hs he ho
    refine ⟨l,l,h,hlh.elim (fun h => Or.inl ⟨le_rfl,h.2⟩) (fun h => Or.inr ⟨h.1,le_rfl⟩),?_,?_,?_⟩
    · linarith only [split y,hs,hy,hi]
    · have hsplit := split (fun j => (y j)^2)
      simp only [hi] at hsplit
      linarith only [hsplit,he,hquad]
    · have hsplit := split (fun j => |y j|^q)
      simp only [hi,abs_of_nonneg (norm_nonneg _)] at hsplit
      linarith only [hsplit,ho,hobj]
  · have hk : k ∈ T := Finset.mem_erase.mpr ⟨heq,Finset.mem_univ _⟩
    let s := T.erase k
    have hcs : s.card = n-2 := by simp [s,Finset.card_erase_of_mem hk,hcT]; omega
    have hc : (s.card:ℝ) = n-2 := by rw [hcs,Nat.cast_sub (by omega)]; norm_num
    have hsign : (y k ≤ 0 ∧ ∀ j ∈ s, 0 ≤ y j) ∨ (0 ≤ y k ∧ ∀ j ∈ s, y j ≤ 0) := by
      rcases hsgn with h | h
      · exact Or.inl ⟨h.1,fun j hj => h.2 _ (Finset.mem_erase.mp hj).1⟩
      · exact Or.inr ⟨h.1,fun j hj => h.2 _ (Finset.mem_erase.mp hj).1⟩
    obtain ⟨l,h,hlh,hs,he,ho⟩ := compress_same_sign s y (by omega) hq hsign
    rw [hc] at hs he ho
    have split' (f : Fin n → ℝ) : f i+f k+(∑ j ∈ s, f j) = ∑ j, f j := by
      rw [add_assoc, show f k+∑ j ∈ s, f j = ∑ j ∈ T, f j from T.add_sum_erase f hk, split]
    refine ⟨y k,l,h,hlh,?_,?_,?_⟩
    · linarith only [split' y,hs,hy,hi]
    · have hsplit := split' (fun j => (y j)^2)
      simp only [hi] at hsplit
      linarith only [hsplit,he,hquad]
    · have hsplit := split' (fun j => |y j|^q)
      simp only [hi,abs_of_nonneg (norm_nonneg _)] at hsplit
      linarith only [hsplit,ho,hobj]

end Borcea
