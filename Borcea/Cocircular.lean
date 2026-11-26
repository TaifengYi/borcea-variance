import Borcea.Analytic
import Borcea.Monotonicity

namespace Borcea
open Polynomial

private lemma disk_reciprocal_projection {a c z : ℂ} (haz : a ≠ z)
    (hz : dist z c ≤ dist a c) : (1/2:ℝ) ≤ ((a-c)/(a-z)).re := by
  have hd : 0 < Complex.normSq (a-z) := Complex.normSq_pos.mpr (sub_ne_zero.mpr haz)
  have hq := pow_le_pow_left₀ dist_nonneg hz 2
  simp only [dist_eq_norm,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im] at hq
  rw [Complex.div_re,← add_div,le_div_iff₀ hd]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  linarith only [hq]

private lemma project_reciprocals (s : Multiset ℂ) (v a : ℂ) :
    (v * (s.map (fun w => 1/(a-w))).sum).re = (s.map (fun w => (v/(a-w)).re)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons w s ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,mul_add,Complex.add_re,ih,mul_one_div]

private lemma projection_sum {s : Multiset ℂ} {f : ℂ → ℝ} {b : ℝ}
    (h : ∀ x ∈ s, b ≤ f x) : (s.card:ℝ)*b ≤ (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hx := h x (Multiset.mem_cons_self _ _)
    have hs := ih (fun j hj => h j (Multiset.mem_cons_of_mem hj))
    simp only [Multiset.card_cons,Nat.cast_add,Nat.cast_one,Multiset.map_cons,Multiset.sum_cons]
    linarith

private lemma projection_sum_lt {s : Multiset ℂ} {f : ℂ → ℝ} {b : ℝ}
    (hn : s ≠ 0) (h : ∀ x ∈ s, f x < b) : (s.map f).sum < (s.card:ℝ)*b := by
  induction s using Multiset.induction_on with
  | empty => exact (hn rfl).elim
  | cons x s ih =>
    have hx := h x (Multiset.mem_cons_self _ _)
    by_cases hzero : s=0
    · subst s; simpa using hx
    · have hh := ih hzero (fun y hy => h y (Multiset.mem_cons_of_mem hy))
      simp only [Multiset.card_cons,Nat.cast_add,Nat.cast_one,Multiset.map_cons,Multiset.sum_cons]
      linarith

/-- Any root on the boundary of a disk containing all the roots has a critical
point within that disk's radius of the mark. The estimate uses the projection
of the first reciprocal trace in the direction from the center to the mark. -/
theorem critical_near_boundary_mark {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) (i : Fin n)
    (c : ℂ) (hbound : ∀ j, dist (z j) c ≤ dist (z i) c) :
    ∃ w : ℂ, (rootPoly z).derivative.eval w = 0 ∧ dist (z i) w ≤ dist (z i) c := by
  classical
  let a := z i
  let D := (rootPoly z).derivative
  let Q : Polynomial ℂ := ∏ j ∈ Finset.univ.erase i, (X-C (z j))
  have hP : rootPoly z = (X-C a)*Q :=
    (Finset.mul_prod_erase Finset.univ (fun j => X-C (z j)) (Finset.mem_univ i)).symm
  have hd : D.eval a = Q.eval a := by simp [D,hP,derivative_mul]
  by_cases hzero : Q.eval a = 0
  · exact ⟨a,hd.trans hzero,by change dist a a ≤ _; simp⟩
  have hd0 : D.eval a ≠ 0 := hd ▸ hzero
  have hD' : D.derivative.eval a = 2*Q.derivative.eval a := by simp [D,hP,derivative_mul,two_mul]
  have hQcard : Q.roots.card = n-1 := by
    rw [← (IsAlgClosed.splits Q).natDegree_eq_card_roots]
    simp [Q]
  have hDcard : D.roots.card = n-1 := by
    rw [← (IsAlgClosed.splits D).natDegree_eq_card_roots]
    simp [D,rootPoly]
  have htrace : (D.roots.map (fun w => ((a-c)/(a-w)).re)).sum =
      2*(Q.roots.map (fun t => ((a-c)/(a-t)).re)).sum := by
    rw [← project_reciprocals, ← project_reciprocals,
      ← (IsAlgClosed.splits D).eval_derivative_div_eval_of_ne_zero hd0,
      ← (IsAlgClosed.splits Q).eval_derivative_div_eval_of_ne_zero hzero,hd,hD']
    rw [show (a-c)*(2*Q.derivative.eval a/Q.eval a) = 2*((a-c)*(Q.derivative.eval a/Q.eval a)) by ring]
    simp
  have hQ := projection_sum (s:=Q.roots) (f:=fun t => ((a-c)/(a-t)).re) (b:=1/2) (by
    intro t ht
    have hroot := Polynomial.isRoot_of_mem_roots ht
    have hne : a ≠ t := by rintro rfl; exact hzero hroot
    change (∏ j ∈ Finset.univ.erase i, (X-C (z j))).eval t = 0 at hroot
    simp only [eval_prod,eval_sub,eval_X,eval_C,Finset.prod_eq_zero_iff,sub_eq_zero] at hroot
    obtain ⟨j,_,rfl⟩ := hroot
    exact disk_reciprocal_projection hne (hbound j))
  by_contra! hbad
  have hD := projection_sum_lt (s:=D.roots) (f:=fun w => ((a-c)/(a-w)).re) (b:=1)
    (by intro he; rw [he,Multiset.card_zero] at hDcard; omega) (by
      intro w hw
      have hlt := hbad w (Polynomial.isRoot_of_mem_roots hw)
      change dist a c < dist a w at hlt
      simp only [dist_eq_norm] at hlt
      apply (Complex.re_le_norm _).trans_lt
      rw [norm_div,div_lt_one ((norm_nonneg _).trans_lt hlt)]
      exact hlt)
  rw [hQcard] at hQ
  rw [hDcard] at hD
  linarith only [hQ,hD,htrace]

/-- For roots on one circle whose centroid is its center, that center
minimizes total distance. Radial unit directions give a supporting linear
functional for the distance of each individual root. -/
private lemma cocircular_median {n : ℕ} (z : Fin n → ℂ) (c d : ℂ) {R : ℝ}
    (hR : 0 < R) (hc : ∑ j, (z j-c) = 0) (hr : ∀ j, dist (z j) c = R) :
    (n:ℝ)*R ≤ ∑ j, dist (z j) d := by
  let V (j : Fin n) := z j - c
  have hnorm (j : Fin n) : ‖V j‖ = R := by simpa only [V,dist_eq_norm] using hr j
  have heq (j : Fin n) : ((starRingEnd ℂ (V j))*(z j-d)).re =
      R^2+((starRingEnd ℂ (V j))*(c-d)).re := by
    rw [show z j - d = V j+(c-d) by dsimp [V]; ring, mul_add, Complex.add_re,
      ← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,hnorm]
    rw [Complex.ofReal_re]
  have hzero : (∑ j, ((starRingEnd ℂ (V j))*(c-d)).re) = 0 := by
    rw [← Complex.re_sum, ← Finset.sum_mul, ← map_sum, show (∑ j, V j) = 0 from hc]
    simp
  have hbound (j : Fin n) : R^2+((starRingEnd ℂ (V j))*(c-d)).re ≤ R * dist (z j) d := by
    rw [← heq]
    simpa [dist_eq_norm,norm_mul,hnorm] using Complex.re_le_norm ((starRingEnd ℂ (V j))*(z j-d))
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hbound j)
  simp only [Finset.sum_add_distrib,hzero,add_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum] at hs
  apply (mul_le_mul_iff_left₀ hR).mp
  linarith only [hs]

/-- Every centered cocircular configuration satisfies Borcea's marked bound
for all p≥1, with arbitrary angular positions and multiplicities. -/
theorem markedBound_of_centered_cocircular {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) (i : Fin n)
    (c : ℂ) {R p : ℝ} (hc : ∑ j, (z j-c) = 0)
    (hr : ∀ j, dist (z j) c = R) (hp : 1 ≤ p) : MarkedBound p z i := by
  refine MarkedBound.mono (p := 1) ?_ (by norm_num) hp
  obtain ⟨w,hw,hdist⟩ := critical_near_boundary_mark hn z i c (fun j => (hr j).trans_le (hr i).ge)
  rw [hr i] at hdist
  intro d
  refine ⟨w,hw,?_⟩
  simp only [Real.rpow_one]
  apply hdist.trans
  by_cases hR : 0 < R
  · apply (le_div_iff₀ (by exact_mod_cast (show 0 < n by omega) : 0 < (n:ℝ))).mpr
    simpa [mul_comm] using cocircular_median z c d hR hc hr
  · exact (le_of_not_gt hR).trans (by positivity)

end Borcea
