import Borcea.Definitions
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace Borcea

/-- The manuscript's p-variance, with multiplicities included in the average. -/
noncomputable def variance {n : ℕ} (p : ℝ) (z : Fin n → ℂ) : ℝ :=
  ⨅ c : ℂ, ((∑ j, dist (z j) c ^ p) / (n : ℝ)) ^ p⁻¹

/-- One critical point attains the marked bound simultaneously for every center. -/
theorem markedBound_iff_variance {n : ℕ} {p : ℝ} (hp : 0 < p)
    (z : Fin n → ℂ) (i : Fin n) :
    MarkedBound p z i ↔
      ∃ w : ℂ, (rootPoly z).derivative.eval w = 0 ∧ dist (z i) w ≤ variance p z := by
  classical
  let f (c : ℂ) := ((∑ j, dist (z j) c ^ p) / (n : ℝ)) ^ p⁻¹
  have hf (c : ℂ) : 0 ≤ f c := by dsimp [f]; positivity
  have hpoint (w c : ℂ) : dist (z i) w ≤ f c ↔
      dist (z i) w ^ p ≤ (∑ j, dist (z j) c ^ p) / (n : ℝ) :=
    Real.le_rpow_inv_iff_of_pos dist_nonneg (by positivity) hp
  constructor
  · intro h
    by_cases hd : (rootPoly z).derivative = 0
    · exact ⟨z i, by simp [hd], by simpa [variance, dist_self] using le_ciInf hf⟩
    obtain ⟨v, hv, _⟩ := h 0
    have hvroot := (Polynomial.mem_roots hd).2 hv
    have hnonempty : (rootPoly z).derivative.roots ≠ 0 := by
      intro he
      simp [he] at hvroot
    obtain ⟨w, hw, hmin⟩ := Multiset.exists_min_image (dist (z i)) hnonempty
    refine ⟨w, (Polynomial.mem_roots hd).1 hw, le_ciInf (fun c => ?_)⟩
    obtain ⟨v, hv, hvdist⟩ := h c
    exact (hmin v ((Polynomial.mem_roots hd).2 hv)).trans ((hpoint v c).2 hvdist)
  · rintro ⟨w, hw, hdist⟩ c
    have hb : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨d, rfl⟩; exact hf d⟩
    exact ⟨w, hw, (hpoint w c).1 (hdist.trans (ciInf_le hb c))⟩

/-- Transfer a tuple inequality to an arbitrary leading coefficient. Properties
of the support of the given polynomial can be used in the tuple proof. -/
theorem polynomial_of_marked_bounds {p : ℝ} (hp : 0 < p) {P : Polynomial ℂ} (hP : P ≠ 0)
    (h : ∀ {n} (z : Fin n → ℂ), n = P.natDegree → (∀ j, z j ∈ P.roots) →
      ∀ i, MarkedBound p z i) {a : ℂ} (ha : P.IsRoot a) :
    ∃ w : ℂ, P.derivative.IsRoot w ∧
      dist a w ≤ ⨅ c : ℂ,
        ((P.roots.map (fun b => dist b c ^ p)).sum / (P.natDegree : ℝ)) ^ p⁻¹ := by
  classical
  let l := P.roots.toList
  let z : Fin l.length → ℂ := fun i => l[i.val]
  have hl : (l : Multiset ℂ) = P.roots := Multiset.coe_toList _
  have hs := IsAlgClosed.splits P
  have hn : l.length = P.natDegree := (Multiset.length_toList _).trans hs.natDegree_eq_card_roots.symm
  have hprod : rootPoly z = (P.roots.map (Polynomial.X - Polynomial.C ·)).prod := by
    calc
      _ = (l.map (Polynomial.X - Polynomial.C ·)).prod :=
        Fin.prod_univ_fun_getElem l _
      _ = (((l : Multiset ℂ).map (Polynomial.X - Polynomial.C ·)).prod) := rfl
      _ = _ := by rw [hl]
  have hfactor : P = Polynomial.C P.leadingCoeff * rootPoly z := by
    rw [hprod]
    exact hs.eq_prod_roots
  have ha' : a ∈ l := Multiset.mem_toList.mpr ((Polynomial.mem_roots hP).2 ha)
  obtain ⟨k, hk, hka⟩ := List.mem_iff_getElem.mp ha'
  have htuple := h z hn (fun j => Multiset.mem_toList.mp (List.getElem_mem j.isLt))
  obtain ⟨w, hw, hvar⟩ :=
    (markedBound_iff_variance hp z ⟨k, hk⟩).mp (htuple ⟨k, hk⟩)
  refine ⟨w, ?_, ?_⟩
  · change P.derivative.eval w = 0
    conv_lhs => rw [hfactor]
    simp [hw]
  · have hsum (c : ℂ) :
        ∑ i, dist (z i) c ^ p = (P.roots.map (fun b => dist b c ^ p)).sum := by
      calc
        _ = (l.map (fun b => dist b c ^ p)).sum := Fin.sum_univ_fun_getElem l _
        _ = (((l : Multiset ℂ).map (fun b => dist b c ^ p)).sum) := rfl
        _ = _ := by rw [hl]
    simpa only [variance, hsum, hn, show z ⟨k, hk⟩ = a from hka] using hvar

/-- The marked tuple bound applies to the roots of any complex polynomial,
including nonmonic polynomials. The sum on the right counts multiplicities. -/
theorem DegreeBound.polynomial {p : ℝ} (hp : 0 < p) {P : Polynomial ℂ}
    (hP : P ≠ 0) (h : DegreeBound P.natDegree p) {a : ℂ} (ha : P.IsRoot a) :
    ∃ w : ℂ, P.derivative.IsRoot w ∧
      dist a w ≤ ⨅ c : ℂ,
        ((P.roots.map (fun b => dist b c ^ p)).sum / (P.natDegree : ℝ)) ^ p⁻¹ := by
  apply polynomial_of_marked_bounds hp hP _ ha
  intro n z hn _ i
  exact (hn.symm ▸ h : DegreeBound n p) z i

end Borcea
