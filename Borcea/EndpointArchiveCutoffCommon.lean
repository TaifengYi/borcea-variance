import Borcea.EndpointArchiveNarrow
import Borcea.EndpointExteriorSignedDrift300Complete
import Borcea.EndpointExteriorArchiveDispatch

namespace Borcea.ArchiveSymbol
open ExteriorArchiveBoxes

abbrev Receipts := ∀ p, 2≤p → p≤390 → Window.SymbolReceipt p (numericRow p)

def driftBudget (m : Option ℚ) (b : Box) : ℚ :=
  match m with | none=>2 | some M=>M/(b.kl/(10^10:ℚ))

/-- Apply a tree whose drift input is either the universal normalized bound
or an absolute upper bound on the real reciprocal sum. -/
theorem exclude_tree {n : ℕ} (hn : 300≤n) {z : Fin n→ℂ} {i : Fin n} {a : ℝ}
    (V : EndpointViolation z i a) (ha6 : 6≤a) (bank : Receipts)
    {m : Option ℚ} {τ ε : ℚ} {tree : CutTree} {b : Box}
    (ht : TreeOK (driftBudget m) 390 τ ε tree b)
    (hb : b.contains ((n:ℝ)/a) (1/a))
    (hlin : 20*a≤n ∨ ((22/5)*a≤n ∧ τ≤2/5))
    (hex : Real.exp (1-a)≤(ε:ℝ))
    (hm : ∀ M, m=some M → 0≤M ∧
       ((rootPoly z).derivative.roots.map (fun q=>(((a:ℂ)-q)⁻¹).re)).sum≤(M:ℝ)) : False := by
  obtain ⟨c,hc,hp⟩ := tree.cover b hb
  let w := boxWindow c.1 c.2 (driftBudget m c.1)
  have hw : LeafOK w 390 τ ε := treeOK_mem ht hc
  obtain ⟨hlo,hhi,hyl,hyu⟩ := boxWindow_contains c.2 (driftBudget m c.1) hp
  have hlin' : 20*a≤n ∨ ((22/5)*a≤n ∧ w.tau≤2/5) :=
    hlin.imp_right (fun h=>⟨h.1,hw.tau.trans h.2⟩)
  apply Window.exclude _ _ (fun p h1 h2 _ => bank p h1 h2) hw.check hn V ha6 hlin' hlo hhi hyl hyu _ hex
  cases m with
  | none =>
    change _≤((2:ℚ):ℝ)
    exact_mod_cast universal_drift (by omega) V ha6
  | some m =>
    obtain ⟨hm0,hM⟩ := hm m rfl
    have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have ha := V.radius_pos
    have hK := div_pos hn' ha
    have hs : w.valid=true := by
      have h := hw.check
      simp only [Window.accepted,Window.admissible,Bool.and_eq_true] at h
      exact h.1.1
    have hkl := (Window.valid_shape hs).kl
    let M := ((rootPoly z).derivative.roots.map (fun q=>(((a:ℂ)-q)⁻¹).re)).sum
    change M*a/n≤((m/(c.1.kl/(10^10:ℚ)):ℚ):ℝ)
    calc
      _ = M/((n:ℝ)/a) := by field_simp
      _ ≤ (m:ℝ)/((n:ℝ)/a) := div_le_div_of_nonneg_right hM hK.le
      _ ≤ (m:ℝ)/w.real.kl := div_le_div_of_nonneg_left (by exact_mod_cast hm0) hkl hlo
      _ = _ := by simp [w,Window.real,boxWindow]

theorem shifted_caps {n : ℕ} (hn : 300≤n) {z : Fin n→ℂ} {i : Fin n} {a : ℝ}
    (V : EndpointViolation z i a) (ha6 : 6≤a) (hk : 22≤(n:ℝ)/a) (hu : ((n:ℝ)-1)/a<350) :
    let M := ((rootPoly z).derivative.roots.map (fun q=>(((a:ℂ)-q)⁻¹).re)).sum
    M≤23 ∧ (62≤(n:ℝ)/a → M≤18) ∧ (102≤(n:ℝ)/a → M≤15) := by
  intro M
  let K := ((n:ℝ)-1)/a
  have ha := V.radius_pos
  have hy : 1/a≤1 := (div_le_one ha).mpr (by linarith)
  have he : K=(n:ℝ)/a-1/a := by dsimp [K]; ring
  have hl : 21≤K := by linarith only [hk,hy,he]
  have h := V.exterior_drift_lt_shifted_level hn ha6 hl hu
  let j := ⌊(K-21)/10⌋₊
  change M<(ExteriorFineGrid.level j:ℝ)+1 at h
  have h4 (ht : 62≤(n:ℝ)/a) : 4≤j :=
    (Nat.le_floor (by linarith only [ht,hy,he] : (4:ℝ)≤(K-21)/10))
  have h8 (ht : 102≤(n:ℝ)/a) : 8≤j :=
    (Nat.le_floor (by linarith only [ht,hy,he] : (8:ℝ)≤(K-21)/10))
  by_cases hA : j<4
  · norm_num [ExteriorFineGrid.level,hA] at h
    exact ⟨h.le,fun ht=>False.elim ((by omega : ¬4≤j) (h4 ht)),
      fun ht=>False.elim ((by omega : ¬8≤j) (h8 ht))⟩
  by_cases hB : j<8
  · norm_num [ExteriorFineGrid.level,hA,hB] at h
    exact ⟨by linarith only [h],fun _=>h.le,fun ht=>False.elim ((by omega : ¬8≤j) (h8 ht))⟩
  norm_num [ExteriorFineGrid.level,hA,hB] at h
  exact ⟨by linarith only [h],fun _=>by linarith only [h],fun _=>h.le⟩

end Borcea.ArchiveSymbol

