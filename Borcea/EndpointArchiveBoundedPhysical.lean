import Borcea.EndpointArchiveCutoffCommon
import Borcea.EndpointArchiveBoundedWindows
import Borcea.EndpointExteriorDriftBands300

namespace Borcea.ArchiveSymbol.BoundedWindows
open ExteriorArchiveBoxes

def floorAt (p : ℕ) : ℚ := if 40≤p ∧ p≤100 then 2/25 else marginQ p

def Sector.epsilon (s : Sector) : ℚ := s.epsN/(s.epsD:ℚ)

def Sector.window (s : Sector) (c : Box×ℕ) :=
  boxWindow c.1 c.2 (driftBudget (some (s.drift:ℚ)) c.1)

/-- The complete, finite scalar obligation for a bounded exterior sector. -/
def Sector.checked (s : Sector) : Prop := ∀ c∈s.tree.cells s.box,
  (s.window c).acceptedWithFloor numericRow s.epsilon floorAt=true

def countRange (w : Window ℚ) (ε : ℚ) (lo hi : ℕ) : Prop :=
  ∀ p, lo≤p → p<hi → w.passWithFloor numericRow ε p (floorAt p)=true

theorem countRange_of_check {w : Window ℚ} {ε : ℚ} {lo hi : ℕ}
    (h : (List.range' lo (hi-lo)).all (fun p=>w.passWithFloor numericRow ε p (floorAt p))=true) :
    countRange w ε lo hi := by
  intro p h1 h2
  exact List.all_eq_true.mp h p (List.mem_range'_1.mpr ⟨h1,by omega⟩)

theorem countRange_join {w : Window ℚ} {ε : ℚ} {lo mid hi : ℕ}
    (a : countRange w ε lo mid) (b : countRange w ε mid hi) : countRange w ε lo hi := by
  intro p h1 h2
  by_cases h : p<mid
  · exact a p h1 h
  · exact b p (by omega) h2

theorem leaf_of_counts {w : Window ℚ} {ε : ℚ} {stop : ℕ}
    (hw : w.admissible=true ∧ 0<w.ku ∧ w.ku*w.cap<stop) (h : countRange w ε 0 stop) :
    w.acceptedWithFloor numericRow ε floorAt=true := by
  rw [Window.acceptedWithFloor,Bool.and_eq_true]
  refine ⟨hw.1,List.all_eq_true.mpr ?_⟩
  intro p _
  by_cases hl : p<stop
  · exact h p (Nat.zero_le _) hl
  · have hp : (stop:ℚ)≤p := by exact_mod_cast (Nat.le_of_not_gt hl)
    have hcap : w.cap<w.rlo p := (lt_div_iff₀ hw.2.1).mpr (by linarith only [hw.2.2,hp])
    simp [Window.passWithFloor,hcap]

def treeChecks (m : ℕ) (ε : ℚ) : CutTree → Box → Prop
  | .leaf t,b => (boxWindow b t (driftBudget (some (m:ℚ)) b)).acceptedWithFloor numericRow ε floorAt=true
  | .splitK l r,b => treeChecks m ε l b.leftK ∧ treeChecks m ε r b.rightK
  | .splitY l r,b => treeChecks m ε l b.leftY ∧ treeChecks m ε r b.rightY

theorem Sector.checked_of_tree {s : Sector} (h : treeChecks s.drift s.epsilon s.tree s.box) :
    s.checked := by
  intro c hc
  have step {tree : CutTree} {b : Box} (ht : treeChecks s.drift s.epsilon tree b)
      (hm : c∈tree.cells b) : (s.window c).acceptedWithFloor numericRow s.epsilon floorAt=true := by
    induction tree generalizing b with
    | leaf t => obtain rfl := List.mem_singleton.mp hm; exact ht
    | splitK l r il ir | splitY l r il ir =>
      rcases List.mem_append.mp hm with hh|hh
      · exact il ht.1 hh
      · exact ir ht.2 hh
  exact step h hc

theorem Sector.exclude {s : Sector} (hc : s.checked)
    (disks : ∀ p, 2≤p → p≤390 → Window.Disk p (numericRow p) (floorAt p))
    {n : ℕ} (hn : 300≤n) {z : Fin n→ℂ} {i : Fin n} {a : ℝ} (V : EndpointViolation z i a)
    (ha : 6≤a) (hK : 20*a≤n) (hb : s.box.contains ((n:ℝ)/a) (1/a))
    (hE : Real.exp (1-a)≤s.epsilon)
    (hM : ((rootPoly z).derivative.roots.map (fun q=>(((a:ℂ)-q)⁻¹).re)).sum≤(s.drift:ℝ)) : False := by
  obtain ⟨c,hm,hp⟩ := s.tree.cover s.box hb
  have hw := hc c hm
  obtain ⟨h1,h2,h3,h4⟩ := boxWindow_contains c.2 (driftBudget (some (s.drift:ℚ)) c.1) hp
  refine Window.excludeWithFloor numericRow _ floorAt (fun p hp hu _ => disks p hp hu) hw hn V ha (Or.inl hK)
    h1 h2 h3 h4 ?_ hE
  have hs : (s.window c).valid=true := by
    simp only [Window.acceptedWithFloor,Window.admissible,Bool.and_eq_true] at hw
    exact hw.1.1
  have hkl := (Window.valid_shape hs).kl
  have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hKa := div_pos hN V.radius_pos
  let M := ((rootPoly z).derivative.roots.map (fun q=>(((a:ℂ)-q)⁻¹).re)).sum
  change M*a/n≤((s.drift/(c.1.kl/(10^10:ℚ)):ℚ):ℝ)
  calc
    _ = M/((n:ℝ)/a) := by field_simp
    _ ≤ (s.drift:ℝ)/((n:ℝ)/a) := div_le_div_of_nonneg_right hM hKa.le
    _ ≤ (s.drift:ℝ)/(s.window c).real.kl := div_le_div_of_nonneg_left (by positivity) hkl h1
    _ = _ := by simp [Sector.window,boxWindow,Window.real]

private theorem exp_cap {a b e : ℝ} (he : 0<e) (hab : b≤a-1) (hx : 1/e≤Real.exp b) :
    Real.exp (1-a)≤e := by
  rw [show 1-a=-(a-1) by ring,Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
  have h := hx.trans (Real.exp_le_exp.mpr hab)
  linarith only [(div_le_iff₀ he).mp h]

theorem eps_eight {a : ℝ} (ha : 8≤a) : Real.exp (1-a)≤1/1000 := by
  apply exp_cap (b:=7) (by norm_num) (by linarith)
  have h := Real.sum_le_exp_of_nonneg (x:=(7:ℝ)) (by norm_num) 15
  norm_num [Finset.sum_range_succ,Nat.factorial] at h ⊢
  linarith
theorem eps_seven {a : ℝ} (ha : 7≤a) : Real.exp (1-a)≤1/400 := by
  apply exp_cap (b:=6) (by norm_num) (by linarith)
  have h := Real.sum_le_exp_of_nonneg (x:=(6:ℝ)) (by norm_num) 17
  norm_num [Finset.sum_range_succ,Nat.factorial] at h ⊢
  linarith
theorem eps_six {a : ℝ} (ha : 6≤a) : Real.exp (1-a)≤17/2500 := by
  apply exp_cap (b:=5) (by norm_num) (by linarith)
  have h := Real.sum_le_exp_of_nonneg (x:=(5:ℝ)) (by norm_num) 15
  norm_num [Finset.sum_range_succ,Nat.factorial] at h ⊢
  linarith

end Borcea.ArchiveSymbol.BoundedWindows

