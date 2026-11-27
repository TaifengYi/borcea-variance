import Mathlib.Tactic

namespace Borcea.ExteriorArchiveBoxes

structure Box where
  kl : ℕ
  ku : ℕ
  yl : ℕ
  yu : ℕ
deriving Repr, DecidableEq

def Box.contains (b : Box) (K y : ℝ) : Prop :=
  (b.kl:ℝ) ≤ 10^10*K ∧ 10^10*K ≤ b.ku ∧ (b.yl:ℝ) ≤ 10^10*y ∧ 10^10*y ≤ b.yu

inductive CutTree where
  | leaf (hundredths : ℕ)
  | splitK (left right : CutTree)
  | splitY (left right : CutTree)
deriving Inhabited

def CutTree.leaves : CutTree → ℕ
  | .leaf _ => 1
  | .splitK l r | .splitY l r => l.leaves + r.leaves

def Box.leftK (b : Box) : Box := {b with ku := (b.kl+b.ku)/2}
def Box.rightK (b : Box) : Box := {b with kl := (b.kl+b.ku)/2}
def Box.leftY (b : Box) : Box := {b with yu := (b.yl+b.yu)/2}
def Box.rightY (b : Box) : Box := {b with yl := (b.yl+b.yu)/2}

def CutTree.cells : CutTree → Box → List (Box × ℕ)
  | .leaf t, b => [(b,t)]
  | .splitK l r, b => l.cells b.leftK ++ r.cells b.rightK
  | .splitY l r, b => l.cells b.leftY ++ r.cells b.rightY

/-- Exact integer midpoint splits preserve every physical parameter pair,
including parameters on boundaries shared by adjacent leaves. -/
theorem CutTree.cover (tree : CutTree) (box : Box) {K y : ℝ} (hb : box.contains K y) :
    ∃ c∈tree.cells box, c.1.contains K y := by
  induction tree generalizing box with
  | leaf t => exact ⟨(box,t),by simp [cells],hb⟩
  | splitK l r il ir =>
    rcases le_total (10^10*K) (((box.kl+box.ku)/2:ℕ):ℝ) with h|h
    · obtain ⟨c,hc,hp⟩ := il box.leftK ⟨hb.1,h,hb.2.2⟩
      exact ⟨c,List.mem_append_left _ hc,hp⟩
    · obtain ⟨c,hc,hp⟩ := ir box.rightK ⟨h,hb.2⟩
      exact ⟨c,List.mem_append_right _ hc,hp⟩
  | splitY l r il ir =>
    rcases le_total (10^10*y) (((box.yl+box.yu)/2:ℕ):ℝ) with h|h
    · obtain ⟨c,hc,hp⟩ := il box.leftY ⟨hb.1,hb.2.1,hb.2.2.1,h⟩
      exact ⟨c,List.mem_append_left _ hc,hp⟩
    · obtain ⟨c,hc,hp⟩ := ir box.rightY ⟨hb.1,hb.2.1,h,hb.2.2.2⟩
      exact ⟨c,List.mem_append_right _ hc,hp⟩

end Borcea.ExteriorArchiveBoxes
