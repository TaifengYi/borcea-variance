import Borcea.MiddlePanelSlabs

namespace Borcea.LowDegreeCover.MiddlePanels
open FiniteExclusions FiniteCells UniformBoxes FastCover

structure LogEntry where
  x : ℚ
  cap : ℚ

def ordBank (src : Array UniformInverseRows.Row) (pos : 0<src.size)
    (valid : ∀ i : Fin src.size, src[i].valid=true) : RowBank := fun j =>
  let i : Fin src.size := ⟨j%src.size,Nat.mod_lt _ pos⟩
  ⟨src[i],valid i⟩

def logBank (src : Array LogEntry) (pos : 0<src.size)
    (valid : ∀ i : Fin src.size, Support.logUpperOK src[i].x src[i].cap=true) : ℕ→LogRow := fun j =>
  let i : Fin src.size := ⟨j%src.size,Nat.mod_lt _ pos⟩
  ⟨src[i].x,src[i].cap,valid i⟩

structure Stage where
  degree : ℕ
  ordinary : ℚ
  critical : ℚ
  logN : ℚ
  lo : ℚ
  hi : ℚ
  root : Region
  boxes : Bank
  tree : Tree
  witnesses : ℕ→Row

def Stage.geometry (s : Stage) : Bool :=
  FastCover.check (fun j=>(s.boxes.get j).region) s.tree s.root

def Stage.numeric (s : Stage) (rows : RowBank) (logs : ℕ→LogRow) : Bool :=
  s.boxes.test (leaf (s.degree-1) s.ordinary s.critical s.logN rows logs s.witnesses)

def Stage.guards (s : Stage) (U₀ : ℚ) : Bool :=
  let m := s.degree-1
  decide (6≤m ∧ m≤39 ∧ VarianceScan.slabCap (m+1) s.lo U₀≤s.ordinary ∧
    ((m:ℚ)-1)/m*s.ordinary≤s.critical ∧
    s.root.val=⟨⟨0,8⟩,⟨0,1⟩,⟨0,1⟩,⟨0,s.hi⟩⟩) &&
    Support.logUpperOK (1/((m:ℚ)+1)) (-s.logN)

theorem Stage.excludes (s : Stage) (U₀ : ℚ) (rows : RowBank) (logs : ℕ→LogRow)
    (guard : s.guards U₀=true) (geom : s.geometry=true) (ok : s.numeric rows logs=true) :
    SlabExcludes (s.degree-1) U₀ s.lo s.hi := by
  obtain ⟨g,l⟩ := Bool.and_eq_true_iff.mp guard
  obtain ⟨hm,hM,cap,crit,dom⟩ := of_decide_eq_true g
  exact of_bank _ hm hM _ _ _ _ _ _ rows logs s.witnesses s.boxes s.tree s.root cap crit l dom geom ok

end Borcea.LowDegreeCover.MiddlePanels
