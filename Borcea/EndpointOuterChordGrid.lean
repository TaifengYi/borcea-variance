import Borcea.FiniteCells
import Borcea.EndpointFockExp

namespace Borcea.OuterChord
open FiniteCells

structure Box where
  radius : Interval
  ratio : Interval
  root : ℚ
  gamma : ℚ
  deriving DecidableEq

def node (N j : ℕ) : ℚ := if j≤N then 16*j/N else 46

def nodePrice (b : Box) (l h : ℚ) : ℚ :=
  let u := min b.radius.hi (h/b.root)
  let g := b.ratio.lo*b.radius.lo*b.root
  let c := (1/2-b.ratio.hi)*l^2/(1+u)+g*l*max 0 (1-u/b.radius.lo)/(1+u)^2
  let e := g*l-h^2/2
  let chord := (9/2)*FockArithmetic.expUp (-c)
  if 0≤e then min chord ((33/20)*FockArithmetic.expUp (-e)) else chord

def panelPrice (b : Box) (N j : ℕ) : ℕ :=
  let l := node N j
  let h := node N (j+1)
  ⌈1000000*(h^2-l^2)/2*nodePrice b l h⌉₊

def part (b : Box) (N k : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => part b N k j + panelPrice b N (k+j)

def sumCost (b : Box) (N k : ℕ) := ∑j∈Finset.range k,panelPrice b N j

theorem append_part {b : Box} {N k j v w : ℕ}
    (p : sumCost b N k≤v) (q : part b N k j≤w) : sumCost b N (k+j)≤v+w := by
  have eq : sumCost b N (k+j) = sumCost b N k + part b N k j := by
    clear q
    induction j with
    | zero => simp [part]
    | succ j ih =>
      rw [Nat.add_succ, show ∀j,sumCost b N (j+1)=sumCost b N j+panelPrice b N j by
        intro j; simp [sumCost,Finset.sum_range_succ],ih,part,Nat.add_assoc]
  rw [eq];exact Nat.add_le_add p q

def Admissible (b : Box) : Prop :=
  1<b.radius.lo ∧ b.radius.lo≤b.radius.hi ∧ 0≤b.ratio.lo ∧ b.ratio.hi≤1/2 ∧ 0<b.root ∧
  1≤b.gamma ∧ b.radius.hi+1≤b.gamma*b.radius.lo*(b.radius.lo-1) ∧
  b.root^2*(b.radius.hi+((b.gamma+1)*b.radius.hi-1)*b.ratio.hi*b.radius.hi)≤299

instance (b : Box) : Decidable (Admissible b) := by unfold Admissible;infer_instance

def Covered (al au rl ru : ℚ) : Prop := ∀ a r : ℝ,
    (al:ℝ)≤a → a≤(au:ℝ) → (rl:ℝ)≤r → r≤(ru:ℝ) →
    ∃ b : Box, ∃N : ℕ, b.radius.Contains a ∧ b.ratio.Contains r ∧ Admissible b ∧
      0<N ∧ sumCost b N (N+1)<890000

theorem single (al au rl ru x c : ℚ) (N : ℕ) (ok : Admissible ⟨⟨al,au⟩,⟨rl,ru⟩,x,c⟩)
    (np : 0<N) (price : sumCost ⟨⟨al,au⟩,⟨rl,ru⟩,x,c⟩ N (N+1)<890000) :
    Covered al au rl ru := fun _ _ al' au' rl' ru' => ⟨_,N,⟨al',au'⟩,⟨rl',ru'⟩,ok,np,price⟩

theorem radius_cut {al d au rl ru : ℚ} (h : Covered al d rl ru) (k : Covered d au rl ru) : Covered al au rl ru := by
  intro a r l u rl' ru'
  rcases le_total a (d:ℝ) with hd|hd
  · exact h a r l hd rl' ru'
  · exact k a r hd u rl' ru'

theorem ratio_cut {al au rl d ru : ℚ} (h : Covered al au rl d) (k : Covered al au d ru) : Covered al au rl ru := by
  intro a r al' au' l u
  rcases le_total r (d:ℝ) with hd|hd
  · exact h a r al' au' l hd
  · exact k a r al' au' hd u
end Borcea.OuterChord