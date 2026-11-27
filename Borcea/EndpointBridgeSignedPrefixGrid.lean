import Borcea.EndpointBridgeFockTerminal

namespace Borcea.CompactFock.SignedPrefix
open FiniteCells QuarticEndpoint.I

def angular (A : ℚ) (R : Interval) := min 1 (2*(1+A)*R.hi)
def imaginary (A : ℚ) (X R : Interval) := angular A R + 29/50 - (4/5)/X.hi
def phase (A : ℚ) (R T : Interval) : ℚ :=
  let r := mul R T
  let t2 := sq T
  max (add r (mul (pt (-508/1000)) t2)).lo
    (add (mul r (sub (pt 1) (mul (pt (2*(1+A))) T))) (mul (pt (492/1000)) t2)).lo -
    T.hi^3/22

def factor (A : ℚ) (X R T : Interval) :=
  let g := phase A R T
  if 0≤g then SmallMassGrid.negExp (X.lo*g) else 1

def node (n j : ℕ) : ℚ := j/n
def time (n j : ℕ) : Interval := ⟨node n j,node n (j+1)⟩
def step (A : ℚ) (X R : Interval) (n j : ℕ) :=
  let T := time n j
  (⌈1000000*((T.hi^2-T.lo^2)/2*X.hi/(1-A*T.hi)*factor A X R T)⌉₊ : ℚ)/1000000

def price (A : ℚ) (X R : Interval) (n j : ℕ) (k : ℚ) :=
  let B := imaginary A X R
  ordinaryCost (1/10) A (X.lo/A^2) (node n j) k X R ⟨-B,B⟩ +
    ∑ i∈Finset.range j, step A X R n i

def Valid (A : ℚ) (X R : Interval) (n j : ℕ) (k : ℚ) : Prop :=
  0<X.lo ∧ 0<R.lo ∧ 0<n ∧ j≤n ∧ 0<k ∧
    A*(1-node n j+k)≤6/25 ∧ ordinaryExponent (1/10) A X.hi (node n j) k<256 ∧
    price A X R n j k<1
instance (A : ℚ) (X R : Interval) (n j : ℕ) (k : ℚ) : Decidable (Valid A X R n j k) := by
  unfold Valid; infer_instance

def Covered (A : ℚ) (X R : Interval) : Prop := ∀ x r : ℝ, X.Contains x → R.Contains r →
  ∃ (S B : Interval) (n j : ℕ) (k : ℚ), S.Contains x ∧ B.Contains r ∧ Valid A S B n j k

theorem single (A : ℚ) (X R : Interval) (n j : ℕ) (k : ℚ) (h : Valid A X R n j k) : Covered A X R :=
  fun _ _ hx hr=> ⟨X,R,n,j,k,hx,hr,h⟩

theorem splitX {A l u : ℚ} {R : Interval} (c : ℚ)
    (h : Covered A ⟨l,c⟩ R) (j : Covered A ⟨c,u⟩ R) : Covered A ⟨l,u⟩ R := by
  intro x r hx hr
  rcases le_total x (c:ℝ) with b|b
  · exact h x r ⟨hx.1,b⟩ hr
  · exact j x r ⟨b,hx.2⟩ hr

theorem splitR {A l u : ℚ} {X : Interval} (c : ℚ)
    (h : Covered A X ⟨l,c⟩) (j : Covered A X ⟨c,u⟩) : Covered A X ⟨l,u⟩ := by
  intro x r hx hr
  rcases le_total r (c:ℝ) with b|b
  · exact h x r hx ⟨hr.1,b⟩
  · exact j x r hx ⟨b,hr.2⟩

end Borcea.CompactFock.SignedPrefix
