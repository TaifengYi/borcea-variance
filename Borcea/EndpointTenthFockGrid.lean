import Borcea.EndpointTenthFockCell

namespace Borcea.TenthFockCells
open FiniteCells

structure Cert where
  n : ℕ
  cut : ℕ
  choices : ℕ
  probes : List ℚ
  terminal : ℚ

def node (c : Cert) (i : ℕ) : ℚ := (i:ℚ)/c.n
def panel (c : Cert) (i : ℕ) : Itv := ⟨node c i,node c (i+1)⟩
def index (c : Cert) (i : ℕ) := (c.choices >>> (3*i)) % 8
def selected (c : Cert) (j : ℕ) : ℚ := c.probes[j-1]?.getD 1
def envelope (X J : Itv) (c : Cert) (i : ℕ) :=
  let t := panel c i
  let s := index c i
  if s=0 then gaussian X J t else
    probe X (QuarticEndpoint.I.pt 0) (QuarticEndpoint.I.pt 0) t (selected c s)

def roundup (x : ℚ) : ℚ := (⌈100000000*x⌉₊:ℚ)/100000000
theorem le_roundup (x : ℚ) : x ≤ roundup x := by
  dsimp [roundup]; rw [le_div_iff₀ (by norm_num),mul_comm]; exact Nat.le_ceil _

def step (X J : Itv) (c : Cert) (i : ℕ) :=
  let t := panel c i
  roundup ((t.hi^2-t.lo^2)/2*X.hi/(1-t.hi/10)*envelope X J c i)

def cost (X J : Itv) (c : Cert) :=
  let t := QuarticEndpoint.I.pt (node c c.cut)
  roundup (probe X (realDrift J) (imagDrift X J) t c.terminal) +
    ∑ i ∈ Finset.range c.cut,step X J c i

def Valid (X J : Itv) (c : Cert) : Prop :=
  0<X.lo ∧ X.hi≤200 ∧ 0≤J.lo ∧ 0<c.n ∧ c.cut≤c.n ∧
  0<c.terminal ∧ c.terminal≤7/5 ∧
  c.probes.all (fun k => decide (0<k ∧ k≤7/5)) = true ∧ cost X J c<1
instance (X J : Itv) (c : Cert) : Decidable (Valid X J c) := by unfold Valid; infer_instance

def Covered (X J : Itv) : Prop := ∀ x y : ℝ, X.Contains x → J.Contains y →
  ∃ (A B : Itv) (c : Cert), A.Contains x ∧ B.Contains y ∧ Valid A B c

theorem single (X J : Itv) (c : Cert) (hc : Valid X J c) : Covered X J :=
  fun _ _ hx hy => ⟨X,J,c,hx,hy,hc⟩

theorem splitX {xl xu : ℚ} {J : Itv} (m : ℚ)
    (left : Covered ⟨xl,m⟩ J) (right : Covered ⟨m,xu⟩ J) : Covered ⟨xl,xu⟩ J := by
  intro x y hx hy
  rcases le_total x (m:ℝ) with h|h
  · exact left x y ⟨hx.1,h⟩ hy
  · exact right x y ⟨h,hx.2⟩ hy

theorem splitI {il iu : ℚ} {X : Itv} (m : ℚ)
    (left : Covered X ⟨il,m⟩) (right : Covered X ⟨m,iu⟩) : Covered X ⟨il,iu⟩ := by
  intro x y hx hy
  rcases le_total y (m:ℝ) with h|h
  · exact left x y hx ⟨hy.1,h⟩
  · exact right x y hx ⟨h,hy.2⟩

end Borcea.TenthFockCells
