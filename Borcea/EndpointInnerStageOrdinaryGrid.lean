import Borcea.EndpointInnerSignedPrefixPrice
import Borcea.EndpointBridgeFockTerminal

namespace Borcea.InnerSignedAnnulus
open BorceaVariance FiniteCells InnerRatioGrid High CompactFock

def imagUpper (b : Row) : ℚ :=
  min 1 (2*(1+b.radius.hi)*b.ratio.hi) +
    (if b.radius.hi≤3/25 then 14/25-(19/10)/b.mass.hi else 289/500-(4/5)/b.mass.hi)

def massRow (b : Row) (S : ℚ) : Row :=
  ⟨b.radius,b.ratio,⟨S*b.mass.lo,b.mass.hi⟩⟩

def lowerDegree (b : Row) (m₀ : ℚ) := max (m₀+1) (1+b.mass.lo/b.radius.hi^2)

def ordinaryTerminal (b : Row) (S m₀ t k : ℚ) :=
  ordinaryCost b.radius.lo b.radius.hi (lowerDegree b m₀) t k b.mass
    ⟨S*b.ratio.lo,b.ratio.hi⟩ ⟨-imagUpper b,imagUpper b⟩

structure OrdinaryTrial where
  nodes : ℕ
  last : ℕ
  disk : ℚ

def ordinaryGood (b : Row) (S L m₀ : ℚ) (c : OrdinaryTrial) : Prop :=
  0<c.nodes ∧ c.last≤c.nodes ∧ 0<c.disk ∧
  b.radius.hi*(1-node c.nodes c.last+c.disk)≤6/25 ∧
  ordinaryExponent b.radius.lo b.radius.hi b.mass.hi (node c.nodes c.last) c.disk<256 ∧
  ordinaryTerminal b S m₀ (node c.nodes c.last) c.disk+
    (prefixAmount (massRow b S) S L c.nodes c.last:ℚ)/1000000<1

instance (b : Row) (S L m₀ : ℚ) (c : OrdinaryTrial) : Decidable (ordinaryGood b S L m₀ c) := by
  unfold ordinaryGood;infer_instance

end Borcea.InnerSignedAnnulus

