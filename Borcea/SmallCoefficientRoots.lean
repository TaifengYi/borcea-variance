import Borcea.SmallRootCheck
import Borcea.Sextic1710SignedScore

namespace Borcea.FiniteExclusions.CoefficientRoots
open SignedCoefficient

def get (words k : ℕ) : ℚ := (((words >>> (64*k)) % 2^64:ℕ):ℚ)/2^40

def radicand (m : ℕ) (b : Box) (k : ℕ) : ℚ :=
  b.ah^2*(b.sh-b.rl^2)*((k:ℚ)-1)/((m:ℚ)-1)

def valid (m : ℕ) (b : Box) (words : ℕ) : Prop :=
  rootWitness b.sh (get words 0)=true ∧
  ∀ k ∈ Finset.Ico 2 (m+1), rootWitness (radicand m b k) (get words k)=true

instance (m : ℕ) (b : Box) (words : ℕ) : Decidable (valid m b words) := by
  unfold valid
  infer_instance

def tail (m start words : ℕ) (d : ℚ) : ℚ :=
  ∑ k ∈ Finset.Ico start (m+1), get words k ^ k * betaSum k (m-k) d

theorem tail_eq {m start words : ℕ} {b : Box} (h : valid m b words) (hs : 2≤start) (d : ℚ) :
    tail m start words d =
      ∑ k ∈ Finset.Ico start (m+1), upperRoot (radicand m b k)^k * betaSum k (m-k) d := by
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨a,z⟩ := Finset.mem_Ico.mp hk
  rw [rootWitness_sound (h.2 k (Finset.mem_Ico.mpr ⟨hs.trans a,z⟩))]

def score (m words : ℕ) (b : Box) (M d : ℚ) : ℚ :=
  M*b.rh*(get words 0)^m + d^(m+1) + b.ah*b.rh*tail m 2 words d

theorem score_eq {m words : ℕ} {b : Box} (h : valid m b words) (M d : ℚ) :
    score m words b M d = coefficientScore m b.ah b.rh b.sh M (b.sh-b.rl^2) d := by
  unfold score coefficientScore
  rw [rootWitness_sound h.1,tail_eq h (by decide : 2≤2)] <;> rfl

def signed (m words : ℕ) (b : Box) (M d e : ℚ) : ℚ :=
  M*b.rh*(get words 0)^m + d^(m+1) +
  b.ah^2*m/2*(b.sh-b.rl^2)*error m b d e +
  b.ah*b.rh*tail m 3 words d-b.al^2*kernel m b*quadraticLower m b

theorem signed_eq {m words : ℕ} {b : Box} (h : valid m b words) (M d e : ℚ) :
    signed m words b M d e =
      M*b.rh*(upperRoot b.sh)^m+d^(m+1)+b.ah^2*m/2*(b.sh-b.rl^2)*error m b d e+
      b.ah*b.rh*SignedCoefficient.tail m b d-b.al^2*kernel m b*quadraticLower m b := by
  unfold signed SignedCoefficient.tail
  rw [rootWitness_sound h.1,tail_eq h (by decide : 2≤3)] <;> rfl

/-- Producer for the packed dyadic roots. The checker validates every included root. -/
def proposal (m : ℕ) (b : Box) : ℕ := Id.run do
  let mut out := ⌊upperRoot b.sh*2^40⌋₊
  for k in [2:m+1] do
    out := out + (⌊upperRoot (radicand m b k)*2^40⌋₊ <<< (64*k))
  return out

end Borcea.FiniteExclusions.CoefficientRoots
