import Borcea.EndpointScaledWindow

namespace Borcea.ScaledDrift.Window

def partialSum (f : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range n, ((node (j+1))^2-(node j)^2)/2*f j

def part (f : ℕ → ℚ) (offset length : ℕ) : ℚ :=
  ∑ i ∈ Finset.range length, ((node (offset+i+1))^2-(node (offset+i))^2)/2*f (offset+i)

theorem append_part {f : ℕ → ℚ} {offset length : ℕ} {s t : ℚ}
    (h : partialSum f offset = s) (k : part f offset length = t) :
    partialSum f (offset+length) = s+t := by
  unfold partialSum
  rw [Finset.sum_range_add]
  exact congrArg₂ (·+·) h k

end Borcea.ScaledDrift.Window