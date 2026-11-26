import Borcea.Definitions

namespace Borcea

/-- The polynomial bound at every degree above a given exponent threshold. -/
def ExponentRangeFrom (p₀ : ℝ) : Prop :=
  ∀ (n : ℕ) (p : ℝ), 2 ≤ n → p₀ ≤ p → DegreeBound n p

def SeventeenTenthsRange : Prop := ExponentRangeFrom (17/10)

end Borcea
