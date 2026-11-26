import Borcea.SeventeenTenthsAll

namespace Borcea

/-- Every required degree has a certificate at the threshold. -/
def seventeenTenthsRemainingDegrees : Finset ℕ := ∅

@[simp] theorem seventeenTenthsRemainingDegrees_eq_empty :
    seventeenTenthsRemainingDegrees = ∅ := rfl

theorem seventeenTenthsRemaining_ge_two {n : ℕ} (hn : n ∈ seventeenTenthsRemainingDegrees) :
    2 ≤ n := by
  simp [seventeenTenthsRemainingDegrees] at hn

theorem degreeBound_seventeenTenths_above_remaining {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp : 17/10 ≤ p) : DegreeBound n p :=
  degreeBound_seventeenTenths hn hp

set_option linter.unusedVariables false in
/-- The original finite-register interface, with the membership argument retained. -/
theorem degreeBound_seventeenTenths_of_checked {n : ℕ} (hn : 2 ≤ n)
    (done : n ∉ seventeenTenthsRemainingDegrees) {p : ℝ} (hp : 17/10 ≤ p) : DegreeBound n p :=
  degreeBound_seventeenTenths hn hp

end Borcea
