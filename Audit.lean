import Borcea
import Lean.Util.CollectAxioms

open Lean Elab Command

example : ∀ (n : ℕ) (p : ℝ), 2 ≤ n → (17 : ℝ) / 10 ≤ p → Borcea.DegreeBound n p :=
  Borcea.seventeenTenthsRange

example : Borcea.seventeenTenthsRemainingDegrees = ∅ := rfl

example : Borcea.EndpointRangeFrom Borcea.endpointDegreeCutoff := Borcea.endpointRangeFrom_cutoff

example : Borcea.EndpointRangeFrom 300 := Borcea.endpointRangeFrom_cutoff

#print axioms Borcea.endpointRangeFrom_cutoff
#print axioms Borcea.polynomial_endpoint_from_cutoff
#print axioms Borcea.polynomial_endpoint_from300
#print axioms Borcea.seventeenTenthsRange
#print axioms Borcea.polynomial_seventeenTenths

/-! Check the transitive dependencies of every theorem exported in the project
namespace, including results proved using finite certificates. -/
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut count : Nat := 0
  for (name, ci) in env.constants.toList do
    if (`Borcea).isPrefixOf name then
      if ci.isTheorem then
        for ax in ← collectAxioms name do
          unless allowed.contains ax do
            throwError "{name} depends on {ax}"
        count := count + 1
  if count == 0 then throwError "No Borcea theorems were imported."
  logInfo m!"Checked the axiom dependencies of {count} Borcea theorems."
