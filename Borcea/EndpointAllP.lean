import Borcea.EndpointEffective
import Borcea.EndpointDegree300

namespace Borcea

/-- Explicit degree threshold for the formalized first-variance bound. -/
def endpointDegreeCutoff : ℕ := 300

/-- Every marked zero satisfies the variance bound for all real p ≥ 1 once
the degree reaches the explicit endpoint cutoff. -/
theorem degreeBound_endpoint_from_cutoff {n : ℕ} (hn : endpointDegreeCutoff ≤ n)
    {p : ℝ} (hp : 1 ≤ p) : DegreeBound n p := by
  have he : 0 < endpointDegreeCutoff := by norm_num [endpointDegreeCutoff]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (he.trans_le hn))
  apply endpoint_degreeBound_from300 _ hp
  unfold endpointDegreeCutoff at hn
  omega

/-- The polynomial statement in the empirical p-variance, with all roots
counted with multiplicity and the infimum taken over all complex centers. -/
theorem polynomial_endpoint_from_cutoff {p : ℝ} (hp : 1 ≤ p) {P : Polynomial ℂ}
    (hn : endpointDegreeCutoff ≤ P.natDegree) {a : ℂ} (ha : P.IsRoot a) :
    ∃ w : ℂ, P.derivative.IsRoot w ∧ dist a w ≤ ⨅ c : ℂ,
      ((P.roots.map (fun b => dist b c ^ p)).sum / (P.natDegree : ℝ)) ^ p⁻¹ := by
  have he : 0 < endpointDegreeCutoff := by norm_num [endpointDegreeCutoff]
  have hP : P ≠ 0 := by
    intro hz
    simp [hz] at hn
    omega
  exact DegreeBound.polynomial (zero_lt_one.trans_le hp) hP (degreeBound_endpoint_from_cutoff hn hp) ha

/-- Theorem 2. Every zero of a complex polynomial of degree at least 300 has a
critical point within the empirical p-variance of its zeros for every real p ≥ 1. -/
theorem polynomial_endpoint_from300 {p : ℝ} (hp : 1 ≤ p) {P : Polynomial ℂ}
    (hn : 300 ≤ P.natDegree) {a : ℂ} (ha : P.IsRoot a) :
    ∃ w : ℂ, P.derivative.IsRoot w ∧ dist a w ≤ ⨅ c : ℂ,
      ((P.roots.map (fun b => dist b c ^ p)).sum / (P.natDegree : ℝ)) ^ p⁻¹ :=
  polynomial_endpoint_from_cutoff hp hn ha

end Borcea
