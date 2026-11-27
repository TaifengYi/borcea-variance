import Borcea.Angular149
import Borcea.AngularCovariance
import Borcea.AngularDisk
import Borcea.CenteredCoefficients
import Borcea.ConditionalCap
import Borcea.CompressionObstruction
import Borcea.Cocircular
import Borcea.CriticalBudget
import Borcea.CriticalMass
import Borcea.Counterexample
import Borcea.Cubic
import Borcea.EndpointAllP
import Borcea.EndpointReduction
import Borcea.ExponentRange
import Borcea.Exterior
import Borcea.ExteriorBulk
import Borcea.ExteriorIntegral
import Borcea.ExteriorPair
import Borcea.ExteriorPositive
import Borcea.FiniteBeta
import Borcea.FiniteCells148Count
import Borcea.FiniteExterior
import Borcea.FiniteProduct
import Borcea.FiniteRadial
import Borcea.FiveThirdsCritical
import Borcea.GaussianProduct
import Borcea.Integral
import Borcea.Minimizer
import Borcea.PairDisk
import Borcea.ProjectedLog
import Borcea.QuadraticClearance
import Borcea.QuadraticNormalization
import Borcea.Quartic
import Borcea.QuarticScalarData.Complete
import Borcea.Radial149
import Borcea.ReciprocalTrace
import Borcea.Reflection
import Borcea.Scalar149
import Borcea.Separation
import Borcea.SeparationError
import Borcea.SeventeenTenthsFinite
import Borcea.SeventeenTenthsAll
import Borcea.SeventeenTenthsChecked
import Borcea.SchurDisk
import Borcea.SignedBeta
import Borcea.SmallDegreeClosureFive
import Borcea.SmallDegreeClosureSix
import Borcea.ThreeSites
import Borcea.UniformScalar
import Borcea.VarianceCap

namespace Borcea

/-- Alternative all-degree threshold from the five-thirds source register. -/
def FiveThirdsRange : Prop :=
  ∀ (n : ℕ) (p : ℝ), 2 ≤ n → (5 : ℝ) / 3 ≤ p → DegreeBound n p

theorem fiveThirds_of_upperRange (h : AllDegreeUpperRange) : FiveThirdsRange :=
  fun n p hn hp => h n p hn ((by norm_num : (33/20:ℝ) ≤ 5/3).trans hp)

/-- The endpoint starting at a chosen degree. The supplied large-degree
continuation has separate joins at degrees 149, 170 and 180. -/
def EndpointRangeFrom (N : ℕ) : Prop :=
  ∀ (n : ℕ) (p : ℝ), N ≤ n → 1 ≤ p → DegreeBound n p

/-- All real exponents from one onward, uniformly in the polynomial and marked root. -/
theorem endpointRangeFrom_cutoff : EndpointRangeFrom endpointDegreeCutoff :=
  fun _ _ hn hp => degreeBound_endpoint_from_cutoff hn hp

theorem degreeBound_four_seventeenTenths {p : ℝ} (hp : 17/10 ≤ p) : DegreeBound 4 p :=
  LowDegreeCover.QuarticScalar.degree_four hp

/-- The finite reduction remains available with its now-empty set of degrees. -/
theorem seventeenTenthsRange_iff_remainingDegrees :
    SeventeenTenthsRange ↔ ∀ n ∈ seventeenTenthsRemainingDegrees, DegreeBound n (17/10) := by
  constructor
  · intro h n hn
    exact h n _ (seventeenTenthsRemaining_ge_two hn) le_rfl
  · intro h n p hn hp
    by_cases pending : n ∈ seventeenTenthsRemainingDegrees
    · exact (h n pending).mono (by norm_num) hp
    · exact degreeBound_seventeenTenths_of_checked hn pending hp

/-- Power-mean monotonicity leaves just one exponent on each side of the
degree cutoff. Degrees two and three have unconditional endpoint proofs. -/
theorem ranges_from_iff_remaining (N : ℕ) (p₀ : ℝ) (h₀ : 1 ≤ p₀) :
    ExponentRangeFrom p₀ ∧ EndpointRangeFrom N ↔
      (∀ n : ℕ, 4 ≤ n → n < N → DegreeBound n p₀) ∧
        (∀ n : ℕ, N ≤ n → DegreeBound n 1) := by
  constructor
  · rintro ⟨hf,hl⟩
    exact ⟨fun n hn _ => hf n _ (by omega) le_rfl,fun n hn => hl n _ hn le_rfl⟩
  · rintro ⟨hf,hl⟩
    refine ⟨?_,fun n _ hn hp => (hl n hn).mono zero_lt_one hp⟩
    intro n p hn hp
    by_cases hlarge : N ≤ n
    · exact (hl n hlarge).mono zero_lt_one (h₀.trans hp)
    by_cases hsmall : 4 ≤ n
    · exact (hf n hsmall (by omega)).mono (zero_lt_one.trans_le h₀) hp
    have h1 : (1:ℝ) ≤ p := h₀.trans hp
    rcases (show n=2 ∨ n=3 by omega) with rfl | rfl
    · exact degreeBound_two_endpoint.mono zero_lt_one h1
    · exact degreeBound_three_endpoint.mono zero_lt_one h1

theorem fiveThirds_ranges_iff_remaining (N : ℕ) :
    FiveThirdsRange ∧ EndpointRangeFrom N ↔
      (∀ n : ℕ, 4 ≤ n → n < N → DegreeBound n (5/3)) ∧
        (∀ n : ℕ, N ≤ n → DegreeBound n 1) :=
  ranges_from_iff_remaining N (5/3) (by norm_num)

theorem seventeenTenths_ranges_iff_remaining :
    SeventeenTenthsRange ∧ EndpointRangeFrom 180 ↔
      (∀ n : ℕ, 4 ≤ n → n < 180 → DegreeBound n (17/10)) ∧
        (∀ n : ℕ, 180 ≤ n → DegreeBound n 1) :=
  ranges_from_iff_remaining 180 (17/10) (by norm_num)

/-- The two ranges share the large-degree endpoint. Once this endpoint is
proved, only degrees four through 148 require an additional fixed-exponent
proof. Degrees two and three are discharged in this equivalence. -/
theorem ranges_iff_remaining :
    AllDegreeUpperRange ∧ LargeDegreeRange ↔
      (∀ n : ℕ, 4 ≤ n → n < 149 → DegreeBound n (33/20)) ∧ LargeDegreeEndpoint := by
  constructor
  · rintro ⟨hu, hl⟩
    exact ⟨fun n hn _ => hu n _ (by omega) le_rfl, largeDegreeRange_iff_endpoint.mp hl⟩
  · rintro ⟨hfinite, he⟩
    refine ⟨allDegreeUpperRange_iff.mpr ?_, largeDegreeRange_iff_endpoint.mpr he⟩
    intro n hn
    by_cases h : 149 ≤ n
    · exact (he n h).mono (by norm_num) (by norm_num)
    by_cases h4 : 4 ≤ n
    · exact hfinite n h4 (by omega)
    rcases (show n=2 ∨ n=3 by omega) with rfl | rfl
    · exact degreeBound_two_endpoint.mono (by norm_num) (by norm_num)
    · exact degreeBound_three_endpoint.mono (by norm_num) (by norm_num)

end Borcea
