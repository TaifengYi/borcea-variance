import Borcea.EndpointPositiveReduction
import Borcea.EndpointMiddlePositive5000
import Borcea.EndpointMiddleLowAdjoint5000
import Borcea.EndpointMiddlePositive10000
import Borcea.EndpointBridgeMiddle10000
import Borcea.EndpointBridgeHigh10000
import Borcea.EndpointOuterWindowComplete
import Borcea.EndpointTenthFockComplete
import Borcea.EndpointMiddleModerate100000
import Borcea.EndpointCompactDegree150
import Borcea.EndpointCompactLocalTail
import Borcea.EndpointCompactRatioDegree
import Borcea.EndpointExteriorRefinedComplete
import Borcea.EndpointLowSignedCertificates
import Borcea.EndpointOuterLowDrift
import Borcea.EndpointTenthComplete
import Borcea.EndpointTenthHundredThousand
import Borcea.EndpointUniformFiftyThousand
import Borcea.Variance

namespace Borcea
open BorceaVariance

/-- The small disk, the exterior, and both reciprocal-drift cases on the compact
annulus exhaust a normalized failure at the endpoint. -/
theorem endpoint_degreeBound_from6001 {m : ℕ} (hm : 6000 ≤ m)
    {p : ℝ} (hp : 1 ≤ p) : DegreeBound (m+1) p := by
  intro z i
  by_contra bad
  obtain ⟨y,a,v⟩ := normalize_endpoint_violation (by omega : 149 ≤ m+1) hp z i bad
  have hcard : (rootPoly y).derivative.roots.card = m := by
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots,Polynomial.natDegree_derivative]
    simp [rootPoly]
  have enum := BorceaVariance.multiset_fin_enumeration (rootPoly y).derivative.roots
  rw [hcard] at enum
  obtain ⟨ζ,hζ⟩ := enum
  obtain ⟨lo,hi⟩ := v.positive_window_from6001 hm ζ hζ
  exact v.compact_moderate_hundredth_5000 (by omega) ζ hζ (v.tenth_radius_gt_from300 (by omega) ζ hζ).le
    (v.radius_lt_six_4000 (by omega)).le lo.le (by linarith only [hi])

/-- The small disk, the exterior, and both reciprocal-drift cases on the compact
annulus exhaust a normalized failure at the endpoint. -/
theorem endpoint_degreeBound_from10001 {m : ℕ} (hm : 10000 ≤ m)
    {p : ℝ} (hp : 1 ≤ p) : DegreeBound (m+1) p :=
  endpoint_degreeBound_from6001 (by omega) hp

theorem endpoint_degreeBound_from15001 {m : ℕ} (hm : 15000 ≤ m)
    {p : ℝ} (hp : 1 ≤ p) : DegreeBound (m+1) p :=
  endpoint_degreeBound_from10001 (by omega) hp

theorem endpoint_degreeBound_from30001 {m : ℕ} (hm : 30000 ≤ m)
    {p : ℝ} (hp : 1 ≤ p) : DegreeBound (m+1) p :=
  endpoint_degreeBound_from15001 (by omega) hp

theorem endpoint_degreeBound_from75001 {m : ℕ} (hm : 75000 ≤ m)
    {p : ℝ} (hp : 1 ≤ p) : DegreeBound (m+1) p :=
  endpoint_degreeBound_from30001 (by omega) hp

theorem endpoint_degreeBound_from90001 {m : ℕ} (hm : 90000 ≤ m)
    {p : ℝ} (hp : 1 ≤ p) : DegreeBound (m+1) p :=
  endpoint_degreeBound_from75001 (by omega) hp

theorem endpoint_degreeBound_from100001 {m : ℕ} (hm : 100000 ≤ m)
    {p : ℝ} (hp : 1 ≤ p) : DegreeBound (m+1) p :=
  endpoint_degreeBound_from90001 (by omega) hp

theorem endpoint_degreeBound_from150001 {m : ℕ} (hm : 150000 ≤ m)
    {p : ℝ} (hp : 1 ≤ p) : DegreeBound (m+1) p :=
  endpoint_degreeBound_from100001 (by omega) hp

theorem endpoint_degreeBound_effective {m : ℕ} (hm : 1000000 ≤ m)
    {p : ℝ} (hp : 1 ≤ p) : DegreeBound (m+1) p :=
  endpoint_degreeBound_from150001 (by omega) hp

end Borcea
