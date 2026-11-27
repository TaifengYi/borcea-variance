import Borcea.EndpointArchiveCutoffCommon
import Borcea.EndpointExteriorDriftBands300

namespace Borcea.ArchiveSymbol

theorem sharp_caps_thirteen {n : ℕ} (hn : 300≤n) {z : Fin n→ℂ} {i : Fin n} {a : ℝ}
    (V : EndpointViolation z i a) (ha : 13≤a) (hu : ((n:ℝ)-1)/a<350) :
    let M := ((rootPoly z).derivative.roots.map (fun q=>(((a:ℂ)-q)⁻¹).re)).sum
    ((n:ℝ)/a≤21 → M≤13) ∧ M≤15 ∧ (61≤(n:ℝ)/a → M≤12) ∧ (151≤(n:ℝ)/a → M≤10) := by
  intro M
  let k := ((n:ℝ)-1)/a
  have he : k=(n:ℝ)/a-1/a := by dsimp [k]; ring
  have hy : 1/a≤1/4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hy0 : 0≤1/a := by positivity [V.radius_pos]
  have hk : 47/4≤k := by linarith only [V.exterior_ratio_gt_twelve_300 hn,he,hy]
  obtain ⟨p,q,r,s⟩ := V.exterior_drift_lt_certified_bands hn (by linarith) (Or.inr ⟨ha,hk⟩) hu.le
  change k≤21 → M<13 at p
  change 21≤k → k≤60 → M<15 at q
  change 60≤k → k≤150 → M<12 at r
  change 150≤k → M<10 at s
  have ha1 (h : 151≤(n:ℝ)/a) : 150≤k := by linarith only [he,hy,h]
  have ha2 (h : 61≤(n:ℝ)/a) : 60≤k := by linarith only [he,hy,h]
  refine ⟨fun h=>(p (by linarith only [he,h,hy0])).le,?_,?_,fun h=>(s (ha1 h)).le⟩
  · by_cases h1 : k≤21
    · linarith only [p h1]
    by_cases h2 : k≤60
    · exact (q (by linarith) h2).le
    by_cases h3 : k≤150
    · linarith only [r (le_of_not_ge h2) h3]
    linarith only [s (le_of_not_ge h3)]
  · intro h
    by_cases h1 : k≤150
    · exact (r (ha2 h) h1).le
    linarith only [s (le_of_not_ge h1)]

end Borcea.ArchiveSymbol
