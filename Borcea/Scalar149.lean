import Borcea.MedianProduct
import Borcea.Monotonicity
import Borcea.Normalization

namespace Borcea

/-- Degree 149, scalar branch. A mark within 237/1000 times the first mean
radius of a geometric median satisfies the variance bound for every p ≥ 1. -/
theorem degree149_scalar_markedBound (z : Fin 149 → ℂ) (i : Fin 149) (c : ℂ)
    (hm : ∀ d : ℂ, (∑ j, dist (z j) c) ≤ ∑ j, dist (z j) d)
    (hnear : dist (z i) c ≤ (237 / 1000) * ((∑ j, dist (z j) c) / 149))
    {p : ℝ} (hp : 1 ≤ p) : MarkedBound p z i := by
  classical
  apply MarkedBound.mono (p := 1) _ (by norm_num) hp
  let r := (∑ j, dist (z j) c) / 149
  have hr : 0 ≤ r := by dsimp [r]; positivity
  change dist (z i) c ≤ (237 / 1000) * r at hnear
  rcases hr.eq_or_lt with hr0 | hrpos
  · apply markedBound_of_near_median (by norm_num) z i c hm
    change ((149 : ℝ) - 2) * dist (z i) c ≤ 4 * r
    linarith
  · obtain ⟨y, hy, hsum, hmedian, hdist⟩ :=
      normalize_at_mark z i c hrpos (by dsimp [r]; ring) hm
    have hsmall : dist (z i) c / r ≤ 237/1000 := (div_le_iff₀ hrpos).2 hnear
    have hsq := degree149_median_product_normalized y i (div_nonneg dist_nonneg hr)
      hsmall hy (by simpa using hsum) hmedian
    exact markedBound_of_normalized_product (by decide) z y i c hrpos
      (by dsimp [r]; ring) hm hdist (by simpa using hsq.le)

end Borcea
