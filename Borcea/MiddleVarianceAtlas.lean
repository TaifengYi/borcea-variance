import Borcea.SeventeenFineAtlas

namespace Borcea.FiniteExclusions.SharpLog
open BorceaVariance CentroidCover

/-- Intersect the physical variance bound of a singleton band with a
degree-specific bound on the centered quadratic moment. -/
def tightenBand (m : ℕ) (cap : ℚ) (t : Band) : Band :=
  if t.lo = m ∧ t.hi = m then
    {t with variance := min t.variance (((m:ℚ)-1)/m*cap)}
  else t

theorem normalized_tightenBand (check : Checker) (rule : Normalized check)
    (m : ℕ) (cap : ℚ)
    (caps : ∀ z : Fin (m+1) → ℂ, (∑ j,z j)=0 → variance (17/10) z<1 →
      (∑ j, ‖z j‖^2)/((m+1:ℕ):ℝ) ≤ (cap:ℝ)) :
    Normalized (fun P t => check P (tightenBand m cap t)) := by
  intro P t tr rad accepted k hL hk hH hlog z i a ha hmax hi c hz cost hf U hU hUV hP
  change check P (tightenBand m cap t) tr _ = true at accepted
  by_cases h : t.lo=m ∧ t.hi=m
  · have eq : k=m := by omega
    subst k
    have h1 : (1:ℝ)≤m := by exact_mod_cast (show 1≤m by omega)
    have hp : (0:ℝ)<(m+1:ℕ) := by positivity
    have hv : variance (17/10) z<1 := by
      apply (ciInf_le (f:=fun d : ℂ => ((∑j,dist (z j) d^(17/10:ℝ))/((m+1:ℕ):ℝ))^((17/10:ℝ)⁻¹))
        ⟨0,by rintro _ ⟨d,rfl⟩; positivity⟩ c).trans_lt
      exact Real.rpow_lt_one (by positivity) ((div_lt_one hp).2 cost) (by norm_num)
    rw [tightenBand,if_pos h] at accepted
    apply rule _ tr rad accepted hL hk hH hlog z i a ha hmax hi c hz cost hf
      (min U (cap:ℝ)) (le_min hU (caps z hz hv)) _ hP
    change _ ≤ ((min t.variance (((m:ℚ)-1)/m*cap):ℚ):ℝ)
    have hr : (((m+1:ℕ):ℝ)-2)/(((m+1:ℕ):ℝ)-1) = ((m:ℝ)-1)/m := by
      push_cast
      ring_nf
    rw [hr] at hUV ⊢
    push_cast
    have hpos : 0≤((m:ℝ)-1)/m := div_nonneg (sub_nonneg.mpr h1) (Nat.cast_nonneg _)
    exact le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _) hpos).trans hUV)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hpos)
  · rw [tightenBand,if_neg h] at accepted
    exact rule t tr rad accepted hL hk hH hlog z i a ha hmax hi c hz cost hf U hU hUV hP

end Borcea.FiniteExclusions.SharpLog
