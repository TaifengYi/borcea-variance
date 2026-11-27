import Borcea.EndpointCompactWideMoments

namespace Borcea
open BorceaVariance

/-- The narrow inner annulus uses triangle slack; the ordinary reciprocal
second moment bound suffices beyond radius 0.13. -/
theorem EndpointViolation.hundredth_mark_times_second_moment {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 1/10≤a) (ha6 : a≤6) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hd : (mean (reciprocalFamily a ζ)).re≤1/100) :
    997/10000≤a*secondMoment (reciprocalFamily a ζ) := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hW := sum_sq_eq_card_mul_secondMoment hm q
  change (∑j,‖q j‖^2)=(m:ℝ)*s at hW
  have hs : 0≤s := QuadraticTangZhang.secondMoment_nonneg q
  by_cases hl : a≤13/100
  · have h := v.compact_slack_floor hm ζ hζ (d:=1/100) (c:=1997/2000) (K:=1/(1997/2000)^2)
      (by norm_num) (by norm_num) (by linarith only [hl]) (by norm_num) (by linarith only [hl]) (by norm_num) hd
    change (m:ℝ)≤(1/(1997/2000)^2)*(∑j,‖q j‖^2) at h
    rw [hW] at h
    have hfloor : (1997/2000:ℝ)^2≤s := by
      apply (mul_le_mul_iff_right₀ hmR).mp
      nlinarith only [h]
    change 997/10000≤a*s
    nlinarith only [mul_le_mul ha hfloor (sq_nonneg _) v.radius_pos.le]
  · have hf := (v.gaussian_reciprocal_moments hm ζ hζ).2.1
    change (m:ℝ)≤(1+a)^2*(∑j,‖q j‖^2) at hf
    rw [hW] at hf
    have hmass : 1≤(1+a)^2*s := by
      apply (mul_le_mul_iff_right₀ hmR).mp
      nlinarith only [hf]
    have hshape : (1+a)^2≤10*a := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hl)) (sub_nonneg.mpr ha6),le_of_not_ge hl]
    change 997/10000≤a*s
    nlinarith only [hmass,mul_le_mul_of_nonneg_right hshape hs]

/-- Compact-annulus statistics in the one-hundredth real-drift branch. -/
theorem EndpointViolation.hundredth_compact_moments {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 1/10≤a) (ha6 : a≤6) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hd : (mean (reciprocalFamily a ζ)).re≤1/100) :
    let q := reciprocalFamily a ζ
    let W := ∑j,‖q j‖^2
    (∑j,(q j).im^2)≤(23/100)*W ∧ ‖∑j,q j‖≤(1/2)*W ∧ (m:ℝ)≤(17/2)*W ∧
      997/10000≤a*secondMoment q := by
  obtain ⟨hJ,hM,hmW⟩ := v.compact_hundredth_moments hm ha ha6 ζ hζ hd
  exact ⟨hJ,hM,hmW,v.hundredth_mark_times_second_moment hm ha ha6 ζ hζ hd⟩

end Borcea

