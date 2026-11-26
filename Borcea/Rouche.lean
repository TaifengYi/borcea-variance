import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Disk zero-inclusion and zero-exclusion forms of Rouché's theorem. -/

namespace Borcea

open Metric

/-- The zero-exclusion implication of Rouché's theorem on a closed disk.
The maximum modulus principle is applied to the relative difference. -/
theorem disk_zero_exclusion {f g : ℂ → ℂ} {a : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall a R)) (hg : DifferentiableOn ℂ g (closedBall a R))
    (hg0 : ∀ z ∈ closedBall a R, g z ≠ 0)
    (hfg : ∀ z ∈ sphere a R, ‖f z-g z‖ < ‖g z‖) :
    ∀ z ∈ closedBall a R, f z ≠ 0 := by
  let d (z : ℂ) := (f z-g z)/g z
  have hd : DifferentiableOn ℂ d (closedBall a R) := (hf.sub hg).div hg hg0
  obtain ⟨v,hv,hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball
    ⟨a, mem_ball_self hR⟩ (hd.diffContOnCl_ball Set.Subset.rfl)
  rw [frontier_ball a hR.ne'] at hv
  rw [closure_ball a hR.ne'] at hmax
  have hgv := hg0 v (sphere_subset_closedBall hv)
  have hvbound : ‖d v‖ < 1 := by
    dsimp only [d]
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hgv)]
    exact hfg v hv
  intro z hz hzero
  have hi := (hmax hz).trans_lt hvbound
  simp [d, hzero, hg0 z hz] at hi

/-- The existence implication on a closed disk allows a weak boundary
comparison. If f were zero-free, Re(g/f) would be at least 1/2 on the
boundary and hence everywhere in the disk, including at the zero of g. -/
theorem disk_zero_inclusion {f g : ℂ → ℂ} {a : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall a R)) (hg : DifferentiableOn ℂ g (closedBall a R))
    (hfg : ∀ z ∈ sphere a R, ‖f z-g z‖ ≤ ‖g z‖)
    {w : ℂ} (hw : w ∈ closedBall a R) (hgw : g w = 0) :
    ∃ z ∈ closedBall a R, f z=0 := by
  by_contra! hzero
  let F (z : ℂ) := Complex.exp ((1/2:ℂ)-g z/f z)
  have hd : DifferentiableOn ℂ F (closedBall a R) :=
    Complex.differentiable_exp.comp_differentiableOn ((differentiableOn_const (1/2:ℂ)).sub (hg.div hf hzero))
  have hbound (v : ℂ) (hv : v ∈ frontier (ball a R)) : ‖F v‖ ≤ 1 := by
    rw [frontier_ball a hR.ne'] at hv
    have hfv := hzero v (sphere_subset_closedBall hv)
    let t := g v/f v
    have hh : ‖1-t‖ ≤ ‖t‖ := by
      have h' := div_le_div_of_nonneg_right (hfg v hv) (norm_nonneg (f v))
      rwa [← norm_div, ← norm_div, sub_div, div_self hfv] at h'
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hh 2
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub] at hsq
    simp only [Complex.normSq_one,one_mul,Complex.conj_re] at hsq
    dsimp only [F]
    rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.sub_re]
    change (1/2:ℂ).re-t.re ≤ 0
    norm_num
    linarith
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hd.diffContOnCl_ball Set.Subset.rfl) hbound (by rwa [closure_ball a hR.ne'] : w ∈ closure (ball a R))
  norm_num [F,hgw,Complex.norm_exp] at h

end Borcea
