import Borcea.Rouche
import Borcea.EndpointExteriorBeta
import Borcea.EndpointExteriorTailMoment

namespace Borcea

/-- A boundary error budget and zero-free principal polynomial give a uniform
positive clearance for every perturbation on the whole disk. -/
theorem one_circle_clearance {f g : ℂ → ℂ} {R ε : ℝ} (hR : 0<R)
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 R))
    (hg : DifferentiableOn ℂ g (Metric.closedBall 0 R))
    (hzero : ∀ v∈Metric.closedBall (0:ℂ) R, g v≠0)
    (hboundary : ∀ v∈Metric.sphere (0:ℂ) R, ‖f v-g v‖+ε < ‖g v‖)
    {u : ℂ} (hu : ‖u‖ ≤ R) : ε < ‖f u‖ := by
  by_contra! hbad
  have h := disk_zero_exclusion (f:=fun v => f v-f u) (g:=g) hR
    (hf.sub (differentiableOn_const _)) hg hzero (fun v hv => by
      have hh := norm_sub_le (f v-g v) (f u)
      rw [show f v-f u-g v = (f v-g v)-f u by ring]
      exact hh.trans_lt ((add_le_add le_rfl hbad).trans_lt (hboundary v hv)))
  exact h u (by simpa using hu) (sub_self _)

/-- The finite one-circle angular test used by the radius-eight and radius-six
certificates. Each boundary row can be bounded separately. -/
theorem endpointBeta_one_circle_clearance {H p : ℕ} (b : Fin H → ℂ) {R X ε : ℝ}
    (hR : 0<R) (hX : 0≤X) (hb : (∑ j, ‖b j‖)/(H:ℝ) ≤ X)
    (hzero : ∀ v : ℂ, ‖v‖≤R → endpointBetaRow H p 0 v ≠ 0)
    (hboundary : ∀ v : ℂ, ‖v‖=R →
      (∑ j ∈ Finset.range H,X^(j+1)*‖endpointBetaRow H p (j+1) v‖)+ε < ‖endpointBetaRow H p 0 v‖)
    {u : ℂ} (hu : ‖u‖≤R) :
    ε < ‖∑ l ∈ Finset.range (H+1), betaSymmetric b l/(H.choose l:ℂ)*endpointBetaRow H p l u‖ := by
  let c (l : ℕ) := betaSymmetric b l/(H.choose l:ℂ)
  let f (v : ℂ) := ∑ l ∈ Finset.range (H+1), c l*endpointBetaRow H p l v
  have hrow (l : ℕ) : Differentiable ℂ (endpointBetaRow H p l) := by
    unfold endpointBetaRow
    fun_prop
  have hf : Differentiable ℂ f := by
    unfold f
    fun_prop
  have hc0 : c 0=1 := by simp [c,betaSymmetric]
  apply one_circle_clearance (f:=f) (g:=endpointBetaRow H p 0) hR hf.differentiableOn (hrow 0).differentiableOn
    (fun v hv => hzero v (by simpa using hv)) _ hu
  intro v hv
  apply lt_of_le_of_lt _ (hboundary v (by simpa using hv))
  apply add_le_add _ le_rfl
  have he : f v-endpointBetaRow H p 0 v = ∑ j∈Finset.range H,c (j+1)*endpointBetaRow H p (j+1) v := by
    dsimp only [f]
    rw [Finset.sum_range_succ',hc0,one_mul]; ring
  rw [he]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  dsimp [c]
  rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast Nat.choose_pos (show j+1≤H by simpa using hj)),mul_comm]
  apply (beta_coefficient_abs b (j+1)).trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb _) (Nat.cast_nonneg _)

/-- When the tabulated coefficients vary across a parameter box, a single
zero-free reference polynomial can certify every actual principal row in the box. -/
theorem endpointBeta_reference_circle_clearance {H p : ℕ} (b : Fin H → ℂ) {R X ε : ℝ}
    (hR : 0<R) (hX : 0≤X) (hε : 0≤ε) (hb : (∑ j, ‖b j‖)/(H:ℝ) ≤ X)
    (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (Metric.closedBall 0 R))
    (hzero : ∀ v : ℂ, ‖v‖≤R → g v ≠ 0)
    (hboundary : ∀ v : ℂ, ‖v‖=R →
      ‖endpointBetaRow H p 0 v-g v‖+(∑ j ∈ Finset.range H,X^(j+1)*‖endpointBetaRow H p (j+1) v‖)+ε < ‖g v‖)
    {u : ℂ} (hu : ‖u‖≤R) :
    ε < ‖∑ l ∈ Finset.range (H+1), betaSymmetric b l/(H.choose l:ℂ)*endpointBetaRow H p l u‖ := by
  have hg0 : ∀ v∈Metric.closedBall (0:ℂ) R, g v≠0 := fun v hv => hzero v (by simpa using hv)
  have hnonneg (v : ℂ) : 0≤∑ j ∈ Finset.range H,X^(j+1)*‖endpointBetaRow H p (j+1) v‖ :=
    Finset.sum_nonneg (fun j _ => by positivity)
  have hrow : Differentiable ℂ (endpointBetaRow H p 0) := by unfold endpointBetaRow; fun_prop
  have hfree := disk_zero_exclusion hR hrow.differentiableOn hg hg0 (fun v hv => by
    linarith only [hboundary v (by simpa using hv),hnonneg v,hε])
  apply endpointBeta_one_circle_clearance b hR hX hb (fun v hv => hfree v (by simpa using hv)) _ hu
  intro v hv
  have ht := norm_sub_le (endpointBetaRow H p 0 v) (endpointBetaRow H p 0 v-g v)
  rw [sub_sub_cancel] at ht
  linarith only [ht,hboundary v hv]


end Borcea