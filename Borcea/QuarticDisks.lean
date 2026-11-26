import Borcea.Rouche

/-! Cubic root witnesses for the quartic normalized family. Each witness is
the center and radius of a disk, together with a dominant Taylor coefficient. -/

namespace Borcea.QuarticEndpoint

open Metric

/-- Taylor's formula on the disk gives a zero whenever one positive-degree
term dominates the sum of the other three terms on its boundary. -/
theorem cubic_taylor_disk (K H w : ℂ) (r : ℝ) (hr : 0 < r)
    (h : let e₀ := ‖w^3-K*w-H‖
         let e₁ := ‖3*w^2-K‖*r
         let e₂ := 3*‖w‖*r^2
         let e₃ := r^3
         e₀+e₂+e₃ ≤ e₁ ∨ e₀+e₁+e₃ ≤ e₂ ∨ e₀+e₁+e₂ ≤ e₃) :
    ∃ v : ℂ, ‖v-w‖ ≤ r ∧ v^3-K*v-H = 0 := by
  let f (z : ℂ) := z^3-K*z-H
  let e := w^3-K*w-H
  let L (z : ℂ) := (3*w^2-K)*(z-w)
  let Q (z : ℂ) := 3*w*(z-w)^2
  let C (z : ℂ) := (z-w)^3
  have he (z : ℂ) : f z = e+L z+Q z+C z := by dsimp [f,e,L,Q,C]; ring
  have hd : DifferentiableOn ℂ f (closedBall w r) := by dsimp [f]; fun_prop
  have hmain (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (closedBall w r)) (hg0 : g w=0)
      (hb : ∀ z ∈ sphere w r, ‖f z - g z‖ ≤ ‖g z‖) :
      ∃ v : ℂ, ‖v-w‖ ≤ r ∧ v^3-K*v-H=0 := by
    obtain ⟨v,hv,hf⟩ := disk_zero_inclusion hr hd hg hb (mem_closedBall_self hr.le) hg0
    exact ⟨v,by simpa only [mem_closedBall,dist_eq_norm] using hv,hf⟩
  have hbound (z : ℂ) (hz : z ∈ sphere w r) :
      ‖L z‖ = ‖3*w^2-K‖*r ∧ ‖Q z‖ = 3*‖w‖*r^2 ∧ ‖C z‖ = r^3 := by
    have heq : ‖z-w‖ = r := by simpa only [mem_sphere,dist_eq_norm] using hz
    simp [L,Q,C,norm_pow,heq]
  have hnorm (a b c : ℂ) : ‖a+b+c‖ ≤ ‖a‖+‖b‖+‖c‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  rcases h with h | h | h
  · apply hmain L (by dsimp [L]; fun_prop) (by simp [L])
    intro z hz
    obtain ⟨hl,hq,hc⟩ := hbound z hz
    rw [he,show e+L z+Q z+C z-L z=e+Q z+C z by ring,hl]
    exact (hnorm _ _ _).trans (by rwa [hq,hc])
  · apply hmain Q (by dsimp [Q]; fun_prop) (by simp [Q])
    intro z hz
    obtain ⟨hl,hq,hc⟩ := hbound z hz
    rw [he,show e+L z+Q z+C z-Q z=e+L z+C z by ring,hq]
    exact (hnorm _ _ _).trans (by rwa [hl,hc])
  · apply hmain C (by dsimp [C]; fun_prop) (by simp [C])
    intro z hz
    obtain ⟨hl,hq,hc⟩ := hbound z hz
    rw [he,show e+L z+Q z+C z-C z=e+L z+Q z by ring,hc]
    exact (hnorm _ _ _).trans (by rwa [hl,hq])

/-- Root inclusion in the original target disk for a certified subdisk. -/
theorem cubic_target_of_disk (K H α w : ℂ) (r T : ℝ) (hr : 0 < r)
    (hc : (‖α-w‖+r)^2 ≤ T)
    (h : let e₀ := ‖w^3-K*w-H‖
         let e₁ := ‖3*w^2-K‖*r
         let e₂ := 3*‖w‖*r^2
         let e₃ := r^3
         e₀+e₂+e₃ ≤ e₁ ∨ e₀+e₁+e₃ ≤ e₂ ∨ e₀+e₁+e₂ ≤ e₃) :
    ∃ v : ℂ, v^3-K*v-H=0 ∧ ‖α-v‖^2 ≤ T := by
  obtain ⟨v,hv,he⟩ := cubic_taylor_disk K H w r hr h
  have hdist := norm_sub_le_norm_sub_add_norm_sub α w v
  rw [norm_sub_rev w v] at hdist
  exact ⟨v,he,(pow_le_pow_left₀ (norm_nonneg _) (hdist.trans (add_le_add_right hv _)) 2).trans hc⟩

end Borcea.QuarticEndpoint
