import Borcea.CriticalFractionalDual
import Borcea.OrdinaryTraceSupport
import Borcea.OrdinaryRays
import Borcea.SharpMarkSeparation

namespace Borcea.FiniteExclusions
open BorceaVariance MomentCertificate

/-- The first ordinary reciprocal trace has a two-real-ray upper support.
The lower bound for the moment cost remains valid throughout the mark interval. -/
theorem ordinary_first_ray_point (z : ℂ) {a A B R C k c L t D : ℝ}
    (hA : A ≤ a) (hB : a ≤ B) (ht : 0 ≤ t) (ht2 : t ≤ 2)
    (hc : 0 ≤ c) (hL : 0 ≤ L) (hD : 0 < D)
    (hlo : D ≤ ‖(a:ℂ)-z‖) (hhi : ‖(a:ℂ)-z‖ ≤ R)
    (ray : ∀ x ∈ Set.Icc D R, ∀ sg : ℝ, sg = 1 ∨ sg = -1 →
      Real.log x-k*(sg/x)+c*(B-sg*x)-L*(rayDistance A B (sg*x))^t ≤ C) :
    Real.log ‖(a:ℂ)-z‖-k*((a:ℂ)-z)⁻¹.re+c*z.re-L*‖z‖^t ≤ C := by
  let x := ‖(a:ℂ)-z‖
  have hx : 0<x := hD.trans_le hlo
  apply OrdinaryRays.support_of_rays ht ht2 hL z (norm_pos_iff.mp hx)
  intro sg hsg
  have hd : rayDistance A B (sg*x) ≤ |sg*x-a| :=
    max_le (abs_nonneg _) (max_le (by linarith [neg_abs_le (sg*x-a)])
      (by linarith [le_abs_self (sg*x-a)]))
  have hp : L*(rayDistance A B (sg*x))^t ≤ L*|sg*x-a|^t :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_max_left _ _) hd ht) hL
  change Real.log x-k*(sg/x)+c*(a-sg*x)-L*|sg*x-a|^t ≤ C
  linarith only [ray x ⟨hlo,hhi⟩ sg hsg,hp,mul_le_mul_of_nonneg_left hB hc]

/-- Under unit critical clearance, every unmarked sextic root has displacement
at least one. A single pair of scalar ray supports therefore controls the full
physical critical log product. -/
theorem sextic_ordinary_log_ray (z : Fin 6 → ℂ) (i : Fin 6) {a A B R C k c L t budget : ℝ}
    (ha : 0 ≤ a) (hA : A ≤ a) (hB : a ≤ B) (hz : ∑ j, z j = 0) (hi : z i = (a:ℂ))
    (hd : (rootPoly z).derivative.eval (z i) ≠ 0) (ζ : Fin 5 → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots)
    (hfar : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (z i) w)
    (hR : ∀ j : Fin 5, ‖(a:ℂ)-z (i.succAbove j)‖ ≤ R)
    (hk : 0 ≤ k) (hc : 0 ≤ c) (hL : 0 ≤ L) (ht : 0 ≤ t) (ht2 : t ≤ 2)
    (hbudget : ∑ j, ‖z j‖^t ≤ budget)
    (ray : ∀ x ∈ Set.Icc 1 R, ∀ sg : ℝ, sg = 1 ∨ sg = -1 →
      Real.log x-k*(sg/x)+c*(B-sg*x)-L*(rayDistance A B (sg*x))^t ≤ C) :
    Real.log 6 + ∑ j,Real.log ‖(a:ℂ)-ζ j‖ ≤
      5*C+c*a+k*5*‖mean (reciprocalFamily a ζ)‖/2+L*(budget-a^t) := by
  have h := ordinary_trace_log_support (by decide : 0<5) z i a ha hi hz hd ζ hζ
    (C:=C) (d:=c) (ℓ:=0) hk le_rfl hL hbudget (b:=(mean (reciprocalFamily a ζ)).re) le_rfl
  norm_num at h
  apply h
  intro j
  have hs := sharp_marked_pair_separation (by decide : 2≤6) z i (i.succAbove j)
    (Fin.succAbove_ne i j) hfar
  norm_num [Real.sin_pi_div_six,hi,dist_eq_norm] at hs
  have row := ordinary_first_ray_point _ hA hB ht ht2 hc hL zero_lt_one hs (hR j) ray
  simp only [Complex.inv_re,Complex.sub_re,Complex.ofReal_re] at row
  linarith only [row]

end Borcea.FiniteExclusions