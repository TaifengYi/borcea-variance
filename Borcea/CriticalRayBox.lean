import Borcea.CriticalRayPureMoment
import Borcea.FiniteExclusions

namespace Borcea.FiniteExclusions.CriticalRayCertificate
open BorceaVariance

def Row.boxFloor (r : Row) (b : Box) (T J : ℚ) : ℚ :=
  r.C+min (r.c₁*b.al) (r.c₁*b.ah)+min (r.c₂*b.sl) (r.c₂*b.sh)-r.L*T-r.h*J

private theorem min_endpoint {l u : ℚ} {x : ℝ} (hl : (l:ℝ)≤x) (hu : x≤(u:ℝ)) (c : ℚ) :
    ((min (c*l) (c*u):ℚ):ℝ) ≤ c*x := by
  push_cast
  rcases le_total (0:ℝ) (c:ℝ) with h|h
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hl h)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hu h)

theorem Witness.boxFloor_sound (v : Witness) (hv : v.valid=true) {m : ℕ} (hm : 0<m) (hM : m≤299)
    (b : Box) {secondary : Bool} (ht : exponent v.row=if secondary then 41/25 else 11/7)
    (hA : v.row.A≤b.al) (hB : b.ah≤v.row.B) (hB₄ : v.row.B≤4)
    (a : ℝ) (ha : 0≤a) (z : Fin (m+1) → ℂ) (c : ℂ) (hz : ∑ j,z j=0)
    (hcost : ∑ j,‖z j-c‖^(17/10:ℝ)≤(m+1:ℕ)) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hf : ∀ j,1≤‖(a:ℂ)-ζ j‖)
    (hb : b.Contains a ‖mean (reciprocalFamily a ζ)‖ (secondMoment (reciprocalFamily a ζ))) {T J : ℚ}
    (hT : criticalBudget1710 secondary m ((∑ j,‖z j‖^2)/((m:ℝ)+1)) ≤ T)
    (hJ : (∑ j,Real.log ‖(a:ℂ)-ζ j‖)/(m:ℝ)≤J) :
    (v.row.boxFloor b T J:ℝ) ≤ (mean (reciprocalFamily a ζ)).re := by
  have hexp : (exponent v.row:ℝ)=criticalExponent1710 secondary := by
    rw [ht]; cases secondary <;> norm_num [criticalExponent1710]
  have haA := ((Rat.cast_le (K:=ℝ)).mpr hA).trans hb.1
  have haB := hb.2.1.trans ((Rat.cast_le (K:=ℝ)).mpr hB)
  have ha₄ := haB.trans (show (v.row.B:ℝ)≤4 by exact_mod_cast hB₄)
  have h := v.physical1710 hv hm hM secondary hexp a ha ha₄ z c hz hcost ζ hζ hf haA haB hJ
  dsimp only at h
  obtain ⟨_,_,_,hL,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hv).1).1
  have hL' : (0:ℝ)≤v.row.L := by exact_mod_cast hL
  have har := min_endpoint hb.1 hb.2.1 v.row.c₁
  have hsr := min_endpoint hb.2.2.2.2.1 hb.2.2.2.2.2 v.row.c₂
  unfold Row.boxFloor; push_cast at har hsr ⊢
  linarith only [h,har,hsr,mul_le_mul_of_nonneg_left hT hL']

end Borcea.FiniteExclusions.CriticalRayCertificate
