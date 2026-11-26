import Borcea.CriticalFractionalPhysical
import Borcea.CriticalRayCertificate

namespace Borcea.FiniteExclusions.CriticalRayCertificate
open BorceaVariance

/-- A checked finite ray row applied directly to a normalized potential
counterexample at exponent 17/10. -/
theorem Witness.physical1710 (w : Witness) (hw : w.valid=true) {m : ℕ} (hm : 0<m)
    (hM : m≤299) (secondary : Bool) (ht : (exponent w.row:ℝ)=criticalExponent1710 secondary)
    (a : ℝ) (ha : 0≤a) (ha₄ : a≤4) (z : Fin (m+1) → ℂ) (c : ℂ)
    (hz : ∑ j, z j=0) (hcost : ∑ j, ‖z j-c‖^(17/10:ℝ) ≤ (m+1:ℕ))
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hfar : ∀ j, 1≤‖(a:ℂ)-ζ j‖) (haA : (w.row.A:ℝ)≤a) (haB : a≤(w.row.B:ℝ))
    {J : ℝ} (hJ : (∑ j,Real.log ‖(a:ℂ)-ζ j‖)/(m:ℝ) ≤ J) :
    let U := (∑ j, ‖z j‖^2)/((m:ℝ)+1)
    (w.row.C:ℝ)+w.row.c₁*a+w.row.c₂*secondMoment (reciprocalFamily a ζ)-
       w.row.L*(criticalBudget1710 secondary m U)-w.row.h*J ≤ (mean (reciprocalFamily a ζ)).re := by
  obtain ⟨_,_,_,hL,hh⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hw).1).1
  apply seventeenTenths_critical_ray hm hM secondary a ha ha₄ z c hz hcost ζ hζ hfar haA haB
    (by exact_mod_cast hL) (by exact_mod_cast hh) hJ
  intro x hx sg hs
  rw [← ht]
  exact w.sound hw hx hs

end Borcea.FiniteExclusions.CriticalRayCertificate
