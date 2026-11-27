import Borcea.EndpointOuterShape600
import Borcea.EndpointEffective

namespace Borcea
open BorceaVariance

/-- In every degree from 600 onward, a normalized endpoint violation misses
the entire closed annulus from nine quarters through six. -/
theorem EndpointViolation.outer_annulus_from600 {m : ℕ} (hm : 599≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 9/4≤a) (hA : a≤6) : False := by
  rcases le_total m 10000 with low|high
  · exact v.outer_annulus_600_to10001 hm low ζ hζ ha hA
  obtain ⟨w,hw,hd⟩ := endpoint_degreeBound_from10001 high (p:=1) le_rfl z i 0
  simp only [Real.rpow_one,dist_zero_right,v.total] at hd
  rw [div_self (by positivity)] at hd
  exact (v.outside w hw).not_ge hd

end Borcea

#print axioms Borcea.EndpointViolation.outer_annulus_from600
