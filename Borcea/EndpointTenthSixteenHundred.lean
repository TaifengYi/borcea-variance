import Borcea.EndpointTenthBoundedMass

namespace Borcea
open BorceaVariance TenthFockGrid

set_option maxRecDepth 6000 in
private theorem smallMassPrice₁ : price 12 15 < 1 := by decide +kernel
set_option maxRecDepth 6000 in
private theorem smallMassPrice₂ : price 15 (63/4) < 1 := by decide +kernel
set_option maxRecDepth 6000 in
private theorem smallMassPrice₃ : price (63/4) 16 < 1 := by decide +kernel

/-- A Fock estimate on the entire integration path excludes small reciprocal
mass throughout the tenth-radius disk in degree 300 or above. -/
theorem EndpointViolation.tenth_mass_gt_sixteen {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a≤1/10) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    16<(m:ℝ)*a^2 := by
  by_contra! hu
  obtain ⟨_,hl,_⟩ := v.tenth_fock_parameters hm ha ζ hζ
  by_cases hm1 : (m:ℝ)*a^2≤15
  · exact TenthFockGrid.no_violation hm v ha ζ hζ (by norm_num) (by norm_num)
      (by simpa using hl) (by simpa using hm1) smallMassPrice₁
  by_cases hm2 : (m:ℝ)*a^2≤63/4
  · exact TenthFockGrid.no_violation hm v ha ζ hζ (by norm_num) (by norm_num)
      (by simpa using (le_of_not_ge hm1)) (by simpa using hm2) smallMassPrice₂
  exact TenthFockGrid.no_violation hm v ha ζ hζ (by norm_num) (by norm_num)
    (by simpa using (le_of_not_ge hm2)) (by simpa using hu) smallMassPrice₃

/-- The small-disk exclusion now covers all angular parameters through degree
1601. -/
theorem EndpointViolation.tenth_radius_gt_through1601 {m : ℕ} (hm : 299≤m) (hm1 : m≤1600)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    1/10<a := by
  by_contra! ha
  have hmass := v.tenth_mass_gt_sixteen hm ha ζ hζ
  have hmR : (m:ℝ)≤1600 := by exact_mod_cast hm1
  nlinarith only [hmass,mul_le_mul hmR (pow_le_pow_left₀ v.radius_pos.le ha 2)
    (sq_nonneg a) (by norm_num : (0:ℝ)≤1600)]

end Borcea

