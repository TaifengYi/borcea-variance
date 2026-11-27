import Borcea.EndpointInnerLowBank.MiddleSeamC000
import Borcea.EndpointBridgeRatioFloors

namespace Borcea
open BorceaVariance FiniteCells

/-- Medium reciprocal drift on the short annulus between the inner and outer registers. -/
theorem EndpointViolation.medium_ratio_two_fifths_bridge {m : ℕ} (hm : 299 ≤ m) (hmu : m ≤ 500)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    (ha : 19/50 ≤ a) (hA : a ≤ 2/5)
    (hl : a*secondMoment (reciprocalFamily a ζ)/6 ≤ (mean (reciprocalFamily a ζ)).re)
    (hu : (mean (reciprocalFamily a ζ)).re ≤ 7/20*a*secondMoment (reciprocalFamily a ζ)) : False := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let r := (mean q).re/(a*s)
  have hp := v.radius_pos
  have floor := v.ratio_second_moment_floor (by omega : 0<m) ζ hζ hA (u:=7/20) (t:=9/10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hu
  change (9/10:ℝ)^2 ≤ s at floor
  have sp : 0<s := by linarith only [floor]
  have far k : 1<‖(a:ℂ)-ζ k‖ := by
    have hk : ζ k∈(rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hk)
  have su : s≤1 := (secondMoment_reciprocal_lt_one (by omega) a ζ far).le
  have eq : (mean q).re=r*a*s := by dsimp only [r]; field_simp
  have rlo : (1/6:ℝ)≤r := (le_div_iff₀ (mul_pos hp sp)).mpr (by
    change a*s/6≤(mean q).re at hl
    linarith only [hl])
  have rhi : r≤(7/20:ℝ) := (div_le_iff₀ (mul_pos hp sp)).mpr (by
    change (mean q).re ≤ 7/20*a*s at hu
    linarith only [hu])
  have D : 1≤∏k,‖(a:ℂ)-ζ k‖ := Finset.one_le_prod fun k _ => (far k).le
  have idx : (299:ℝ)≤m := by exact_mod_cast hm
  have idx' : (m:ℝ)≤500 := by exact_mod_cast hmu
  apply InnerRadial.MiddleSeamC000 hm v ζ hζ r eq
  · constructor <;> norm_num <;> linarith only [ha,hA]
  · constructor <;> norm_num <;> linarith only [idx,idx']
  · constructor <;> norm_num <;> linarith only [rlo,rhi]
  · constructor
    · simpa using (one_div_pos.mpr (zero_lt_one.trans_le D)).le
    · simpa using (one_div_le_one_div_of_le zero_lt_one D)
  · linarith only [floor]
  · exact su
  · exact (Complex.abs_im_le_norm _).trans (QuadraticTangZhang.norm_meanComplex_le_one (by omega) q su)

end Borcea

#print axioms Borcea.EndpointViolation.medium_ratio_two_fifths_bridge