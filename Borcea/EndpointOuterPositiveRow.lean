import Borcea.EndpointOuterPositivePhysical

namespace Borcea
open BorceaVariance OuterPositive

/-- The signed segment and finite Gaussian windows exclude the remaining
low-positive moderate drift on the outer compact annulus in degrees from 300. -/
theorem EndpointViolation.outer_low_positive_from300_of_row {L U : ℚ}
    (row : Covered ⟨⟨L,U⟩,⟨35,5000⟩,⟨0,17/200⟩,⟨0,23/100⟩⟩) {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hlow : (L:ℝ)≤a) (hupp : a≤(U:ℝ)) (ha : 2≤a) (ha6 : a≤6) (hlo : 1/300≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤1/100)
    (scale : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)) : False := by
  by_cases large : 5000≤m
  · exact v.compact_low_positive_adjoint_5000 large ζ hζ (by linarith only [ha]) ha6 hlo hhi scale
  let q := reciprocalFamily a ζ
  let W := ∑l,‖q l‖^2
  let M := ∑l,q l
  let J := ∑l,(q l).im^2
  let r := M.re/W
  let j := J/W
  have hm0 : 0<m := by omega
  have hmR : (299:ℝ)≤m := by exact_mod_cast hm
  have hmU : (m:ℝ)≤5000 := by exact_mod_cast (show m≤5000 by omega)
  have hp : 0<(m:ℝ) := by positivity
  obtain ⟨hj,_,mW,_⟩ := v.hundredth_compact_moments hm0 (by linarith only [ha]) ha6 ζ hζ hhi
  change J≤23/100*W at hj
  change (m:ℝ)≤17/2*W at mW
  have hw : (35:ℝ)≤W := by linarith only [mW,hmR]
  have w0 : 0<W := by linarith
  have rw' : r*W=M.re := div_mul_cancel₀ _ w0.ne'
  have jw : j*W=J := div_mul_cancel₀ _ w0.ne'
  obtain ⟨wu,_,x0,ang,_,_,moment⟩ := v.gaussian_reciprocal_moments hm0 ζ hζ
  change W≤m at wu
  change 0≤M.re at x0
  change a*J≤2*(1+a)*M.re at ang
  change a*‖M‖^2≤2*(m:ℝ)*M.re at moment
  have d : (mean q).re=M.re/(m:ℝ) := by change (∑l,(q l).re)/(m:ℝ)=M.re/(m:ℝ);rw [Complex.re_sum]
  change 1/300≤(mean q).re at hlo
  change (mean q).re≤1/100 at hhi
  rw [d,le_div_iff₀ hp] at hlo
  rw [d,div_le_iff₀ hp] at hhi
  have S : Stats a W r j m ‖M‖ := by
    refine ⟨ha,ha6,hmR,hmU,w0,wu,div_nonneg x0 w0.le,
      div_nonneg (Finset.sum_nonneg (fun _ _=>sq_nonneg _)) w0.le,(div_le_iff₀ w0).mpr hj,?_,?_,?_,?_,?_,?_⟩
    · linarith only [hlo,rw']
    · linarith only [hhi,rw']
    · apply (mul_le_mul_iff_left₀ w0).mp
      nlinarith only [ang,congrArg (fun x : ℝ=>a*x) jw,congrArg (fun x : ℝ=>2*(1+a)*x) rw']
    · rwa [rw']
    · have H := v.outer_radius_two_floor hm0 ζ hζ ha
      change (m:ℝ)≤a*W+(5/2*a-1)*(∑l,(q l).re) at H
      rw [←Complex.re_sum] at H
      nlinarith only [H,congrArg (fun x : ℝ=>(5/2*a-1)*x) rw']
    · intro h3
      have H := v.outer_angular_floor hm0 ζ hζ h3 ha6
      change (m:ℝ)+outerAngularCoefficient a*J≤a*W+(2*a-1)*(∑l,(q l).re) at H
      rw [←Complex.re_sum] at H
      nlinarith only [H,congrArg (fun x : ℝ=>(2*a-1)*x) rw',congrArg (fun x : ℝ=>outerAngularCoefficient a*x) jw]
  have rU : r≤17/200 := (div_le_iff₀ w0).mpr (by linarith only [hhi,mW])
  have finish (L U : ℚ) (cov : Covered ⟨⟨L,U⟩,⟨35,5000⟩,⟨0,17/200⟩,⟨0,23/100⟩⟩)
      (hl : (L:ℝ)≤a) (hu : a≤(U:ℝ)) : False := by
    apply excludes_covered _ cov hm v ζ hζ
    refine ⟨S,⟨hl,hu⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
    · change ((35:ℚ):ℝ)≤W
      simpa only [Rat.cast_ofNat] using hw
    · change W≤((5000:ℚ):ℝ)
      simpa only [Rat.cast_ofNat] using wu.trans hmU
    · change ((0:ℚ):ℝ)≤r
      simpa only [Rat.cast_zero] using S.rp
    · change r≤((17/200:ℚ):ℝ)
      simpa only [Rat.cast_div,Rat.cast_ofNat] using rU
    · change ((0:ℚ):ℝ)≤j
      simpa only [Rat.cast_zero] using S.jp
    · change j≤((23/100:ℚ):ℝ)
      simpa only [Rat.cast_div,Rat.cast_ofNat] using S.jm
  exact finish L U row hlow hupp

end Borcea
