import Borcea.EndpointMidPadePhysical
import Borcea.EndpointMidPadeBank
import Borcea.EndpointMidModerateAdjoint
import Borcea.EndpointMidModerateBudget
import Borcea.EndpointMiddlePositive3000

namespace Borcea
open BorceaVariance OuterPade MeasureTheory

/-- Moderate reciprocal drift cannot occur anywhere between the radii
three halves and nine quarters at any degree from three hundred onward. -/
theorem EndpointViolation.middle_annulus_moderate_from300 {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 3/2≤a) (hA : a≤9/4) (positive : 1/100≤(mean (reciprocalFamily a ζ)).re)
    (low : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)) : False := by
  have a6 : a≤6 := by linarith
  by_cases mhi : m≤10000
  · let q := reciprocalFamily a ζ
    let s := secondMoment q
    let W := ∑j,‖q j‖^2
    let S := Real.sqrt ((m:ℝ)*a)
    let ρ := a/S
    let k := a*s
    let R := ρ*(∑j,(q j).re)
    obtain ⟨b,w,valid,f,kU,capD,capA⟩ := MidPade.physical_box hm v ζ hζ ha hA positive low MidPade.moderate_cover
    change Scaled q a (MidPade.profile b) w S ρ k R at f
    change k≤(b.ku:ℝ) at kU
    have kn : 0≤k := f.k0.trans f.kl
    have D := MidPade.moderate_budget hm mhi v ζ hζ ha hA low (MidPade.profile b) w f 1 (Or.inl rfl)
      (C:=(b.ku:ℝ)) (A:=(b.au:ℝ)*b.ku) (f.mass.le.trans kU) capD
    have coef : ρ^3*W≤(b.ku:ℝ)*w.rho := by
      have fm : ρ^2*W=k := f.mass
      nlinarith only [mul_le_mul kU f.hρ f.ρp.le (kn.trans kU),congrArg (fun z:ℝ=>ρ*z) fm]
    have A := MidPade.moderate_budget hm mhi v ζ hζ ha hA low (MidPade.profile b) w f 2 (Or.inr rfl)
      (C:=(b.ku:ℝ)*w.rho) (A:=(b.au:ℝ)^2*b.ku) coef capA
    obtain ⟨_,_,_,_,_,_,_,_,_,cert⟩ := valid
    rcases cert with direct | ⟨angular,adjoint⟩
    · have lower := v.middle_integral_floor_from300 hm (by linarith only [ha]) a6 ζ hζ
      have upper := Rat.cast_lt (K:=ℝ) |>.mpr direct
      dsimp only [MidPade.direct] at upper
      push_cast at upper D
      norm_num only [pow_one,Nat.reduceAdd,ite_true] at D
      linarith only [lower,D,upper]
    · have jH : (∑j,(q j).im^2)≤23/100*W := by
        have J := f.jHi
        dsimp only [curve,MidPade.profile] at J
        have aj := Rat.cast_le (K:=ℝ) |>.mpr angular
        push_cast at J aj
        change 2*(∑j,(q j).im^2)≤(1-(1-2*(b.ju:ℝ)))*W at J
        nlinarith only [J,mul_le_mul_of_nonneg_right aj f.wp.le]
      have lower := EndpointShape.mid_adjoint_floor hm v ζ hζ ha hA positive low jH
      have upper := Rat.cast_lt (K:=ℝ) |>.mpr adjoint
      dsimp only [MidPade.adjoint] at upper
      push_cast at upper A
      norm_num only [Nat.reduceAdd,reduceCtorEq,ite_false] at A
      linarith only [lower,A,upper]
  · exact v.compact_moderate_hundredth_3000 (by omega) ζ hζ (by linarith) a6 positive low

end Borcea

#print axioms Borcea.EndpointViolation.middle_annulus_moderate_from300
