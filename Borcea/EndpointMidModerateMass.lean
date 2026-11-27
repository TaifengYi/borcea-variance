import Borcea.EndpointVariableRadiusFloor
import Borcea.EndpointOuterShapeSound

namespace Borcea.EndpointShape
open BorceaVariance

/-- The reciprocal second moment stays in a compact interval in the
moderate-drift part of the superunit annulus. -/
theorem moderate_annulus_mass {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 3/2≤a) (hA : a≤9/4)
    (low : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)) :
    let s := secondMoment (reciprocalFamily a ζ)
    3/8≤a*s ∧ a*s≤6/5 ∧ s≤4/5 := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let μ := (mean q).re
  have mp : 0<(m:ℝ) := by exact_mod_cast hm
  have ap := v.radius_pos
  have sn : 0≤s := QuadraticTangZhang.secondMoment_nonneg _
  have up := drift_mass hm v ζ hζ
  change a*s-1≤μ at up
  change 6*μ≤a*s at low
  have k6 : a*s≤6/5 := by linarith only [up,low]
  have gs : a+1≤10/3*a*(a-1) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (by positivity : 0≤a+1)]
  have floor := v.variable_radius_floor hm ζ hζ (by linarith : 1<a) (by norm_num : (1:ℝ)≤10/3) gs
  have sum : (∑j,(q j).re)=(m:ℝ)*μ := by change _=(m:ℝ)*((∑j,(q j).re)/(m:ℝ));field_simp
  change (m:ℝ)≤a*(∑j,‖q j‖^2)+((10/3+1)*a-1)*(∑j,(q j).re) at floor
  rw [sum_sq_eq_card_mul_secondMoment hm,sum] at floor
  change (m:ℝ)≤a*((m:ℝ)*s)+((10/3+1)*a-1)*((m:ℝ)*μ) at floor
  have fs : 1≤a*s+(13/3*a-1)*μ := (mul_le_mul_iff_right₀ mp).mp (by nlinarith only [floor])
  have μcap : (13/3*a-1)*μ≤(13/3*a-1)*(a*s/6) :=
    mul_le_mul_of_nonneg_left (by linarith only [low]) (by linarith only [ha])
  have hi := mul_le_mul_of_nonneg_right hA (mul_nonneg ap.le sn)
  have k3 : 3/8≤a*s := by nlinarith only [hi,fs,μcap]
  exact ⟨k3,k6,by nlinarith only [k6,mul_le_mul_of_nonneg_right ha sn]⟩

theorem moderate_annulus_gain {m : ℕ} (hm : 299≤m) {s : ℝ} (hs : s≤4/5) :
    (Real.sqrt s)^m≤1/10000 := by
  have cap : Real.sqrt s≤19/20 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith only [hs])
  exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) cap m).trans
    ((pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤19/20) (by norm_num) hm).trans
      (by simpa only [Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using
        (Rat.cast_le (K:=ℝ) |>.mpr (by decide +kernel : (19/20:ℚ)^299≤1/10000))))

end Borcea.EndpointShape
