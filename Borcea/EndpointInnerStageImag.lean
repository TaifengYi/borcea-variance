import Borcea.EndpointInnerStageOrdinaryGrid
import Borcea.EndpointModerateSixteenImaginary
import Borcea.EndpointBridgeTwelveImaginary
import Borcea.EndpointInnerSignedHighPhysics

namespace Borcea.InnerSignedAnnulus
open BorceaVariance FiniteCells InnerRatioGrid


theorem capped_imag {m : ℕ} (hm : 299≤m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)}
    {a : ℝ} (v : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (b : Row) {r : ℝ} (ha : 1/10≤a) (hab : b.radius.Contains a)
    (ha1 : (b.radius.hi:ℝ)≤4/25) (hr : b.ratio.Contains r) (hr0 : 0≤r)
    (hx : b.mass.Contains ((m:ℝ)*a^2))
    (hR : (mean (reciprocalFamily a ζ)).re=r*a*secondMoment (reciprocalFamily a ζ)) :
    |(mean (reciprocalFamily a ζ)).im/a|≤(imagUpper b:ℝ) := by
  let q := reciprocalFamily a ζ
  let I := (∑j,(q j).im^2)/(m:ℝ)
  let s := secondMoment q
  let X := (m:ℝ)*a^2
  have hm0 : 0<m := by omega
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm0
  have hp := v.radius_pos
  have hXp : 0<X := mul_pos hmp (sq_pos_of_pos hp)
  have hs0 : 0≤s := QuadraticTangZhang.secondMoment_nonneg q
  have hfar (j) : 1<‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hS : s≤1 := (secondMoment_reciprocal_lt_one hm0 a ζ hfar).le
  have hI : (∑j,(q j).im^2)=(m:ℝ)*I := by dsimp only [I];field_simp
  have hI1 : I≤1 := by
    have H : (∑j,(q j).im^2)≤∑j,‖q j‖^2 := Finset.sum_le_sum fun j _=>by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm (q j)) 2
    rw [sum_sq_eq_card_mul_secondMoment hm0 q,hI] at H
    exact ((mul_le_mul_iff_right₀ hmp).mp H).trans hS
  have H := (v.gaussian_reciprocal_moments hm0 ζ hζ).2.2.2.1
  rw [Complex.re_sum] at H
  change a*(∑j,(q j).im^2)≤2*(1+a)*(∑j,(q j).re) at H
  have hre : (∑j,(q j).re)=(m:ℝ)*(r*a*s) := by
    change (∑j,(q j).re)/(m:ℝ)=r*a*s at hR
    nlinarith only [(div_eq_iff hmp.ne').mp hR]
  rw [hI,hre] at H
  have hu : I≤2*(1+a)*r*s := by apply (mul_le_mul_iff_right₀ (mul_pos hp hmp)).mp; nlinarith only [H]
  have hh := mul_le_mul (show 1+a≤1+(b.radius.hi:ℝ) from by linarith only [hab.2]) hr.2 hr0 (by linarith only [hab.2,hp] : 0≤1+(b.radius.hi:ℝ))
  have hmI : I≤min 1 (2*(1+(b.radius.hi:ℝ))*(b.ratio.hi:ℝ)) := le_min hI1 (by
    nlinarith only [hu,hh,mul_le_mul_of_nonneg_left hS (show 0≤2*(1+a)*r by positivity)])
  rw [abs_div,abs_of_pos hp]
  unfold imagUpper
  split_ifs with h
  · have h16 := v.bridge_twelve_imaginary hm ha (hab.2.trans (by simpa using (Rat.cast_le (K:=ℝ)).mpr h)) ζ hζ
    change |(mean q).im|/a≤I+14/25-(19/10)/X at h16
    push_cast
    linarith only [h16,hmI,div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤19/10) hXp hx.2]
  · have h16 := v.moderate_sixteen_imaginary hm ha (hab.2.trans ha1) ζ hζ
    change |(mean q).im|/a≤I+289/500-(4/5)/X at h16
    push_cast
    linarith only [h16,hmI,div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤4/5) hXp hx.2]

end Borcea.InnerSignedAnnulus

