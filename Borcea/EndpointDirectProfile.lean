import Borcea.EndpointRadialTail
import Borcea.DirectBeta

namespace Borcea
open BorceaVariance MeasureTheory

/-- The arithmetic average of the deleted products is controlled by
Maclaurin, with no one-factor loss in the exponent. -/
theorem direct_majorant_linear_exp {m : ℕ} (hm : 0 < m) (q : Fin m → ℂ)
    (hq : ∀ j, ‖q j‖ ≤ 1) (a t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    directMajorant q a t ≤ (m:ℝ)*Real.exp (-((m:ℝ)-1)*(1-factorMean q a 1)*t) := by
  let f (j : Fin m) := ‖(1:ℂ)-(a:ℂ)*(t:ℂ)*q j‖
  have hp (j : Fin m) : ‖q j‖^2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) (hq j) 2
  have hsum := Finset.sum_le_sum (s:=Finset.univ) fun (j : Fin m) _ =>
    mul_le_of_le_one_left (show 0 ≤ ∏ k ∈ Finset.univ.erase j, f k from Finset.prod_nonneg fun _ _ => norm_nonneg _) (hp j)
  have hmaca := sum_deleted_prod_le_mean hm f (fun _ => norm_nonneg _)
  have h := factorMean_linear_majorant hm q a (le_refl (factorMean q a 1)) ht.1 ht.2
  have ht' : factorMean q a t ≤ Real.exp (-(1-factorMean q a 1)*t) :=
    h.trans (by linarith only [Real.add_one_le_exp (-(1-factorMean q a 1)*t)])
  have hh := pow_le_pow_left₀ (factorMean_nonneg q a t) ht' (m-1)
  rw [← Real.exp_nat_mul,Nat.cast_sub (by omega : 1≤m),Nat.cast_one] at hh
  apply (hsum.trans hmaca).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
  change factorMean q a t^(m-1) ≤ _
  convert hh using 1 <;> congr 1 <;> ring

theorem direct_majorant_quadratic_exp {m : ℕ} (hm : 0<m) (q : Fin m → ℂ)
    (hq : ∀ j, ‖q j‖ ≤ 1) (hs : secondMoment q ≤ 1) (a t : ℝ) :
    directMajorant q a t ≤ (m:ℝ)*Real.exp (-((m:ℝ)-1)*t*(a*(mean q).re-a^2*secondMoment q*t/2)) := by
  let B := a*(mean q).re-a^2*secondMoment q*t/2
  let e := Real.exp (-((m:ℝ)-1)*t*B)
  have hb : beta a (mean q) (secondMoment q) t ≤ Real.exp (-2*t*B) := by
    dsimp only [beta,B]
    linarith only [Real.add_one_le_exp (-2*t*(a*(mean q).re-a^2*secondMoment q*t/2))]
  have hβ := pow_le_pow_left₀ (beta_nonneg hm q a t) hb (m-1)
  rw [←Real.exp_nat_mul,Nat.cast_sub (by omega : 1≤m),Nat.cast_one] at hβ
  have hpow : (beta a (mean q) (secondMoment q) t)^(m-1) ≤ e^2 := by
    apply hβ.trans_eq
    dsimp [e]
    rw [←Real.exp_nat_mul]; congr 1; push_cast; ring
  have hh := direct_majorant_square hm q hq a t
  have hp := pow_nonneg (beta_nonneg hm q a t) (m-1)
  have hmul := mul_le_mul hs hpow hp zero_le_one
  change directMajorant q a t ≤ (m:ℝ)*e
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by dsimp [e]; positivity)
  nlinarith only [hh,mul_le_mul_of_nonneg_left hmul (sq_nonneg (m:ℝ))]

/-- Uniform strength of the larger of the endpoint and quadratic decay
rates under the median radial deviation test. -/
theorem EndpointViolation.profile_of_drift {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots)
    {P U : ℝ}
    (hU : U*(a^2*secondMoment (reciprocalFamily a ζ)) ≤ 1-factorMean (reciprocalFamily a ζ) a 1)
    (hμ : P*(a^2*secondMoment (reciprocalFamily a ζ)) ≤ a*(mean (reciprocalFamily a ζ)).re)
    (hU0 : 0 ≤ U) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    let q := reciprocalFamily a ζ
    let Y := (m:ℝ)*a^2*secondMoment q
    directMajorant q a t ≤ (m:ℝ)*Real.exp (-(Y*(99/100)*t*max U (P-t/2))) := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let g := 1-factorMean q a 1
  have hm0 : 0<m := by omega
  have hmR : 299 ≤ (m:ℝ) := by exact_mod_cast hm
  have hap := v.radius_pos
  have hf j : 1 < ‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hq j : ‖q j‖ ≤ 1 := (norm_inv _).trans_le (inv_le_one_of_one_le₀ (hf j).le)
  have hs := (secondMoment_reciprocal_lt_one hm0 a ζ hf).le
  have hs0 : 0 ≤ s := QuadraticTangZhang.secondMoment_nonneg q
  have ht0 := ht.1
  let y := a^2*s
  have hy : 0 ≤ y := mul_nonneg (sq_nonneg _) hs0
  change U*y ≤ g at hU
  change P*y ≤ a*(mean q).re at hμ
  have hm99 : (99/100)*(m:ℝ) ≤ (m:ℝ)-1 := by linarith
  change directMajorant q a t ≤ (m:ℝ)*Real.exp _
  rcases le_total (P-t/2) U with hu | hb
  · rw [max_eq_left hu]
    apply (direct_majorant_linear_exp hm0 q hq a t ht).trans
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (Nat.cast_nonneg m)
    have hl := mul_le_mul hm99 hU (mul_nonneg hU0 hy) (by linarith)
    dsimp only [g,y] at hl
    nlinarith only [mul_le_mul_of_nonneg_right hl ht0]
  · rw [max_eq_right hb]
    apply (direct_majorant_quadratic_exp hm0 q hq hs a t).trans
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (Nat.cast_nonneg m)
    have hlin : (P-t/2)*y ≤ a*(mean q).re-y*t/2 := by linarith only [hμ]
    have hh := mul_le_mul hm99 hlin (mul_nonneg (hU0.trans hb) hy) (by linarith)
    dsimp only [y,s,q] at hh ⊢
    nlinarith only [mul_le_mul_of_nonneg_right hh ht0]


/-- Uniform strength of the larger of the endpoint and quadratic decay
rates under the median radial deviation test. -/
theorem EndpointViolation.radial_profile {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots)
    {d : ℝ} (hdev : (∑ j,|‖z j‖-1|)/((m:ℝ)+1) ≤ d*(a*secondMoment (reciprocalFamily a ζ)))
    {U V A : ℝ} (hA : a ≤ A)
    (hU : U*(a^2*secondMoment (reciprocalFamily a ζ)) ≤ 1-factorMean (reciprocalFamily a ζ) a 1)
    (hV : 1-factorMean (reciprocalFamily a ζ) a 1 ≤ V*(a^2*secondMoment (reciprocalFamily a ζ)))
    (hU0 : 0 ≤ U) (hV0 : 0 ≤ V) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    let q := reciprocalFamily a ζ
    let Y := (m:ℝ)*a^2*secondMoment q
    directMajorant q a t ≤ (m:ℝ)*Real.exp (-(Y*(99/100)*t*
      max U ((1-d)-2*A*V-t/2))) := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let g := 1-factorMean q a 1
  have hm0 : 0<m := by omega
  have hmR : 299 ≤ (m:ℝ) := by exact_mod_cast hm
  have hap := v.radius_pos
  have hs0 : 0 ≤ s := QuadraticTangZhang.secondMoment_nonneg q
  have ht0 := ht.1
  let y := a^2*s
  have hy : 0 ≤ y := mul_nonneg (sq_nonneg _) hs0
  change U*y ≤ g at hU
  change g ≤ V*y at hV
  have hmu : ((1-d)-2*A*V)*y ≤ a*(mean q).re := by
    have hme := v.reciprocal_mean_mass_error hm0 ζ hζ
    have he := (Complex.re_le_norm (((a*s:ℝ):ℂ)-mean q)).trans hme
    rw [Complex.sub_re,Complex.ofReal_re] at he
    change _ ≤ _+2*g at he
    change _ ≤ d*(a*s) at hdev
    have h := mul_le_mul_of_nonneg_left (show (1-d)*(a*s)-2*g ≤ (mean q).re by nlinarith only [he,hdev]) hap.le
    have hag := mul_le_mul_of_nonneg_left hV hap.le
    have hAV := mul_le_mul_of_nonneg_right hA (mul_nonneg hV0 hy)
    dsimp only [y] at *
    nlinarith only [h,hag,hAV]
  exact v.profile_of_drift hm ζ hζ hU hmu hU0 ht

theorem EndpointViolation.small_deviation_profile {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots)
    (hdev : (∑ j,|‖z j‖-1|)/((m:ℝ)+1) ≤ a*secondMoment (reciprocalFamily a ζ)/4)
    {U V A : ℝ} (hA : a ≤ A)
    (hU : U*(a^2*secondMoment (reciprocalFamily a ζ)) ≤ 1-factorMean (reciprocalFamily a ζ) a 1)
    (hV : 1-factorMean (reciprocalFamily a ζ) a 1 ≤ V*(a^2*secondMoment (reciprocalFamily a ζ)))
    (hU0 : 0 ≤ U) (hV0 : 0 ≤ V) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    let q := reciprocalFamily a ζ
    let Y := (m:ℝ)*a^2*secondMoment q
    directMajorant q a t ≤ (m:ℝ)*Real.exp (-(Y*(99/100)*t*
      max U (3/4-2*A*V-t/2))) := by

  have h := v.radial_profile hm ζ hζ (d:=1/4) (by linarith only [hdev]) hA hU hV hU0 hV0 ht
  norm_num at h
  exact h

end Borcea
