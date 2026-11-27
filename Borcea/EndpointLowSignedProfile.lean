import Borcea.EndpointDirectProfile
import Borcea.EndpointSignedCoreRadius
import Borcea.EndpointInnerMoment

namespace Borcea
open BorceaVariance
open scoped ComplexConjugate

/-- The logarithmic determinant bound and signed centroid estimate in the
inner radius interval used for the degree-300 profile. -/
theorem EndpointViolation.low_signed_data {m : ℕ} (hm : 299 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (hA : a ≤ 1/5) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots)
    (hdev : (∑ j,|‖z j‖-1|)/((m:ℝ)+1) ≤ a*secondMoment (reciprocalFamily a ζ)/4) :
    let q := reciprocalFamily a ζ
    let s := secondMoment q
    let Y := (m:ℝ)*(a^2*s)
    let D := ∏ j,‖(a:ℂ)-ζ j‖
    24/25 ≤ s ∧ 47/5 ≤ Y ∧ 0 < D ∧
      ((m:ℝ)*((3/4)*a*s-(mean q).re) ≤ D-D⁻¹) ∧
      (Y ≤ 12 → (49/50)*(2*Real.log D+47/5) ≤ Y) := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let Y := (m:ℝ)*(a^2*s)
  let D := ∏ j,‖(a:ℂ)-ζ j‖
  let b := (∑ j,z j)/((m:ℂ)+1)
  have hm0 : 0<m := by omega
  have hmR : 299 ≤ (m:ℝ) := by exact_mod_cast hm
  have hmp : 0<(m:ℝ) := by linarith
  have hap := v.radius_pos
  have hfar j : 1 < ‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hs1 : s ≤ 1 := (secondMoment_reciprocal_lt_one hm0 a ζ hfar).le
  have hnlog : 57/10 ≤ Real.log ((m:ℝ)+1) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ)≠0) (by positivity)
    rw [←Real.exp_nat_mul]
    have hh := pow_le_pow_left₀ (Real.exp_pos 1).le (show Real.exp 1 ≤ 27183/10000 by linarith [Real.exp_one_lt_d9]) 57
    rw [←Real.exp_nat_mul] at hh
    have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤300) (by linarith : (300:ℝ)≤(m:ℝ)+1) 10
    norm_num at hh hp ⊢
    linarith only [hh,hp]
  have hmoment := v.inner_reciprocal_moment (by omega) (by linarith) ζ hζ
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0<1+a^2)
  change _ ≤ (m:ℝ)*(s-1+Real.log (1+a^2)) at hmoment
  have hh : 47/5 ≤ (m:ℝ)*(s-1+a^2) := by
    linarith only [hmoment,hnlog,mul_le_mul_of_nonneg_left hlog hmp.le]
  have haa := pow_le_pow_left₀ hap.le hA 2
  have hpos := nonneg_of_mul_nonneg_right (show 0≤(m:ℝ)*(s-1+a^2) by linarith) hmp
  have hs : 24/25 ≤ s := by linarith only [hpos,haa]
  have hY : 47/5 ≤ Y := by
    dsimp [Y]; nlinarith only [hh,mul_nonneg hmp.le (mul_nonneg (by linarith : 0≤1-s) (by linarith : 0≤1-a^2))]
  have hD : 1 ≤ D := Finset.one_le_prod fun j _ => (hfar j).le
  have hDp := zero_lt_one.trans_le hD
  refine ⟨hs,hY,hDp,?_,?_⟩
  · have hσ := signed_centroid_defect hm0 z ζ hζ a (fun j => (hfar j).le)
    change (m:ℝ)*‖(a:ℂ)-b-conj (mean q)‖ ≤ D-D⁻¹ at hσ
    have he := Complex.re_le_norm ((a:ℂ)-b-conj (mean q))
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.conj_re] at he
    have hb : ‖b‖ ≤ a*s/4 := by
      dsimp only [b]; rw [norm_div,show ‖(m:ℂ)+1‖=(m:ℝ)+1 by simpa using Complex.norm_natCast (m+1)]
      exact (div_le_div_of_nonneg_right (norm_sum_le_radial_deviation z v.median) (by positivity)).trans hdev
    have h := mul_le_mul_of_nonneg_left (show (3/4)*a*s-(mean q).re ≤ ‖(a:ℂ)-b-conj (mean q)‖ by
      nlinarith only [he,(Complex.re_le_norm b).trans hb,mul_le_of_le_one_right hap.le hs1]) hmp.le
    exact h.trans hσ
  · intro h12
    have hmA : (m:ℝ)*a^2 ≤ 25/2 := by
      have h := mul_le_mul_of_nonneg_left hs (mul_nonneg hmp.le (sq_nonneg a))
      change (m:ℝ)*(a^2*s) ≤ 12 at h12
      nlinarith only [h,h12]
    have hs98 : 49/50 ≤ s := by
      by_contra! hbad
      nlinarith only [hh,hmA,mul_lt_mul_of_pos_left hbad hmp,hmR]
    have hd := norm_derivative_eq_critical_product z (z i)
    rw [←hζ] at hd
    simp only [Multiset.map_coe,Multiset.prod_coe,List.map_ofFn,List.prod_ofFn,Function.comp_def,
      v.mark_eq,dist_eq_norm,Nat.cast_add,Nat.cast_one] at hd
    have hlogD := v.inner_log_product_upper (by omega) (by linarith)
    change _ ≤ _ at hlogD
    simp only [v.mark_eq] at hlogD
    change ‖(rootPoly z).derivative.eval (a:ℂ)‖ = ((m:ℝ)+1)*D at hd
    rw [hd,mul_div_cancel_left₀ _ (by positivity : (m:ℝ)+1≠0)] at hlogD
    have h98 := mul_le_mul_of_nonneg_left hs98 (mul_nonneg hmp.le (sq_nonneg a))
    change _ ≤ (m:ℝ)*(a^2*s)
    nlinarith only [hlogD,hnlog,mul_le_mul_of_nonneg_left hlog hmp.le,h98]

theorem low_signed_drift {D Y H B : ℝ} (hDp : 0<D)
    (hlogD : (49/50)*(2*Real.log D+47/5) ≤ Y) (hH : Y ≤ H)
    (hB : 0<B) (hx : 0<1-(H/(49/50)-47/5)/128)
    (hpow : 1≤B*(1-(H/(49/50)-47/5)/128)^64) :
    D-D⁻¹ ≤ B-B⁻¹ := by
  let x := (H/(49/50)-47/5)/2
  have hl : Real.log D ≤ x := by dsimp [x]; linarith only [hlogD,hH]
  have hcalc := pow_le_pow_left₀ (show 0≤1-x/64 by dsimp [x]; linarith)
    (show 1-x/64 ≤ Real.exp (-x/64) by linarith [Real.add_one_le_exp (-x/64)]) 64
  rw [←Real.exp_nat_mul,show (64:ℕ)*(-x/64) = -x by push_cast; ring,Real.exp_neg] at hcalc
  have hb : 1≤B*(1-x/64)^64 := by convert hpow using 1 <;> dsimp [x] <;> ring
  have hz := hb.trans (mul_le_mul_of_nonneg_left hcalc hB.le)
  rw [←div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),one_mul] at hz
  have hd := ((Real.log_le_iff_le_exp hDp).mp hl).trans hz
  exact sub_le_sub hd (inv_anti₀ hDp hd)

end Borcea
