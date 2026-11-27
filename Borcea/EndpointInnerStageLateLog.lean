import Borcea.EndpointInnerSignedHighPhysics

namespace Borcea
open BorceaVariance

theorem EndpointViolation.inner_stage_late_log {m : ℕ} (hm : 1000≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 7/25≤a) (ha1 : a≤1/2) (hdr : (mean (reciprocalFamily a ζ)).re≤1/2*a) :
    Real.log ‖originProduct (reciprocalFamily a ζ) a 1‖≤-(9/2:ℝ) := by
  let q := reciprocalFamily a ζ
  let D := ∏j,‖(a:ℂ)-ζ j‖
  let ω := (∑j,|‖z j‖-1|)/((m:ℝ)+1)
  have hp := v.radius_pos
  have hmR : (1000:ℝ)≤m := by exact_mod_cast hm
  have hm0 : 0<m := by omega
  have hmp : 0<(m:ℝ) := by linarith only [hmR]
  have hfar j : 1<‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hq j : ‖q j‖≤1 := by
    change ‖((a:ℂ)-ζ j)⁻¹‖≤1; rw [norm_inv]; exact inv_le_one_of_one_le₀ (hfar j).le
  have hpos : 0<‖originProduct q a 1‖ := by
    unfold originProduct QuadraticTangZhang.originProduct
    rw [norm_prod];apply Finset.prod_pos; intro j _
    simp only [Complex.ofReal_one,mul_one]
    have h := norm_sub_norm_le (1:ℂ) ((a:ℂ)*q j)
    rw [norm_one,norm_mul,Complex.norm_of_nonneg hp.le] at h
    linarith only [h,ha1,mul_le_of_le_one_right hp.le (hq j)]
  have hD : 1≤D := Finset.one_le_prod fun j _=>(hfar j).le
  have hr : 31≤Real.sqrt ((m:ℝ)+1) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [hmR])
  have cap (L E D₀ w H V : ℝ) (hE : Real.exp L≤E) (hV : V≤Real.exp H)
      (hV0 : 0<V) (hw : 0≤w) (hD₀ : 0≤D₀)
      (hlarge : 33/20*E≤31*D₀) (hsmall : 33/10*E≤31*V)
      (hwgap : D₀≤1000*(a-(mean q).re-w)) (hH : H≤1000*w^2/8) :
      Real.log ‖originProduct q a 1‖≤-L := by
    rw [Real.log_le_iff_le_exp hpos,Real.exp_neg,←one_div]
    apply le_trans _ (one_div_le_one_div_of_le (Real.exp_pos _) hE)
    rw [le_div_iff₀ ((Real.exp_pos _).trans_le hE)]
    by_cases hd : D₀≤D
    · have h := v.median_derivative_product_cap (by omega) ζ hζ
      change ‖originProduct q a 1‖*(Real.sqrt ((m:ℝ)+1)*D)≤33/20 at h
      have hcoef : 33/20*E ≤ Real.sqrt ((m:ℝ)+1)*D := hlarge.trans (mul_le_mul hr hd hD₀ (Real.sqrt_nonneg _))
      nlinarith only [h,mul_le_mul_of_nonneg_left hcoef hpos.le]
    · have h := v.real_drift_radial_defect hm0 ζ hζ
      change (m:ℝ)*(a-(mean q).re-ω)≤D-D⁻¹ at h
      have hw' : w≤ω := by
        by_contra! bad
        have gap : 0≤a-(mean q).re-w := by linarith only [hwgap,hD₀]
        nlinarith only [h,le_of_not_ge hd,hwgap,
          mul_le_mul_of_nonneg_right hmR gap,mul_lt_mul_of_pos_left bad hmp,
          inv_nonneg.mpr (zero_le_one.trans hD)]
      have he := v.median_derivative_radial_cap (by omega) ζ hζ hw hw'
      change ‖originProduct q a 1‖*(Real.sqrt ((m:ℝ)+1)*D)≤33/10*Real.exp (-((m:ℝ)+1)*w^2/8) at he
      have hh := (Real.exp_le_exp.mpr (show -((m:ℝ)+1)*w^2/8 ≤ -H by
        nlinarith only [hH,mul_le_mul_of_nonneg_right hmR (sq_nonneg w),sq_nonneg w])).trans
        (show Real.exp (-H)≤1/V by rw [Real.exp_neg,←one_div]; exact one_div_le_one_div_of_le hV0 hV)
      have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul hr hD zero_le_one (Real.sqrt_nonneg _)) hpos.le
      have h₂ : ‖originProduct q a 1‖*31 ≤ (33/10)/V := by
        have hh' := he.trans (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤33/10))
        calc
          _ ≤ ‖originProduct q a 1‖*(Real.sqrt ((m:ℝ)+1)*D) := by simpa only [mul_one] using h₁
          _ ≤ _ := hh'.trans_eq (by ring)
      have h₃ := (le_div_iff₀ hV0).mp h₂
      nlinarith only [mul_le_mul_of_nonneg_left hsmall hpos.le,h₃]
  change (mean q).re≤1/2*a at hdr
  apply cap (9/2) 91 5 (27/200) (2277/1000) (97/10) _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by linarith only [ha,hdr]) (by norm_num)
  · have H := FockArithmetic.expUp_sound (9/2) (by norm_num)
    have hc : FockArithmetic.expUp (9/2)≤91 := by decide +kernel
    exact (show Real.exp (9/2:ℝ)≤(FockArithmetic.expUp (9/2):ℝ) by simpa using H).trans (by exact_mod_cast hc)
  · have H := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤2277/1000) 10
    norm_num [Finset.sum_range_succ,Nat.factorial] at H
    linarith only [H]

end Borcea


