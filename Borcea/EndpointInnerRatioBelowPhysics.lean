import Borcea.EndpointInnerRatioReplay
import Borcea.EndpointBridgeLog6000
import Borcea.EndpointBridgeHighDrift300
import Borcea.EndpointMiddleScaledCore

namespace Borcea.InnerRatioGrid.Below
open BorceaVariance MeasureTheory Set FiniteCells

private theorem half_exp_upper {C : ℝ} (k : ℕ) (hC : 0≤C) (h : (272/100:ℝ)^k≤C^2) :
    Real.exp ((k:ℝ)/2)≤C := by
  apply (sq_le_sq₀ (Real.exp_pos _).le hC).mp
  rw [←Real.exp_nat_mul,show ((2:ℕ):ℝ)*((k:ℝ)/2)=k by push_cast;ring]
  have H := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith only [Real.exp_one_lt_d9] : Real.exp 1≤272/100) k
  rw [←Real.exp_nat_mul,mul_one] at H
  exact H.trans h

theorem log_levels {m : ℕ} (hm : 3500≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 21/200≤a) (ha1 : a≤1/2) :
    let q := reciprocalFamily a ζ
    Real.log ‖originProduct q a 1‖ ≤ -(7/2) ∧
    ((mean q).re ≤ (2/5)*a → Real.log ‖originProduct q a 1‖ ≤ -(9/2)) ∧
    (1/5≤a → (mean q).re ≤ (3/5)*a → Real.log ‖originProduct q a 1‖ ≤ -(11/2)) := by
  intro q
  let D := ∏j,‖(a:ℂ)-ζ j‖
  let ω := (∑j,|‖z j‖-1|)/((m:ℝ)+1)
  have hp := v.radius_pos
  have hmR : (3500:ℝ)≤m := by exact_mod_cast hm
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
  have hr : 59≤Real.sqrt ((m:ℝ)+1) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [hmR])
  have cap (L E D₀ w H V : ℝ) (hE : Real.exp L≤E) (hV : V≤Real.exp H)
      (hV0 : 0<V) (hw : 0≤w) (hD₀ : 0≤D₀)
      (hlarge : 33/20*E≤59*D₀) (hsmall : 33/10*E≤59*V)
      (hwgap : D₀≤3500*(a-(mean q).re-w)) (hH : H≤3500*w^2/8) :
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
      have h₂ : ‖originProduct q a 1‖*59 ≤ (33/10)/V := by
        have hh' := he.trans (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤33/10))
        calc
          _ ≤ ‖originProduct q a 1‖*(Real.sqrt ((m:ℝ)+1)*D) := by simpa only [mul_one] using h₁
          _ ≤ _ := hh'.trans_eq (by ring)
      have h₃ := (le_div_iff₀ hV0).mp h₂
      nlinarith only [mul_le_mul_of_nonneg_left hsmall hpos.le,h₃]
  refine ⟨?_,?_,?_⟩
  · rw [Real.log_le_iff_le_exp hpos,Real.exp_neg,←one_div]
    apply le_trans _ (one_div_le_one_div_of_le (Real.exp_pos _) (half_exp_upper (C:=34) 7 (by norm_num) (by norm_num)))
    have h := v.median_derivative_product_cap (by omega) ζ hζ
    change ‖originProduct q a 1‖*(Real.sqrt ((m:ℝ)+1)*D)≤33/20 at h
    nlinarith only [h,mul_le_mul_of_nonneg_left (mul_le_mul hr hD zero_le_one (Real.sqrt_nonneg _)) hpos.le]
  · intro hdr
    exact cap (9/2) 92 3 (62/1000) (67/40) (516/100) (half_exp_upper 9 (by norm_num) (by norm_num))
      (by have H := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤67/40) 7;norm_num [Finset.sum_range_succ,Nat.factorial] at H;linarith only [H])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [ha,hdr]) (by norm_num)
  · intro hA hdr
    exact cap (11/2) 250 7 (78/1000) (53/20) 14 (half_exp_upper 11 (by norm_num) (by norm_num))
      (by have H := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤53/20) 8;norm_num [Finset.sum_range_succ,Nat.factorial] at H;linarith only [H])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [hA,hdr]) (by norm_num)

theorem direct_floor {m : ℕ} (hm : 3500≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {K : ℝ} (hCore : let q := reciprocalFamily a ζ
      ‖(a:ℂ)*mean q*jointProduct (fun j=>z (i.succAbove j)) q‖≤K) :
    971/1000-K ≤ a^2*(∫t in (0:ℝ)..1,t*directMajorant (reciprocalFamily a ζ) a t) := by
  let q := reciprocalFamily a ζ
  let D := ∏ j, ‖(a:ℂ)-ζ j‖
  have hm0 : 0<m := by omega
  have hn : (3500:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast (show 3500≤m+1 by omega)
  have hD : 1 ≤ D := by
    apply Finset.one_le_prod; intro j _
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using (v.outside _ (Polynomial.isRoot_of_mem_roots hj)).le
  have hroot : 59 ≤ Real.sqrt ((m:ℝ)+1) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [hn])
  have hB := v.median_derivative_product_cap (by omega) ζ hζ
  change ‖originProduct q a 1‖*(Real.sqrt ((m:ℝ)+1)*D) ≤ 33/20 at hB
  have hP : ‖originProduct q a 1‖ ≤ 29/1000 := by
    nlinarith only [hB,mul_le_mul_of_nonneg_left (mul_le_mul hroot hD zero_le_one
      (Real.sqrt_nonneg _)) (norm_nonneg (originProduct q a 1))]
  have hJ := origin_core_integral_bound q a _ (physical_origin_identity z i v.mark_eq v.simple ζ hζ)
    hCore
  have hK := (norm_nonneg _).trans hCore
  push_cast at hJ
  have hrat : (m:ℝ)/((m:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have h := norm_add_le (originProduct q a 1+(m:ℂ)*(a:ℂ)*mean q*
    (∫ t in (0:ℝ)..1, originProduct q a t)) (originRemainder q a)
  rw [differential_identity hm0 q a,norm_one] at h
  have h₂ := norm_add_le (originProduct q a 1) ((m:ℂ)*(a:ℂ)*mean q*
    (∫ t in (0:ℝ)..1, originProduct q a t))
  linarith only [h,h₂,hP,hJ,mul_le_mul_of_nonneg_right hrat hK,originRemainder_norm_le_direct_integral q a]


theorem allowance_le_integral {m : ℕ} (hm : 3500≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (b : Row) {Y : ℝ} (ha : b.radius.Contains a) (ha0 : 1/10≤a) (ha6 : a≤6)
    (hY : b.mass.Contains Y) (hYe : Y=a^2*((m:ℝ)*secondMoment (reciprocalFamily a ζ))) :
    (allowance b:ℝ) ≤ a^2*(∫t in (0:ℝ)..1,t*directMajorant (reciprocalFamily a ζ) a t) := by
  have hmR : (3500:ℝ)≤m := by exact_mod_cast hm
  unfold allowance
  split_ifs with h
  · have hc := v.middle_core_of_mass (by omega) ha6 ζ hζ
      (by rw [←hYe];exact (by exact_mod_cast h : (300:ℝ)≤b.mass.lo).trans hY.1)
    push_cast
    linarith only [direct_floor hm v ζ hζ hc]
  · have hi := direct_floor hm v ζ hζ (v.signed_core_radius (by omega) ζ hζ)
    have hden : 350≤((m:ℝ)+1)*a := by nlinarith only [mul_le_mul (by linarith only [hmR] : (3500:ℝ)≤(m:ℝ)+1) ha0 (by norm_num) (by positivity)]
    push_cast
    linarith only [hi,ha.2,one_div_le_one_div_of_le (by norm_num : 0<(350:ℝ)) hden,
      one_div_le_one_div_of_le (by norm_num : 0<(3500:ℝ)) hmR]

end Borcea.InnerRatioGrid.Below
