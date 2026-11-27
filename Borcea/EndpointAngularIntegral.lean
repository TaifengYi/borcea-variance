import Borcea.EndpointInnerHighIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Borcea
open BorceaVariance MeasureTheory

private theorem angular_tail_integral (p : ℕ) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    (∫ t in (0:ℝ)..1, (1-b*(1-t))^p) ≤ 1/(b*((p:ℝ)+1)) := by
  have hc := intervalIntegral.integral_comp_add_mul (a:=(0:ℝ)) (b:=1) (fun x : ℝ => x^p) hb.ne' (1-b)
  simp only [mul_zero,add_zero,mul_one,sub_add_cancel,smul_eq_mul] at hc
  simp_rw [show ∀ t : ℝ, 1-b*(1-t)=1-b+b*t by intro t; ring]
  rw [hc,integral_pow]
  simp only [one_pow]
  have hpd : 0 < (p:ℝ)+1 := by positivity
  have hh : 0 ≤ (1-b)^(p+1) := pow_nonneg (sub_nonneg.mpr hb1) _
  rw [one_div,mul_inv_rev,show ((p:ℝ)+1)⁻¹*b⁻¹ = b⁻¹*((p:ℝ)+1)⁻¹ by ring]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hb.le)
  rw [div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr hpd.le) (by linarith)

theorem endpoint_two_slope_integral {m : ℕ} (hm : 2 ≤ m) (q : Fin m → ℂ)
    (hq : ∀ j, ‖q j‖ ≤ 1) (h : ℝ) {b d k : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hd : 0<d) (hd1 : d≤1) (hk : 0 ≤ k) (hs : ∀ t ∈ Set.Icc (0:ℝ) 1, factorMean q h t ≤ 1-b*t ∨
      factorMean q h t ≤ k*(1-d*(1-t))) :
    (∫ t in (0:ℝ)..1, t*directMajorant q h t) ≤
      1/(b^2*((m:ℝ)+1)) + k^(m-1)/d := by
  have hmR : 0 < (m:ℝ) := by exact_mod_cast (show 0<m by omega)
  let f (t : ℝ) := t*(1-b*t)^(m-1)
  let g (t : ℝ) := (1-d*(1-t))^(m-1)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hcont : Continuous (fun t : ℝ => t * directMajorant q h t) := by dsimp [directMajorant]; fun_prop
  have hpt (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
      t*directMajorant q h t ≤ (m:ℝ)*f t + ((m:ℝ)*k^(m-1))*g t := by
    have hb0 : 0 ≤ 1-b*t := sub_nonneg.mpr (mul_le_one₀ hb1 ht.1 ht.2)
    have hb2 : 0 ≤ 1-d*(1-t) := sub_nonneg.mpr (mul_le_one₀ hd1 (sub_nonneg.mpr ht.2) (by linarith only [ht.1]))
    have hd' := directMajorant_le_first_moment (by omega) q hq h t
    have hL0 := factorMean_nonneg q h t
    rcases hs t ht with hL | hL
    · have hstep := (mul_le_mul_of_nonneg_left (hd'.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hL0 hL (m-1)) hmR.le)) ht.1)
      dsimp [f,g]
      nlinarith only [hstep,mul_nonneg (mul_nonneg hmR.le (pow_nonneg hk (m-1))) (pow_nonneg hb2 (m-1))]
    · have hstep := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hL (m-1)) hmR.le
      rw [mul_pow] at hstep
      have hright := (mul_le_mul_of_nonneg_left (hd'.trans hstep) ht.1).trans (mul_le_of_le_one_left
        (mul_nonneg hmR.le (mul_nonneg (pow_nonneg hk _) (pow_nonneg hb2 _))) ht.2)
      dsimp [f,g]
      nlinarith only [hright,mul_nonneg hmR.le (mul_nonneg ht.1 (pow_nonneg hb0 (m-1)))]
  have hc : Continuous (fun t => (m:ℝ)*f t + ((m:ℝ)*k^(m-1))*g t) := by fun_prop
  have hI := intervalIntegral.integral_mono_on (μ:=volume) (a:=(0:ℝ)) (b:=1) (by norm_num)
    (hcont.intervalIntegrable _ _) (hc.intervalIntegrable _ _) hpt
  rw [intervalIntegral.integral_add ((hf.const_mul _).intervalIntegrable _ _)
    ((hg.const_mul _).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hI
  have hleft := integral_linear_power_upper (m-1) hb hb1
  have hright := angular_tail_integral (m-1) hd hd1
  rw [Nat.cast_sub (by omega : 1≤m),Nat.cast_one,sub_add_cancel,
    show (m:ℝ)-1+2=(m:ℝ)+1 by ring] at hleft
  rw [Nat.cast_sub (by omega : 1≤m),Nat.cast_one,sub_add_cancel] at hright
  apply hI.trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hleft hmR.le)
    (mul_le_mul_of_nonneg_left hright (mul_nonneg hmR.le (pow_nonneg hk _)))).trans_eq
  field_simp

theorem endpoint_angular_integral {m : ℕ} (hm : 2 ≤ m) (q : Fin m → ℂ)
    (hq : ∀ j, ‖q j‖ ≤ 1) (h : ℝ) {b k : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hk : 0 ≤ k) (hs : ∀ t ∈ Set.Icc (0:ℝ) 1, factorMean q h t ≤ 1-b*t ∨
      factorMean q h t ≤ k*(1-b*(1-t))) :
    (∫ t in (0:ℝ)..1, t*directMajorant q h t) ≤
      1/(b^2*((m:ℝ)+1)) + k^(m-1)/b :=
  endpoint_two_slope_integral hm q hq h hb hb1 hb hb1 hk hs

end Borcea
