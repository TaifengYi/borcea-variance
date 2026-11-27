import Borcea.DirectPrimitive
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Borcea
open BorceaVariance MeasureTheory

/-- Either of two linear gap bounds can be used at each time on the
truncated segment. Integrating their sum keeps the early decay. -/
theorem inner_piecewise_integral {m : ℕ} (hm : 2 ≤ m) (q : Fin m → ℂ)
    (hq : ∀ j, ‖q j‖ ≤ 1) (h : ℝ) {b k : ℝ} (hb : 0 < b)
    (hb1 : b ≤ 1) (hk : 0 ≤ k)
    (hshape : ∀ t ∈ Set.Icc (0:ℝ) 1,
      factorMean q h t ≤ 1-b*t ∨ factorMean q h t ≤ k) :
    (∫ t in (0:ℝ)..1, t*directMajorant q h t) ≤
      1/(b^2*((m:ℝ)+1)) + (m:ℝ)*k^(m-1) := by
  have hmR : 0 < (m:ℝ) := by exact_mod_cast (show 0<m by omega)
  let f (t : ℝ) := t*(1-b*t)^(m-1)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hd : Continuous (fun t : ℝ => t * directMajorant q h t) := by
    dsimp [directMajorant]; fun_prop
  have hbnd (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
      t*directMajorant q h t ≤ (m:ℝ)*f t + (m:ℝ)*k^(m-1) := by
    have hbase : 0 ≤ 1-b*t := sub_nonneg.mpr (mul_le_one₀ hb1 ht.1 ht.2)
    have hdom := directMajorant_le_first_moment (by omega) q hq h t
    have hrep := factorMean_nonneg q h t
    rcases hshape t ht with hL | hL
    · have hq' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrep hL (m-1)) hmR.le
      have hstep := mul_le_mul_of_nonneg_left (hdom.trans hq') ht.1
      dsimp only [f]
      nlinarith only [hstep,mul_nonneg hmR.le (pow_nonneg hk (m-1))]
    · have hq' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrep hL (m-1)) hmR.le
      have hstep := (mul_le_mul_of_nonneg_left (hdom.trans hq') ht.1).trans
        (mul_le_of_le_one_left (mul_nonneg hmR.le (pow_nonneg hk _)) ht.2)
      dsimp only [f]
      linarith only [hstep,mul_nonneg hmR.le (mul_nonneg ht.1 (pow_nonneg hbase (m-1)))]
  have hc : Continuous (fun t : ℝ => (m:ℝ)*f t + (m:ℝ)*k^(m-1)) := by fun_prop
  have hI := intervalIntegral.integral_mono_on (μ:=volume) (a:=(0:ℝ)) (b:=1)
    (by norm_num) (hd.intervalIntegrable _ _) (hc.intervalIntegrable _ _) hbnd
  rw [intervalIntegral.integral_add ((hf.const_mul _).intervalIntegrable _ _)
    intervalIntegrable_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const] at hI
  simp only [sub_zero,one_smul] at hI
  have hlin := integral_linear_power_upper (m-1) hb hb1
  rw [Nat.cast_sub (by omega : 1≤m),Nat.cast_one,sub_add_cancel,
    show (m:ℝ)-1+2=(m:ℝ)+1 by ring] at hlin
  apply hI.trans (add_le_add _ le_rfl)
  apply (mul_le_mul_of_nonneg_left hlin hmR.le).trans_eq
  field_simp

/-- Cubic exponential decay controls both the terminal product and the
full length of the deleted-product tail on the increasing degree scale. -/
theorem inner_terminal_decay {m : ℕ} {k T : ℝ} (hT : 10^20 ≤ T)
    (hk : 0 ≤ k) (hgap : T/160000 ≤ ((m-1:ℕ):ℝ)*(1-k)) :
    T^2*k^(m-1) ≤ 1/8 := by
  have hp : 0 < T := by linarith
  have ht := Real.sum_le_exp_of_nonneg (x:=T/160000) (by positivity) 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at ht
  have hbig : 8*T^2 ≤ Real.exp (T/160000) := by
    nlinarith only [ht,hp.le,sq_nonneg T,mul_nonneg (sq_nonneg T) (sub_nonneg.mpr hT)]
  have hbase : k ≤ Real.exp (k-1) := by linarith [Real.add_one_le_exp (k-1)]
  have hpow := pow_le_pow_left₀ hk hbase (m-1)
  rw [←Real.exp_nat_mul] at hpow
  have hpow' := hpow.trans (Real.exp_le_exp.mpr (by linarith only [hgap] :
    ((m-1:ℕ):ℝ)*(k-1) ≤ -(T/160000)))
  rw [Real.exp_neg] at hpow'
  apply (mul_le_mul_of_nonneg_left hpow' (sq_nonneg T)).trans
  rw [← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith

end Borcea
