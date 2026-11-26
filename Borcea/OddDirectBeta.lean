import Borcea.DirectBeta

namespace Borcea
open BorceaVariance MeasureTheory

/-- A single positive rational parameter bounds the half-integral exponent
by two consecutive integral powers on the entire integration interval. -/
theorem direct_odd_quadratic_remainder {m : ℕ} (hm : 0 < m) (q : Fin m → ℂ)
    (hq : ∀ j, ‖q j‖ ≤ 1) (a : ℝ) (k : ℕ) (hdeg : m-1 = 2*k+1)
    (A B L : ℚ) (hL : 0 < L) (hβ : ∀ t ∈ Set.Icc (0:ℝ) 1,
      beta a (mean q) (secondMoment q) t ≤ 1+(B:ℝ)*t+(A:ℝ)*t^2) :
    (∫ t in (0:ℝ)..1, t*directMajorant q a t) ≤
      (m:ℝ)*Real.sqrt (secondMoment q)*
        ((L:ℝ)/2*(weightedBetaIntegral A B k:ℝ) +
          1/(2*(L:ℝ))*(weightedBetaIntegral A B (k+1):ℝ)) := by
  let P := fun t : ℝ => 1+(B:ℝ)*t+(A:ℝ)*t^2
  let s := secondMoment q
  let C := (m:ℝ)*Real.sqrt s
  have hs : 0 ≤ s := QuadraticTangZhang.secondMoment_nonneg q
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg m) (Real.sqrt_nonneg _)
  have Csq : C^2 = (m:ℝ)^2*s := by dsimp [C]; rw [mul_pow,Real.sq_sqrt hs]
  have hLr : 0 < (L:ℝ) := by exact_mod_cast hL
  have point (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      directMajorant q a t ≤ C*((L:ℝ)/2*(P t)^k + 1/(2*(L:ℝ))*(P t)^(k+1)) := by
    have hb := beta_nonneg hm q a t
    have hp : 0 ≤ P t := hb.trans (hβ t ht)
    let v := ((L:ℝ) + P t/L)/2
    have hv : 0 ≤ v := by dsimp [v]; positivity
    have hv2 : P t ≤ v^2 := by
      have he : (L:ℝ)*(P t/L) = P t := by field_simp
      dsimp [v]
      nlinarith only [he,sq_nonneg ((L:ℝ)-P t/L)]
    have major := direct_majorant_square hm q hq a t
    have hi := pow_le_pow_left₀ hb (hβ t ht) (m-1)
    have hsq : (directMajorant q a t)^2 ≤ C^2*(P t)^(m-1) := by
      rw [Csq]
      calc
        _ ≤ _ := major
        _ ≤ _ := by
          convert mul_le_mul_of_nonneg_left hi (mul_nonneg (sq_nonneg (m:ℝ)) hs) using 1 <;> ring
    have dom : directMajorant q a t ≤ C*(P t)^k*v := by
      apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0)
        (mul_nonneg (mul_nonneg hC (pow_nonneg hp k)) hv)
      rw [hdeg,pow_succ,Nat.mul_comm 2 k,pow_mul] at hsq
      rw [mul_pow,mul_pow]
      exact hsq.trans (by simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hv2 (mul_nonneg (sq_nonneg C) (sq_nonneg ((P t)^k))))
    convert dom using 1
    dsimp [v]
    rw [pow_succ]
    field_simp
    ring
  have hI : (∫ t in (0:ℝ)..1, t*directMajorant q a t) ≤
      ∫ t in (0:ℝ)..1, C*((L:ℝ)/2*(t*(P t)^k) + 1/(2*(L:ℝ))*(t*(P t)^(k+1))) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact (by unfold directMajorant; fun_prop : Continuous _).intervalIntegrable _ _
    · exact (by dsimp [P]; fun_prop : Continuous _).intervalIntegrable _ _
    · intro t ht
      convert mul_le_mul_of_nonneg_left (point t ht) ht.1 using 1 <;> ring
  have il : Continuous (fun t : ℝ => (L:ℝ)/2*(t*(P t)^k)) := by dsimp [P]; fun_prop
  have ir : Continuous (fun t : ℝ => 1/(2*(L:ℝ))*(t*(P t)^(k+1))) := by dsimp [P]; fun_prop
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (il.intervalIntegrable _ _) (ir.intervalIntegrable _ _)] at hI
  simp only [intervalIntegral.integral_const_mul,P,weightedBetaIntegral_eq] at hI
  exact hI

end Borcea
