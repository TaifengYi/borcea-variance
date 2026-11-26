import Borcea.DirectPrimitive
import BorceaVariance.SmallDegree.CoefficientTest
import Mathlib.Analysis.SpecificLimits.Normed

namespace Borcea.FiniteExclusions
open BorceaVariance

private theorem binomial_row_bound {d : ℝ} (hd : 0 ≤ d) (hd1 : d < 1) (k p : ℕ) :
    integralPowerSum k p d ≤ 1/(1-d)^(k+1) := by
  have hs := hasSum_choose_mul_geometric_of_norm_lt_one k
    (show ‖d‖ < 1 by rwa [Real.norm_eq_abs, abs_of_nonneg hd])
  simpa only [integralPowerSum,Nat.add_comm k] using
    sum_le_hasSum (Finset.range (p+1)) (fun _ _ => by positivity) hs

/-- Geometric summation of the entire centered coefficient error. The
factor of the variance at order two is kept outside both series. -/
theorem centered_coefficient_sum_bound {m : ℕ} (hm : 2 ≤ m) {a v b d : ℝ}
    (ha : 0 ≤ a) (hv : 0 ≤ v) (hb : 0 ≤ b) (hbv : a^2*v ≤ b^2)
    (hd : 0 ≤ d) (hd1 : d < 1) (hy : b/(1-d)<1) :
    (∑ k ∈ Finset.Ico 2 (m+1),
      (a^2*v*((k:ℝ)-1)/((m:ℝ)-1))^((k:ℝ)/2) * integralPowerSum k (m-k) d) ≤
      (a^2*v)/(((m:ℝ)-1)*(1-d)^3*(1-b/(1-d))^2) := by
  let y := b/(1-d)
  let K := (a^2*v)/(((m:ℝ)-1)*(1-d)^3)
  have hmR : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  have hc : 0 < 1-d := sub_pos.mpr hd1
  have hK : 0 ≤ K := div_nonneg (mul_nonneg (sq_nonneg a) hv) (by positivity)
  have hy0 : 0 ≤ y := div_nonneg hb hc.le
  rw [Finset.sum_Ico_eq_sum_range]
  have term (j : ℕ) (hj : j ∈ Finset.range (m+1-2)) :
      (a^2*v*(((2+j:ℕ):ℝ)-1)/((m:ℝ)-1))^(((2+j:ℕ):ℝ)/2) *
        integralPowerSum (2+j) (m-(2+j)) d ≤ K*(((j:ℝ)+1)*y^j) := by
    let t := a^2*v*((j:ℝ)+1)/((m:ℝ)-1)
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hj' : (j:ℝ)+1 ≤ (m:ℝ)-1 := by
      have hjn := Finset.mem_range.mp hj
      have hjm : (j+2:ℕ) ≤ m := by omega
      have h : (j:ℝ)+2 ≤ m := by exact_mod_cast hjm
      linarith
    have ht' : t ≤ b^2 := by
      apply le_trans _ hbv
      apply (div_le_iff₀ hmR).mpr
      exact mul_le_mul_of_nonneg_left hj' (mul_nonneg (sq_nonneg a) hv)
    have hsqrt : Real.sqrt t ≤ b := (Real.sqrt_le_left hb).2 ht'
    have hrpow : t^(((2+j:ℕ):ℝ)/2) = t*(Real.sqrt t)^j := by
      rw [← Real.rpow_natCast (Real.sqrt t), Real.sqrt_eq_rpow, ← Real.rpow_mul ht]
      conv_rhs => lhs; rw [← Real.rpow_one t]
      rw [← Real.rpow_add_of_nonneg ht (by norm_num) (by positivity)]
      congr 1
      push_cast
      ring
    have hcst : (((2+j:ℕ):ℝ)-1) = (j:ℝ)+1 := by push_cast; ring
    rw [hcst]
    change t^_ * _ ≤ _
    rw [hrpow]
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg t) hsqrt j) ht
    apply (mul_le_mul h1 (binomial_row_bound hd hd1 _ _)
      (Finset.sum_nonneg fun _ _ => by positivity) (by positivity : 0 ≤ t*b^j)).trans
    dsimp [t,K,y]
    rw [show 2+j+1 = 3+j by omega, pow_add, div_pow]
    apply le_of_eq
    field_simp
    <;> ring
  have hsum := Finset.sum_le_sum term
  have hseries := binomial_row_bound hy0 hy 1 (m-2)
  simp only [integralPowerSum, Nat.choose_one_right, Nat.cast_add, Nat.cast_one] at hseries
  rw [← Finset.mul_sum] at hsum
  have hmidx : m+1-2=m-2+1 := by omega
  rw [hmidx] at hsum ⊢
  simp only [add_comm (1:ℝ)] at hseries
  refine hsum.trans ((mul_le_mul_of_nonneg_left hseries hK).trans_eq ?_)
  change (_ / _) * (1 / (1-y)^2) = _ / (_ * (1-y)^2)
  rw [div_mul_div_comm, mul_one]

/-- A single strict rational comparison excludes a whole box of centered
configurations, without summing one coefficient per degree. -/
theorem centered_coefficient_exclusion {m : ℕ} (hm : 2 ≤ m)
    (z : Fin (m+1) → ℂ) (i : Fin (m+1)) {a : ℝ} (ha : 0 ≤ a)
    (hi : z i = (a:ℂ)) (hreg : (rootPoly z).derivative.eval (z i) ≠ 0)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) =
      (rootPoly z).derivative.roots) (hM : ∏ j, ‖z j‖ ≤ 1)
    {A V w b d : ℝ} (hA : a ≤ A) (hV : 0 ≤ V)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hd1 : d < 1) (hy : b/(1-d)<1)
    (hVw : V*w ≤ d^2) (hbw : A^2*w ≤ b^2)
    (hnum : 2*V*d^(m-1)+2*A^3/(((m:ℝ)-1)*(1-d)^3*(1-b/(1-d))^2) < 1) :
    let q := reciprocalFamily a ζ
    secondMoment q ≤ 1 → ‖mean q‖ < 1 → centeredVariance q ≤ w →
    ‖(1:ℂ)-(a:ℂ)*mean q‖^2 ≤ V*centeredVariance q → False := by
  intro q hs hr hv hδ
  let v := centeredVariance q
  let D := ‖(1:ℂ)-(a:ℂ)*mean q‖
  let den := ((m:ℝ)-1)*(1-d)^3*(1-b/(1-d))^2
  have hmR : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hv0 : 0 ≤ v := centeredVariance_nonneg (by omega) q
  have hA0 := ha.trans hA
  have hD0 : 0 ≤ D := norm_nonneg _
  have hD : D ≤ d := by
    have hsq := hδ.trans ((mul_le_mul_of_nonneg_left hv hV).trans hVw)
    change D^2 ≤ d^2 at hsq
    nlinarith only [hsq, hD0,hd]
  have hpow : D^(m+1) ≤ (V*d^(m-1))*v := by
    rw [show m+1 = 2+(m-1) by omega, pow_add, mul_right_comm V]
    exact mul_le_mul hδ (pow_le_pow_left₀ hD0 hD _) (pow_nonneg hD0 _) (mul_nonneg hV hv0)
  have hbv : a^2*v ≤ b^2 :=
    (mul_le_mul (pow_le_pow_left₀ ha hA 2) hv hv0 (sq_nonneg A)).trans hbw
  have herr := centered_coefficient_sum_bound hm ha hv0 hb hbv hd hd1 hy
  have hcore := physical_joint_product_bound (by omega : 0<m) z i hi q hM
  have hsq : Real.sqrt (secondMoment q) ≤ 1 := (Real.sqrt_le_left zero_le_one).mpr (by simpa using hs)
  have hc := hcore.trans (show 1*‖mean q‖*(Real.sqrt (secondMoment q))^m ≤ ‖mean q‖ by
    rw [one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (Real.sqrt_nonneg _) hsq))
  have htest := coefficient_integral_test (by omega : 0<m) q ha _
    (physical_origin_identity z i hi hreg ζ hζ) hc (le_rfl : D≤D)
  -- The centered factor uses its actual modulus. Its upper bound d suffices
  -- for the positive binomial coefficients inside the remainder.
  have hmono (k : ℕ) : integralPowerSum k (m-k) D ≤ integralPowerSum k (m-k) d := by
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD0 hD j) (by positivity)
  have hsum := Finset.sum_le_sum (s := Finset.Ico 2 (m+1)) (fun k hk =>
    mul_le_mul_of_nonneg_left (hmono k) (show 0 ≤
      (a^2*v*((k:ℝ)-1)/((m:ℝ)-1))^((k:ℝ)/2) by
      have h1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by have := (Finset.mem_Ico.mp hk).1; omega)
      exact Real.rpow_nonneg (by positivity) _))
  have hden : 0 < den := mul_pos (mul_pos (sub_pos.mpr hmR) (pow_pos (sub_pos.mpr hd1) 3))
    (sq_pos_of_pos (sub_pos.mpr hy))
  have hlast := mul_le_mul_of_nonneg_left (hsum.trans herr) (mul_nonneg ha (norm_nonneg (mean q)))
  have hlast' : a*‖mean q‖*(a^2*v/den) ≤ (A^3/den)*v := by
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hden]
    calc
      _ ≤ a*(a^2*v) := mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right ha hr.le) (mul_nonneg (sq_nonneg _) hv0)
      _ = a^3*v := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hA 3) hv0
  have hcoef : (V*d^(m-1)+A^3/den)*2 < 1 := by
    change 2*V*d^(m-1)+2*A^3/den < 1 at hnum
    linarith only [hnum, show (2*A^3)/den=2*(A^3/den) by ring]
  have coef0 : 0 ≤ V*d^(m-1)+A^3/den := by positivity
  have hvlin : v ≤ 2*(1-‖mean q‖) := by
    change secondMoment q-‖mean q‖^2 ≤ _
    nlinarith only [hs,sq_nonneg (1-‖mean q‖)]
  have hend := (mul_le_mul_of_nonneg_left hvlin coef0).trans_lt
    (by simpa only [← mul_assoc, one_mul] using
      mul_lt_mul_of_pos_right hcoef (sub_pos.mpr hr))
  have hfinal := hlast.trans hlast'
  nlinarith only [htest, hpow, hfinal, hend]

end Borcea.FiniteExclusions
