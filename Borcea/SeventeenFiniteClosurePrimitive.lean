import Borcea.SeventeenFiniteClosure
import Borcea.ExactQuadrature
import Borcea.RootLogRegister
import Borcea.QuadraticNormalization

namespace Borcea.FiniteExclusions

open BorceaVariance MeasureTheory

/-- The exact time integral of the linear envelope. Its closed form costs two
integer powers irrespective of the degree. -/
theorem unit_linear_integral {m : ℕ} (hm : 0 < m) {g : ℝ} (_hg : 0 < g) :
    ((m:ℝ)+1)*(m:ℝ)*g^2*(∫ t in (0:ℝ)..1, t*(1-g*t)^(m-1)) =
      1-(1+(m:ℝ)*g)*(1-g)^m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  let C := -(((k:ℝ)+1)+1)*((k:ℝ)+1)*g^2
  have der (t : ℝ) : HasDerivAt (fun x : ℝ => (1+((k:ℝ)+1)*g*x)*(1-g*x)^(k+1))
      (C*(t*(1-g*t)^k)) t := by
    have dl := ((hasDerivAt_id t).const_mul (((k:ℝ)+1)*g)).const_add 1
    have dp := (((hasDerivAt_id t).const_mul g).const_sub 1).pow (k+1)
    convert dl.mul dp using 1 <;> first | rfl | (dsimp [C]; push_cast; rw [pow_succ]; ring)
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1)
    (fun t _ => der t) ((by fun_prop : Continuous (fun t : ℝ => C*(t*(1-g*t)^k))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at ft
  simp only [mul_zero,sub_zero,one_pow,add_zero,mul_one] at ft
  simp only [Nat.cast_succ,Nat.succ_sub_one]
  dsimp [C] at ft
  rw [Nat.succ_eq_add_one]
  linear_combination -ft

/-- A unit reciprocal bound controls the full direct remainder by one real
linear-envelope integral up to the actual endpoint. -/
theorem unit_direct_remainder {m : ℕ} (hm : 0<m) (q : Fin m → ℂ)
    (hq : ∀ j, ‖q j‖ ≤ 1) (a : ℝ) {g : ℝ} (hg1 : factorMean q a 1 ≤ 1-g) :
    (∫ t in (0:ℝ)..1,t*directMajorant q a t) ≤
      (m:ℝ)*(∫ t in (0:ℝ)..1,t*(1-g*t)^(m-1)) := by
  let F := ∫ t in (0:ℝ)..1,t*(1-g*t)^(m-1)
  change _ ≤ (m:ℝ)*F
  rw [show (m:ℝ)*F = ∫ t in (0:ℝ)..1, (m:ℝ)*(t*(1-g*t)^(m-1)) from
    (intervalIntegral.integral_const_mul ..).symm]
  apply intervalIntegral.integral_mono_on (by norm_num)
  · exact (by unfold directMajorant; fun_prop : Continuous _).intervalIntegrable _ _
  · exact (by fun_prop : Continuous _).intervalIntegrable _ _
  intro t ht
  have b := factorMean_linear_majorant hm q a hg1 ht.1 ht.2
  rw [show 1-(1-g)=g by ring] at b
  have d := (directMajorant_le_first_moment hm q hq a t).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (factorMean_nonneg _ _ _) b (m-1)) (Nat.cast_nonneg _))
  exact (mul_le_mul_of_nonneg_left d ht.1).trans_eq (by ring)

/-- The unit-reciprocal bound with any certified estimate for the physical joint product. -/
theorem unit_primitive_joint {m : ℕ} (hm : 0 < m) (z : Fin (m+1) → ℂ) (i : Fin (m+1))
    {a : ℝ} (hi : z i = (a:ℂ)) (hd : (rootPoly z).derivative.eval (z i) ≠ 0)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    (hf : ∀ j, 1 ≤ ‖(a:ℂ)-ζ j‖) {J g : ℝ}
    (hJ : let q := reciprocalFamily a ζ
          ‖(a:ℂ)*mean q*jointProduct (fun k => z (i.succAbove k)) q‖ ≤ J)
    (hg : 0 < g) (hg1 : factorMean (reciprocalFamily a ζ) a 1 ≤ 1-g) :
    1 ≤ (1-g)^m+((m:ℝ)/((m:ℝ)+1))*J+
      a^2*(1-(1+(m:ℝ)*g)*(1-g)^m)/(((m:ℝ)+1)*g^2) := by
  let q := reciprocalFamily a ζ
  have hq (j : Fin m) : ‖q j‖ ≤ 1 := by
    simp only [q,reciprocalFamily,norm_inv]
    exact inv_le_one_of_one_le₀ (hf j)
  have tube := direct_integral_test hm q a _ (physical_origin_identity z i hi hd ζ hζ) hg1 hJ
  simp only [Nat.cast_add,Nat.cast_one] at tube
  let F := ∫ t in (0:ℝ)..1, t*(1-g*t)^(m-1)
  have hj := unit_direct_remainder hm q hq a hg1
  have hf' := unit_linear_integral hm hg
  change ((m:ℝ)+1)*(m:ℝ)*g^2*F = _ at hf'
  have id : a^2*((m:ℝ)*F) = a^2*(1-(1+(m:ℝ)*g)*(1-g)^m)/(((m:ℝ)+1)*g^2) := by
    rw [← hf']
    field_simp
  exact tube.trans (add_le_add_right ((mul_le_mul_of_nonneg_left hj (sq_nonneg a)).trans_eq id) _)

/-- The unit reciprocal bound retains the integral up to one, including its
upper endpoint contribution when the factor mean is close to one. -/
theorem unit_primitive_test {m : ℕ} (hm : 0 < m) (z : Fin (m+1) → ℂ) (i : Fin (m+1))
    {a : ℝ} (hi : z i = (a:ℂ)) (hd : (rootPoly z).derivative.eval (z i) ≠ 0)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    (hf : ∀ j, 1 ≤ ‖(a:ℂ)-ζ j‖) {M g : ℝ} (hM : ∏ j, ‖z j‖ ≤ M)
    (hg : 0 < g) (hg1 : factorMean (reciprocalFamily a ζ) a 1 ≤ 1-g) :
    let q := reciprocalFamily a ζ
    1 ≤ (1-g)^m + ((m:ℝ)/((m:ℝ)+1))*(M*‖mean q‖*(Real.sqrt (secondMoment q))^m)
      + a^2*(1-(1+(m:ℝ)*g)*(1-g)^m)/(((m:ℝ)+1)*g^2) :=
  unit_primitive_joint hm z i hi hd ζ hζ hf (physical_joint_product_bound hm z i hi _ hM) hg hg1

/-- Bounding the product of the unmarked ordinary radii requires only the
sharp centered moment. It is uniform in the degree. -/
theorem marked_product_le_twice {n : ℕ} (z : Fin n → ℂ) (i : Fin n) (c : ℂ)
    (hc : ∑ j, z j = 0) (hh : ∑ j, ‖z j-c‖^(17/10:ℝ) ≤ n) :
    ∏ j, ‖z j‖ ≤ 2*‖z i‖ := by
  classical
  let D := Finset.univ.erase i
  have hpow := MomentCertificate.seventeenTenths_sharpBudget z c hc hh
  have card : D.card = n-1 := by simp [D]
  have hs : ∑ j ∈ D, ‖z j‖^(11/7:ℝ) ≤ n := by
    apply le_trans _ hpow
    have h := Finset.sum_erase_add Finset.univ (fun j => ‖z j‖^(11/7:ℝ)) (Finset.mem_univ i)
    change (∑ j ∈ D, _) + _ = _ at h
    linarith [Real.rpow_nonneg (norm_nonneg (z i)) (11/7:ℝ)]
  have hp : ∏ j ∈ D, ‖z j‖ ≤ 2 := by
    by_contra! hbad
    have pos (j) (hj : j ∈ D) : 0 < ‖z j‖ := by
      apply lt_of_le_of_ne (norm_nonneg _) _
      intro h
      have hv := Finset.prod_eq_zero hj (f:=fun j => ‖z j‖) h.symm
      linarith
    have hl := Real.log_lt_log (by norm_num : 0 < (2:ℝ)) hbad
    rw [Real.log_prod (fun j hj => (pos j hj).ne')] at hl
    have b := Finset.sum_le_sum (s:=D) (fun j hj => Real.log_le_sub_one_of_pos
      (Real.rpow_pos_of_pos (pos j hj) (11/7:ℝ)))
    simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,card] at b
    have logpow (j) (hj : j ∈ D) : Real.log (‖z j‖^(11/7:ℝ)) = (11/7)*Real.log ‖z j‖ :=
      Real.log_rpow (pos j hj) _
    simp only [Finset.sum_congr rfl logpow,← Finset.mul_sum,Nat.cast_sub (show 1 ≤ n from i.pos),Nat.cast_one] at b
    linarith [Real.log_two_gt_d9]
  have all := Finset.prod_erase_mul (s:=Finset.univ) (f:=fun j => ‖z j‖) (Finset.mem_univ i)
  rw [← all]
  exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)

end Borcea.FiniteExclusions
