import Borcea.LargeDegree
import BorceaVariance.Integral.DirectTest
import BorceaVariance.Integral.LinearIntegral

/-! Direct primitive exclusions from the 33/20 checker. The polynomial
identity, factor means and beta integral use Teng Zhang's public development
named in the project README. The deleted-factor estimate keeps the linear
decay used by test 10 of the source. -/

namespace Borcea
open Polynomial MeasureTheory BorceaVariance
open scoped BigOperators

/-- First integral identity in the actual ordinary and critical coordinates,
including the case of a mark at zero. -/
theorem physical_origin_identity {m : ℕ} (z : Fin (m+1) → ℂ) (i : Fin (m+1))
    {a : ℝ} (ha : z i = (a:ℂ)) (hd : (rootPoly z).derivative.eval (z i) ≠ 0)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots) :
    ((m+1:ℕ):ℂ) * (∫ t in (0:ℝ)..1, originProduct (reciprocalFamily a ζ) a t) =
      (-1)^m * jointProduct (fun k => z (i.succAbove k)) (reciprocalFamily a ζ) := by
  let s : Multiset ℂ := (List.ofFn (fun k => z (i.succAbove k)) : List ℂ)
  let P := rootPoly z
  have hdeg : P.natDegree = m+1 := by simp [P,rootPoly]
  have hmono : P.Monic := Polynomial.monic_prod_X_sub_C z _
  have hp : P = (X-C (a:ℂ))*(s.map (fun w => X-C w)).prod := by
    simp only [P,rootPoly,Fin.prod_univ_succAbove (fun k => X-C (z k)) i, ha,
      s,Multiset.map_coe,List.map_ofFn,Multiset.prod_coe,List.prod_ofFn,Function.comp_def]
  have hroot : P.eval (a:ℂ) = 0 := by rw [hp]; simp
  rw [ha] at hd
  have h := BorceaVariance.origin_identity_multiset (n := m+1) (p := P) (a := (a:ℂ))
    (c := 1) (z := s) (q := QuadraticTangZhang.criticalReciprocals P (a:ℂ))
    one_ne_zero (by simp [s]) (QuadraticTangZhang.criticalReciprocals_ne_zero _ _ hd)
    hroot (by simpa using hp) (by simpa only [hdeg,hmono.leadingCoeff,mul_one] using
      QuadraticTangZhang.criticalReciprocals_factorization P (a:ℂ))
  simpa [s,P,QuadraticTangZhang.criticalReciprocals, ← hζ, reciprocalFamily,
    originProduct,QuadraticTangZhang.originProduct,List.map_ofFn,List.prod_ofFn,
    jointProduct,mul_assoc,mul_comm,mul_left_comm] using h

private theorem deleted_linear_bound {m : ℕ} (hm : 2 ≤ m) (q : Fin m → ℂ) (a : ℝ)
    {κ t : ℝ} (hκ : factorMean q a 1 ≤ κ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    directMajorant q a t ≤ (m:ℝ)*secondMoment q*
      (1-(1-κ-κ/((m:ℝ)-1))*t)^(m-1) := by
  classical
  let f := fun k => (1:ℂ)-(a:ℂ)*(t:ℂ)*q k
  let b := fun k => (1-t)+t*‖(1:ℂ)-(a:ℂ)*q k‖
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1 : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  have bk (k : Fin m) : ‖f k‖ ≤ b k := by
    have e : f k = ((1-t:ℝ):ℂ)+(t:ℂ)*((1:ℂ)-(a:ℂ)*q k) := by dsimp [f]; push_cast; ring
    rw [e]
    simpa only [b,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,
      abs_of_nonneg (sub_nonneg.mpr ht1)] using
      norm_add_le ((1-t:ℝ):ℂ) ((t:ℂ)*((1:ℂ)-(a:ℂ)*q k))
  have hs : (∑ k, ‖(1:ℂ)-(a:ℂ)*q k‖) ≤ κ*m := by
    simpa [factorMean,div_le_iff₀ hm0] using hκ
  have htSum := mul_le_mul_of_nonneg_left hs ht
  apply weighted_deleted_product_bound (by omega) q
  intro j
  let D := Finset.univ.erase j
  have card : D.card = m-1 := by simp [D]
  have cardR : (D.card:ℝ) = (m:ℝ)-1 := by rw [card,Nat.cast_sub (by omega : 1 ≤ m)]; simp
  have sumlt := Finset.sum_le_sum (s := D) (fun k _ => bk k)
  have es := Finset.sum_erase_add Finset.univ b (Finset.mem_univ j)
  change (∑ k ∈ D, b k) + b j = _ at es
  simp only [b,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum] at es
  have sj : (∑ k ∈ D, ‖f k‖) ≤ (m:ℝ)*(1-t) - (1-t) + t*(κ*m) := by
    simp only [b,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at sumlt
    nlinarith [mul_nonneg ht (norm_nonneg ((1:ℂ)-(a:ℂ)*q j))]
  have hrew : (m:ℝ)*(1-t) - (1-t) + t*(κ*m) =
      ((m:ℝ)-1)*(1-(1-κ-κ/((m:ℝ)-1))*t) := by field_simp [hm1.ne']; ring
  rw [hrew] at sj
  have sj' : (∑ k ∈ D, ‖f k‖) ≤ (D.card:ℝ)*(1-(1-κ-κ/((m:ℝ)-1))*t) := by rwa [cardR]
  have cn : 0 < (D.card:ℝ) := cardR ▸ hm1
  have nn := nonneg_of_mul_nonneg_right
    ((Finset.sum_nonneg (s := D) (fun k _ => norm_nonneg (f k))).trans sj') cn
  simpa only [card] using norm_prod_le_first_moment D (by rw [card]; omega) f nn sj'

/-- Test 10's exact integral estimate, with the reciprocal mean square
appearing only once and without an omission-constant loss. -/
theorem direct_linear_remainder {m : ℕ} (hm : 2 ≤ m) (q : Fin m → ℂ) (a : ℝ)
    {κ : ℝ} (hκ : factorMean q a 1 ≤ κ) (hγ : 0 < 1-κ-κ/((m:ℝ)-1)) :
    (∫ t in (0:ℝ)..1, t*directMajorant q a t) ≤
      secondMoment q/((1-κ-κ/((m:ℝ)-1))^2*((m:ℝ)+1)) := by
  let γ := 1-κ-κ/((m:ℝ)-1)
  have hmR : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hκ0 := (factorMean_nonneg q a 1).trans hκ
  have hγ1 : γ ≤ 1 := by dsimp [γ]; linarith [div_nonneg hκ0 (sub_nonneg.mpr hm1)]
  have hI : (∫ t in (0:ℝ)..1, t*directMajorant q a t) ≤
      ∫ t in (0:ℝ)..1, ((m:ℝ)*secondMoment q)*(t*(1-γ*t)^(m-1)) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact (by unfold directMajorant; fun_prop : Continuous _).intervalIntegrable 0 1
    · exact (by fun_prop : Continuous _).intervalIntegrable 0 1
    · intro t ht
      convert mul_le_mul_of_nonneg_left (deleted_linear_bound hm q a hκ ht.1 ht.2) ht.1
        using 1 <;> first | rfl | ring
  rw [intervalIntegral.integral_const_mul] at hI
  refine hI.trans ((mul_le_mul_of_nonneg_left (integral_linear_power_upper (m-1) hγ hγ1)
    (mul_nonneg hmR.le (QuadraticTangZhang.secondMoment_nonneg q))).trans_eq ?_)
  rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
  rw [sub_add_cancel,show (m:ℝ)-1+2 = (m:ℝ)+1 by ring]
  field_simp [hmR.ne',hγ.ne',(by positivity : (m:ℝ)+1 ≠ 0)]

/-- Joint ordinary/critical product appearing in the direct and centered rules. -/
theorem physical_joint_product_bound {m : ℕ} (hm : 0 < m)
    (z : Fin (m+1) → ℂ) (i : Fin (m+1)) {a : ℝ} (ha : z i = (a:ℂ))
    (q : Fin m → ℂ) {M : ℝ} (hM : ∏ j, ‖z j‖ ≤ M) :
    ‖(a:ℂ)*mean q*jointProduct (fun k => z (i.succAbove k)) q‖ ≤
      M*‖mean q‖*(Real.sqrt (secondMoment q))^m := by
  let J := jointProduct (fun k => z (i.succAbove k)) q
  let s := secondMoment q
  have hmpos : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hs0 : 0 ≤ s := QuadraticTangZhang.secondMoment_nonneg q
  have ps := QuadraticTangZhang.prod_norm_sq_le_mean Finset.univ q
  simp only [Finset.card_univ,Fintype.card_fin,sum_sq_eq_card_mul_secondMoment (show 0 < m by omega) q,
    mul_div_cancel_left₀ _ hmpos.ne',norm_prod] at ps
  have pq : (∏ j, ‖q j‖) ≤ (Real.sqrt s)^m := by
    have he : ((Real.sqrt s)^m)^2 = s^m := by rw [← pow_mul, Nat.mul_comm, pow_mul,Real.sq_sqrt hs0]
    rw [← he] at ps
    nlinarith [pow_nonneg (Real.sqrt_nonneg s) m]
  have hz := Fin.prod_univ_succAbove (fun j => ‖z j‖) i
  rw [ha] at hz
  calc
    _ = (∏ j, ‖z j‖)*‖mean q‖*(∏ j, ‖q j‖) := by
      simp only [jointProduct,norm_mul,norm_prod,hz]; ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hM (norm_nonneg _)) pq
      (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
      (mul_nonneg ((Finset.prod_nonneg (fun _ _ => norm_nonneg _)).trans hM) (norm_nonneg _))

/-- The first endpoint estimate, with the exact direct-majorant integral. -/
theorem direct_physical_integral_bound {m : ℕ} (hm : 0 < m)
    (z : Fin (m+1) → ℂ) (i : Fin (m+1)) {a : ℝ} (ha : z i = (a:ℂ))
    (hd : (rootPoly z).derivative.eval (z i) ≠ 0) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    {κ M : ℝ} (hκ : factorMean (reciprocalFamily a ζ) a 1 ≤ κ)
    (hM : ∏ j, ‖z j‖ ≤ M) :
    let q := reciprocalFamily a ζ
    let s := secondMoment q
    1 ≤ κ^m + ((m:ℝ)/((m:ℝ)+1))*(M*‖mean q‖*(Real.sqrt s)^m) +
      a^2*(∫ t in (0:ℝ)..1, t*directMajorant q a t) := by
  let q := reciprocalFamily a ζ
  let J := jointProduct (fun k => z (i.succAbove k)) q
  have hj := physical_joint_product_bound hm z i ha q hM
  have ht := direct_integral_test (by omega : 0 < m) q a J (physical_origin_identity z i ha hd ζ hζ) hκ hj
  simpa only [Nat.cast_add,Nat.cast_one] using ht

/-- The linear-deletion exclusion on the physical complex root tuple. -/
theorem direct_linear_physical_test {m : ℕ} (hm : 2 ≤ m)
    (z : Fin (m+1) → ℂ) (i : Fin (m+1)) {a : ℝ} (ha : z i = (a:ℂ))
    (hd : (rootPoly z).derivative.eval (z i) ≠ 0) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    {κ M : ℝ} (hκ : factorMean (reciprocalFamily a ζ) a 1 ≤ κ)
    (hγ : 0 < 1-κ-κ/((m:ℝ)-1)) (hM : ∏ j, ‖z j‖ ≤ M) :
    let q := reciprocalFamily a ζ
    let s := secondMoment q
    1 ≤ κ^m + ((m:ℝ)/((m:ℝ)+1))*(M*‖mean q‖*(Real.sqrt s)^m) +
      a^2*s/((1-κ-κ/((m:ℝ)-1))^2*((m:ℝ)+1)) := by
  have ht := direct_physical_integral_bound (by omega : 0 < m) z i ha hd ζ hζ hκ hM
  have hr := mul_le_mul_of_nonneg_left (direct_linear_remainder hm _ a hκ hγ) (sq_nonneg a)
  exact ht.trans (add_le_add_right (by simpa only [mul_div_assoc] using hr) _)

end Borcea
