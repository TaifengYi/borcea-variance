import Borcea.CriticalBudget
import BorceaVariance.Integral.Majorants
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace Borcea

/-- A power between one and two remains convex after subtraction of the
largest uniform quadratic curvature correction on the radius-R disk. -/
theorem corrected_rpow_convex {R e : ℝ} (hR : 0 < R) (he : 1 < e) (he2 : e ≤ 2) :
    ConvexOn ℝ (Metric.closedBall (0:ℂ) R)
      (fun z => ‖z‖^e - (e*(e-1)/2*R^(e-2))*‖z‖^2) := by
  let K := e*(e-1)/2*R^(e-2)
  let g := fun r : ℝ => r^e - K*r^2
  let g' := fun r : ℝ => e*r^(e-1) - (2*K)*r
  let g'' := fun r : ℝ => e*(e-1)*(r^(e-2)-R^(e-2))
  let D := Set.Icc 0 R
  have hpos : 0 < e := by linarith
  have hcont : ContinuousOn g D :=
    ((Real.continuous_rpow_const hpos.le).sub (continuous_const.mul (continuous_id.pow 2))).continuousOn
  have interior_pos (r : ℝ) (hr : r ∈ interior D) : 0 < r ∧ r < R := by
    simpa [D, interior_Icc] using hr
  have first (r : ℝ) (hr : r ∈ interior D) : HasDerivWithinAt g (g' r) (interior D) r := by
    have d := Real.hasDerivAt_rpow_const (x := r) (p := e) (Or.inl (interior_pos r hr).1.ne')
    have d2 := (hasDerivAt_pow 2 r).const_mul K
    convert (d.sub d2).hasDerivWithinAt using 1 <;> first | rfl | (dsimp [g']; ring)
  have second (r : ℝ) (hr : r ∈ interior D) : HasDerivWithinAt g' (g'' r) (interior D) r := by
    have d := (Real.hasDerivAt_rpow_const (x := r) (p := e-1)
      (Or.inl (interior_pos r hr).1.ne')).const_mul e
    have d2 := (hasDerivAt_id r).const_mul (2*K)
    convert (d.sub d2).hasDerivWithinAt using 1 <;> first | rfl | (dsimp [g'',K]; ring_nf)
  have cmp (r : ℝ) (hr : r ∈ interior D) : R^(e-2) ≤ r^(e-2) :=
    Real.rpow_le_rpow_of_nonpos (interior_pos r hr).1 (interior_pos r hr).2.le (by linarith)
  have convex := convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc (0:ℝ) R)
    hcont first second (fun r hr => mul_nonneg (mul_nonneg hpos.le (sub_nonneg.mpr he.le))
      (sub_nonneg.mpr (cmp r hr)))
  have mono : MonotoneOn g D := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0:ℝ) R) hcont first
    intro r hr
    have pos := (interior_pos r hr).1
    have eqp : r^(e-1) = r^(e-2)*r := by
      rw [← Real.rpow_add_one pos.ne']; congr 1; ring
    have h1 : (e-1)*R^(e-2) ≤ R^(e-2) := by
      simpa using mul_le_mul_of_nonneg_right (show e-1 ≤ 1 by linarith) (Real.rpow_nonneg hR.le (e-2))
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h1.trans (cmp r hr)) hpos.le) pos.le
    dsimp [g', K]
    rw [eqp]
    linarith only [h2]
  have cb := convex_closedBall (0:ℂ) R
  refine ⟨cb, ?_⟩
  intro x hx y hy a b ha hb hab
  have mem {z : ℂ} (h : z ∈ Metric.closedBall 0 R) : ‖z‖ ∈ D :=
    ⟨norm_nonneg _, by simpa only [Metric.mem_closedBall, dist_zero_right] using h⟩
  exact (mono (mem (cb hx hy ha hb hab)) (convex.1 (mem hx) (mem hy) ha hb hab)
    ((convexOn_norm cb).2 hx hy ha hb hab)).trans (convex.2 (mem hx) (mem hy) ha hb hab)

/-- Curvature correction for the sharp critical 19/13 moment at the
33/20 endpoint, with the actual ordinary second moment. -/
theorem sharp_critical_budget {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) (c : ℂ)
    (hz : ∑ i, z i = 0) (hc : ∑ i, ‖z i-c‖^(33/20:ℝ) ≤ n) :
    let U := (∑ i, ‖z i‖^2) / (n:ℝ)
    (((rootPoly z).derivative.roots.map (fun w => ‖w‖^(19/13:ℝ))).sum) / (n-1:ℝ)
      ≤ 1-(57/169 * (n:ℝ)^(-(7/19):ℝ))*U/(n-1:ℝ) := by
  have hnR : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn0 : 0 < (n:ℝ) := by linarith
  have ordinary := MomentCertificate.sharpCenteredMoment_budget z c hz hc
  let R := (n:ℝ)^(13/19:ℝ)
  have hR : 0 < R := Real.rpow_pos_of_pos hn0 _
  have hbound (i : Fin n) : ‖z i‖ ≤ R := by
    dsimp [R]
    rw [show (13/19:ℝ)=(19/13:ℝ)⁻¹ by norm_num]
    apply (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) hn0.le (by norm_num)).2
    exact (Finset.single_le_sum (fun j _ => Real.rpow_nonneg (norm_nonneg (z j)) (19/13:ℝ))
      (Finset.mem_univ i)).trans ordinary
  have h := critical_convex_average hn z (corrected_rpow_convex (e := 19/13) hR (by norm_num) (by norm_num))
    (fun i => by simpa using hbound i) (by simpa using hR.le) (by norm_num)
  have roots := rootPoly_roots_eq z
  have gap := critical_quadratic_gap hn z (by simp [roots,List.sum_ofFn,hz])
  simp [roots,List.map_ofFn,List.sum_ofFn,Function.comp_def] at gap
  let K := (57/169:ℝ)*(n:ℝ)^(-(7/19):ℝ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have K_eq : (19/13:ℝ)*(19/13-1)/2*R^((19/13:ℝ)-2) = K := by
    dsimp [K,R]; rw [← Real.rpow_mul hn0.le]; norm_num
  rw [K_eq] at h
  have split (s : Multiset ℂ) :
      (s.map (fun w => ‖w‖^(19/13:ℝ) - K*‖w‖^2)).sum =
      (s.map (fun w => ‖w‖^(19/13:ℝ))).sum - K*(s.map (fun w => ‖w‖^2)).sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring
  rw [split, Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div, sub_div] at h
  dsimp only
  change _ ≤ 1 - K*_/_
  simp only [mul_div_assoc] at h ⊢
  change _ ≤ _ - K * ((∑ i, ‖z i‖^2) / (n:ℝ)) at h
  have hgap := mul_le_mul_of_nonneg_left gap hK
  rw [mul_sub] at hgap
  have ho : (∑ i, ‖z i‖^(19/13:ℝ))/(n:ℝ) ≤ 1 := (div_le_one hn0).2 ordinary
  linarith only [hgap,h,ho]

open BorceaVariance

private theorem factor_mean_holder {m : ℕ} (hm : 0 < m) (a : ℝ) (ζ : Fin m → ℂ)
    (hfar : ∀ j, 1 ≤ ‖(a:ℂ)-ζ j‖) :
    let q := reciprocalFamily a ζ
    factorMean q a 1 ≤ ((∑ j, ‖ζ j‖^(19/13:ℝ))/(m:ℝ))^(13/19:ℝ) *
      (secondMoment q)^(6/19:ℝ) := by
  let q := reciprocalFamily a ζ
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hne (j : Fin m) : (a:ℂ)-ζ j ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (hfar j))
  have hq (j : Fin m) : ‖q j‖ ≤ 1 := by
    change ‖((a:ℂ)-ζ j)⁻¹‖ ≤ 1
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (hfar j)
  have he (j : Fin m) : (1:ℂ)-(a:ℂ)*q j = -(ζ j*q j) := by
    change (1:ℂ)-(a:ℂ)*reciprocalFamily a ζ j = -(ζ j*reciprocalFamily a ζ j)
    linear_combination reciprocal_product_identity a ζ hne j
  have hc : (19/13:ℝ).HolderConjugate (19/6:ℝ) := by constructor <;> norm_num
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hc
    (fun (j : Fin m) _ => norm_nonneg (ζ j)) (fun (j : Fin m) _ => norm_nonneg (q j))
  have hsq (j : Fin m) : ‖q j‖^(19/6:ℝ) ≤ ‖q j‖^2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) (hq j) (by norm_num) (by norm_num)
  have hqsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hsq j)
  rw [sum_sq_eq_card_mul_secondMoment hm q] at hqsum
  have hqscale := Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _)
    hqsum (by norm_num : (0:ℝ) ≤ 6/19)
  norm_num at h
  have hs := h.trans (mul_le_mul_of_nonneg_left hqscale (by positivity))
  change factorMean q a 1 ≤ _
  unfold factorMean
  simp only [Complex.ofReal_one,mul_one,he,norm_neg,norm_mul]
  rw [div_le_iff₀ hp,Real.div_rpow (by positivity) hp.le]
  rw [Real.mul_rpow hp.le (QuadraticTangZhang.secondMoment_nonneg q)] at hs
  have hmfac : (m:ℝ)^(13/19:ℝ)*(m:ℝ)^(6/19:ℝ) = m := by
    rw [← Real.rpow_add hp]; norm_num
  convert hs using 1
  have hden := (Real.rpow_pos_of_pos hp (13/19:ℝ)).ne'
  field_simp [hden]
  linear_combination (∑ j, ‖ζ j‖^(19/13:ℝ))^(13/19:ℝ)*(secondMoment q)^(6/19:ℝ)* -hmfac

theorem sharp_factor_mean_33_20 {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) (c : ℂ)
    (hz : ∑ i, z i = 0) (hc : ∑ i, ‖z i-c‖^(33/20:ℝ) ≤ n)
    (a : ℝ) (ζ : Fin (n-1) → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    (hf : ∀ j, 1 ≤ ‖(a:ℂ)-ζ j‖) :
    let U := (∑ i, ‖z i‖^2)/(n:ℝ)
    let q := reciprocalFamily a ζ
    factorMean q a 1 ≤ (1-(3/13*(n:ℝ)^(-(7/19):ℝ))*U/((n:ℝ)-1)) *
      (1-(6/19)*(1-secondMoment q)) := by
  let q := reciprocalFamily a ζ
  let U := (∑ i, ‖z i‖^2)/(n:ℝ)
  let d := (57/169*(n:ℝ)^(-(7/19):ℝ))*U/((n:ℝ)-1)
  have h := sharp_critical_budget hn z c hz hc
  rw [← hζ] at h
  simp only [Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn,Function.comp_def] at h
  have hcst : 0 ≤ (∑ j, ‖ζ j‖^(19/13:ℝ))/((n:ℝ)-1) :=
    div_nonneg (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _) (by
      have : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      linarith)
  change _ ≤ 1-d at h
  have ht := (Real.rpow_le_rpow hcst h (by norm_num : (0:ℝ) ≤ 13/19))
  have hb := rpow_one_add_le_one_add_mul_self (s := -d) (by linarith)
    (by norm_num : (0:ℝ) ≤ 13/19) (by norm_num)
  rw [← sub_eq_add_neg] at hb
  have hs := QuadraticTangZhang.secondMoment_nonneg q
  have hs' := rpow_one_add_le_one_add_mul_self (s := secondMoment q-1) (by linarith)
    (by norm_num : (0:ℝ) ≤ 6/19) (by norm_num)
  rw [add_sub_cancel] at hs'
  have base := factor_mean_holder (by omega : 0 < n-1) a ζ hf
  dsimp only at base ⊢
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at base
  have hh := mul_le_mul (ht.trans hb) hs' (Real.rpow_nonneg hs (6/19:ℝ))
    ((Real.rpow_nonneg hcst (13/19:ℝ)).trans (ht.trans hb))
  refine base.trans (hh.trans_eq ?_)
  dsimp [d,U,q]; ring

theorem factor_mean_le_reciprocal_power {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) (c : ℂ)
    (hz : ∑ i, z i = 0) (hc : ∑ i, ‖z i-c‖^(33/20:ℝ) ≤ n)
    (a : ℝ) (ζ : Fin (n-1) → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    (hf : ∀ j, 1 ≤ ‖(a:ℂ)-ζ j‖) :
    factorMean (reciprocalFamily a ζ) a 1 ≤ (secondMoment (reciprocalFamily a ζ))^(6/19:ℝ) := by
  have h := sharp_critical_budget hn z c hz hc
  rw [← hζ] at h
  simp only [Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn,Function.comp_def] at h
  have ha : 0 ≤ (n:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  have hu : 0 ≤ (∑ i, ‖z i‖^2)/(n:ℝ) := by positivity
  have hd := div_nonneg (mul_nonneg (by positivity : 0 ≤ 57/169*(n:ℝ)^(-(7/19):ℝ)) hu) ha
  have hb := factor_mean_holder (by omega : 0 < n-1) a ζ hf
  dsimp only at hb h
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at hb
  have hx : ((∑ i, ‖ζ i‖^(19/13:ℝ))/((n:ℝ)-1))^(13/19:ℝ) ≤ 1 :=
    Real.rpow_le_one (div_nonneg (by positivity) ha) (by linarith) (by norm_num)
  have hs := Real.rpow_nonneg (QuadraticTangZhang.secondMoment_nonneg (reciprocalFamily a ζ)) (6/19:ℝ)
  exact hb.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hx hs)

end Borcea
