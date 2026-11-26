import Borcea.InheritedSmall
import Borcea.DirectPrimitive
import Borcea.ExteriorIntegral

/-! Positive reciprocal drift in the small-mark branch of `finite_cutoff.tex`.
The full direct primitive is evaluated at the geometric median. -/

namespace Borcea
open Polynomial BorceaVariance

/-- Under positive mean drift, a separation at the mark forces a scalar
inequality with no angular or individual reciprocal coordinates remaining. -/
theorem EndpointViolation.scaled_drift_test {m : ℕ} (hm : 2 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1)
    (hvar : a^2*secondMoment (reciprocalFamily a ζ) ≤ b)
    (hdrift : b+a^2*secondMoment (reciprocalFamily a ζ) ≤ 2*a*(mean (reciprocalFamily a ζ)).re)
    {r : ℝ} (hr : 0 < r) (hdelete : 1 ≤ (1/2-r)*b*((m:ℝ)-1)) :
    1 ≤ Real.exp (-((m:ℝ)*b)/2) + a*Real.exp (1-a)*(Real.sqrt (secondMoment (reciprocalFamily a ζ)))^m
      + 1/(r^2*((m:ℝ)*b)) := by
  let q := reciprocalFamily a ζ
  let κ := 1-b/2
  let γ := 1-κ-κ/((m:ℝ)-1)
  let s := secondMoment q
  let M := a*Real.exp (1-a)
  have hmℝ : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hmp : 0 < (m:ℝ) := by linarith
  have hm1 : 0 < (m:ℝ)-1 := by linarith
  have hp := v.radius_pos
  have hk0 : 0 ≤ κ := by dsimp [κ]; linarith
  have hk1 : κ ≤ 1 := by dsimp [κ]; linarith
  have hfar (j : Fin m) : 1 < ‖(a:ℂ)-ζ j‖ := by
    have hmem : ζ j ∈ (rootPoly z).derivative.roots := by rw [← hζ]; simp [List.mem_ofFn]
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (isRoot_of_mem_roots hmem)
  have hs : s ≤ 1 := (secondMoment_reciprocal_lt_one (by omega) a ζ hfar).le
  have hs0 : 0 ≤ s := QuadraticTangZhang.secondMoment_nonneg q
  have hκ : factorMean q a 1 ≤ κ := by
    have hh := factorMean_sq_le_beta (by omega : 0 < m) q a 1
    change _ ≤ beta a (mean q) s 1 at hh
    dsimp [beta] at hh
    change b+a^2*s ≤ 2*a*(mean q).re at hdrift
    dsimp only [κ]
    nlinarith only [hh,hdrift,factorMean_nonneg q a 1,
      hk0,sq_nonneg (b/2),sq_nonneg (factorMean q a 1 - (1-b/2))]
  have hrem : κ/((m:ℝ)-1) ≤ (1/2-r)*b := (div_le_iff₀ hm1).mpr (hk1.trans hdelete)
  have hγ : r*b ≤ γ := by dsimp [γ,κ] at *; linarith
  have hγp : 0 < γ := (mul_pos hr hb).trans_le hγ
  have hM : ∏ j, ‖z j‖ ≤ M := by
    have he := unmarked_product_exterior (by omega : 2 ≤ m+1) z i 0
      (by simpa only [dist_zero_right] using v.total)
    simp only [dist_zero_right,v.mark_eq,Complex.norm_real,Real.norm_of_nonneg hp.le] at he
    rw [← Finset.mul_prod_erase Finset.univ (fun j => ‖z j‖) (Finset.mem_univ i),
      v.mark_eq,Complex.norm_real,Real.norm_of_nonneg hp.le]
    exact mul_le_mul_of_nonneg_left he hp.le
  have hmain := direct_linear_physical_test hm z i v.mark_eq v.simple ζ hζ hκ hγp hM
  change 1 ≤ κ^m + ((m:ℝ)/((m:ℝ)+1))*(M*‖mean q‖*(Real.sqrt s)^m) +
    a^2*s/(γ^2*((m:ℝ)+1)) at hmain
  have hpow : κ^m ≤ Real.exp (-((m:ℝ)*b)/2) := by
    have he : κ ≤ Real.exp (-b/2) := by dsimp [κ]; linarith [Real.add_one_le_exp (-b/2)]
    apply (pow_le_pow_left₀ hk0 he m).trans_eq
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hμ : ‖mean q‖ ≤ 1 := QuadraticTangZhang.norm_meanComplex_le_one (by omega) q hs
  have hM0 : 0 ≤ M := mul_nonneg hp.le (Real.exp_pos _).le
  have hmid : (m:ℝ)/((m:ℝ)+1)*(M*‖mean q‖*(Real.sqrt s)^m) ≤ M*(Real.sqrt s)^m := by
    have hc : (m:ℝ)/((m:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hv := mul_le_mul_of_nonneg_left hμ hM0
    rw [mul_one] at hv
    exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans (by simpa only [one_mul]
      using (mul_le_mul_of_nonneg_right hv (pow_nonneg (Real.sqrt_nonneg _) _)))
  have hlast : a^2*s/(γ^2*((m:ℝ)+1)) ≤ 1/(r^2*((m:ℝ)*b)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hg := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hr.le hb.le) hγ 2) hmp.le
    change a^2*s ≤ b at hvar
    nlinarith only [hg,sq_nonneg γ,mul_le_mul_of_nonneg_right hvar
      (show 0 ≤ r^2*((m:ℝ)*b) by positivity)]
  exact hmain.trans (add_le_add (add_le_add hpow hmid) hlast)

theorem EndpointViolation.positive_drift_test {m : ℕ} (hm : 2 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    (ha : a ≤ 1) (hdrift : a ≤ (mean (reciprocalFamily a ζ)).re)
    {r : ℝ} (hr : 0 < r) (hdelete : 1 ≤ (1/2-r)*a^2*((m:ℝ)-1)) :
    1 ≤ Real.exp (-((m:ℝ)*a^2)/2) + a*Real.exp (1-a) + 1/(r^2*((m:ℝ)*a^2)) := by
  have hfar (j : Fin m) : 1 < ‖(a:ℂ)-ζ j‖ := by
    have hmem : ζ j ∈ (rootPoly z).derivative.roots := by rw [← hζ]; simp [List.mem_ofFn]
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (isRoot_of_mem_roots hmem)
  have hs := (secondMoment_reciprocal_lt_one (by omega) a ζ hfar).le
  have hvar := mul_le_mul_of_nonneg_left hs (sq_nonneg a)
  rw [mul_one] at hvar
  have h := v.scaled_drift_test hm ζ hζ (sq_pos_of_pos v.radius_pos)
    (by simpa using pow_le_pow_left₀ v.radius_pos.le ha 2) hvar
    (by nlinarith only [hvar,mul_le_mul_of_nonneg_left hdrift v.radius_pos.le]) hr hdelete
  apply h.trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  apply mul_le_of_le_one_right (mul_nonneg v.radius_pos.le (Real.exp_pos _).le)
  apply pow_le_one₀ (Real.sqrt_nonneg _)
  exact (Real.sqrt_le_one).mpr hs

private theorem small_positive_decay {x : ℝ} (hx : 12 ≤ x) :
    Real.exp (-x/2) < 1/20 := by
  rw [neg_div,Real.exp_neg,inv_eq_one_div,div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)]
  have h := Real.exp_le_exp.mpr (show 6 ≤ x/2 by linarith)
  rw [show (6:ℝ) = (6:ℕ)*1 by norm_num, Real.exp_nat_mul] at h
  have hh : (2:ℝ)^6 ≤ (Real.exp 1)^6 := pow_le_pow_left₀ (by norm_num)
    (by linarith [Real.add_one_le_exp (1:ℝ)]) _
  norm_num only [Nat.reducePow,show (2:ℝ)^6=64 by norm_num] at hh
  linarith

/-- A positive-drift branch of the all-analytic cutoff argument. All angles
are covered in the one-tenth disk, in every degree at least 5000. -/
theorem EndpointViolation.reciprocal_drift_lt_small {m : ℕ} (hm : 4999 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a ≤ 1/10) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots) :
    (mean (reciprocalFamily a ζ)).re < a := by
  have hmR : (4999:ℝ) ≤ m := by exact_mod_cast hm
  have hp := v.radius_pos
  have hX : 12 ≤ (m:ℝ)*a^2 := by
    by_contra! bad
    have hcost : (∑ j, dist (z j) 0)/(m+1:ℕ) = 1 := by
      simp only [dist_zero_right,v.total,div_self (by positivity : ((m+1:ℕ):ℝ) ≠ 0)]
    have he : Real.exp (8:ℝ) ≤ (m+1:ℕ) := by
      rw [show (8:ℝ)=(8:ℕ)*1 by norm_num,Real.exp_nat_mul]
      apply (pow_le_pow_left₀ (Real.exp_pos _).le (le_of_lt Real.exp_one_lt_d9) 8).trans
      push_cast; norm_num; linarith
    have h₀ : MarkedBound 1 z i := by
      apply markedBound_of_inherited_small (by omega) (b:=a) (L:=8) (by linarith) _ he z i 0
        (by simpa [dist_zero_right] using v.median) _ le_rfl
      · push_cast; rw [add_sub_cancel_right]
        linarith [(div_le_one (by linarith : 0 < (m:ℝ))).mpr (by linarith : 1 ≤ (m:ℝ))]
      · rw [hcost,v.mark_eq]; simp [abs_of_nonneg hp.le]
    obtain ⟨w,hw,hd⟩ := h₀ 0
    simp only [Real.rpow_one,hcost] at hd
    exact (v.outside w hw).not_ge hd
  by_contra! h
  have ha2 := pow_le_pow_left₀ hp.le ha 2
  have htest := v.positive_drift_test (by omega) ζ hζ (by linarith) h (r:=2/5)
    (by norm_num) (by nlinarith)
  have hM : a*Real.exp (1-a) ≤ 3/10 := by
    have := Real.exp_le_exp.mpr (show 1-a ≤ 1 by linarith)
    apply (mul_le_mul ha (this.trans Real.exp_one_lt_three.le) (Real.exp_pos _).le (by norm_num)).trans
    norm_num
  have hR : 1/((2/5:ℝ)^2*((m:ℝ)*a^2)) ≤ 3/5 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith [small_positive_decay hX]

/-- At all degrees from 180, the complete positive-drift packet on the closed
radius shell [2/5,1/2] in the source's angular interval. -/
theorem EndpointViolation.reciprocal_drift_lt_middle {m : ℕ} (hm : 179 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 2/5 ≤ a) (hb : a ≤ 1/2) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots) :
    (mean (reciprocalFamily a ζ)).re < a := by
  have hmR : (179:ℝ) ≤ m := by exact_mod_cast hm
  have hX : 716/25 ≤ (m:ℝ)*a^2 := by
    exact (by norm_num : 716/25 ≤ (179:ℝ)*(2/5)^2).trans (mul_le_mul hmR
      (pow_le_pow_left₀ (by norm_num) ha 2) (by norm_num) (by linarith))
  have hr := pow_le_pow_left₀ v.radius_pos.le hb 2
  by_contra! h
  have htest := v.positive_drift_test (by omega) ζ hζ (by linarith) h (r:=23/50)
    (by norm_num) (by nlinarith)
  have he : Real.exp (1/2:ℝ) < 83/50 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [← Real.exp_nat_mul,show ((2:ℕ):ℝ)*(1/2)=1 by norm_num]
    linarith [Real.exp_one_lt_d9]
  have ha' : a ≤ (1/2)*Real.exp (a-1/2) := by linarith [Real.add_one_le_exp (a-1/2)]
  have hM := mul_le_mul_of_nonneg_right ha' (Real.exp_pos (1-a)).le
  rw [mul_assoc,← Real.exp_add,show a-1/2+(1-a)=1/2 by ring] at hM
  have hdec : Real.exp (-((m:ℝ)*a^2)/2) ≤ 1/1000 := by
    rw [neg_div,Real.exp_neg,inv_eq_one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    have hh := Real.exp_le_exp.mpr (show 10 ≤ (m:ℝ)*a^2/2 by linarith)
    rw [show (10:ℝ)=(10:ℕ)*1 by norm_num,Real.exp_nat_mul] at hh
    have hbase : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    have hpower := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hbase 10
    rw [show (2:ℝ)^10=1024 by norm_num] at hpower; linarith
  have hR : 1/((23/50:ℝ)^2*((m:ℝ)*a^2)) ≤ 1/6 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith

/-- The top drift box `ρ ≥ 1` is impossible throughout [2/5,1/2],
for every angular moment and all degrees from 180. -/
theorem EndpointViolation.normalized_drift_lt_middle {m : ℕ} (hm : 179 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 2/5 ≤ a) (hb : a ≤ 1/2) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots) :
    (mean (reciprocalFamily a ζ)).re < a*secondMoment (reciprocalFamily a ζ) := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let b := a^2*s
  let Y := (m:ℝ)*b
  let M := a*Real.exp (1-a)
  have hp := v.radius_pos
  have hmR : (179:ℝ) ≤ m := by exact_mod_cast hm
  have hfar (j : Fin m) : 1 < ‖(a:ℂ)-ζ j‖ := by
    have hmem : ζ j ∈ (rootPoly z).derivative.roots := by rw [← hζ]; simp [List.mem_ofFn]
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (isRoot_of_mem_roots hmem)
  have hs : s ≤ 1 := (secondMoment_reciprocal_lt_one (by omega) a ζ hfar).le
  have hfloor : 1/(1+a)^2 ≤ s := by
    have h := v.floor
    rw [← hζ,v.mark_eq] at h
    simpa [s,q,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
      Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,← inv_pow] using h
  have hs0 : 4/9 ≤ s := by
    apply le_trans _ hfloor
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (show 0 ≤ 1+a by linarith) (show 1+a ≤ 3/2 by linarith) 2]
  have hbp : 0 < b := mul_pos (sq_pos_of_pos hp) (by linarith)
  have hbase : b ≤ 1/4 := (mul_le_mul_of_nonneg_left hs (sq_nonneg a)).trans
    (by rw [mul_one]; nlinarith [pow_le_pow_left₀ hp.le hb 2])
  have hYb (t : ℝ) (ht : 0 ≤ t) (hts : t ≤ s) : 179*(2/5)^2*t ≤ Y := by
    dsimp only [Y,b]
    rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul hmR (pow_le_pow_left₀ (by norm_num) ha 2) (by norm_num) (by linarith))
      hts ht (by positivity)
  have hM : M < 33/40 := by
    have he : Real.exp (1/2:ℝ) < 33/20 := by
      apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
      rw [← Real.exp_nat_mul,show ((2:ℕ):ℝ)*(1/2)=1 by norm_num]
      linarith [Real.exp_one_lt_d9]
    have ha' : a ≤ (1/2)*Real.exp (a-1/2) := by linarith [Real.add_one_le_exp (a-1/2)]
    have h := mul_le_mul_of_nonneg_right ha' (Real.exp_pos (1-a)).le
    rw [mul_assoc,← Real.exp_add,show a-1/2+(1-a)=1/2 by ring] at h
    dsimp only [M]; linarith
  have hM0 : 0 ≤ M := mul_nonneg hp.le (Real.exp_pos _).le
  by_contra! h
  change a*s ≤ (mean q).re at h
  have htest (r : ℝ) (hr : 0 < r) (hdel : 1 ≤ (1/2-r)*(Y-b)) :
      1 ≤ Real.exp (-Y/2)+M*(Real.sqrt s)^m+1/(r^2*Y) := by
    refine v.scaled_drift_test (by omega) ζ hζ hbp (by linarith) le_rfl ?_ hr ?_
    · change b + a^2*s ≤ 2*a*(mean q).re
      dsimp only [b]; nlinarith only [mul_le_mul_of_nonneg_left h hp.le]
    · dsimp only [Y] at hdel
      linarith only [hdel]
  by_cases hsl : s ≤ 49/50
  · have hY : 12 ≤ Y := by linarith [hYb (4/9) (by norm_num) hs0]
    have hP := htest (2/5) (by norm_num) (by linarith)
    have hs' : Real.sqrt s ≤ 99/100 := by
      nlinarith [Real.sq_sqrt (show 0 ≤ s by linarith),Real.sqrt_nonneg s]
    have hpwr : (Real.sqrt s)^m ≤ 1/4 := by
      apply (pow_le_pow_of_le_one (Real.sqrt_nonneg _) (hs'.trans (by norm_num)) hm).trans
      apply (pow_le_pow_left₀ (Real.sqrt_nonneg _) hs' 179).trans
      norm_num
    have hcost := mul_le_mul_of_nonneg_left hpwr hM0
    have hR : 1/((2/5:ℝ)^2*Y) ≤ 3/5 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith [small_positive_decay hY]
  · have hY : 28 ≤ Y := by linarith [hYb (49/50) (by norm_num) (le_of_not_ge hsl)]
    have hP := htest (23/50) (by norm_num) (by linarith)
    have hdec : Real.exp (-Y/2) ≤ 1/1000 := by
      rw [neg_div,Real.exp_neg,inv_eq_one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
      have hh := Real.exp_le_exp.mpr (show 10 ≤ Y/2 by linarith)
      rw [show (10:ℝ)=(10:ℕ)*1 by norm_num,Real.exp_nat_mul] at hh
      have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
        (by linarith [Real.add_one_le_exp (1:ℝ)] : 2 ≤ Real.exp 1) 10
      rw [show (2:ℝ)^10=1024 by norm_num] at hpow; linarith
    have hcost := mul_le_mul_of_nonneg_left (pow_le_one₀ (Real.sqrt_nonneg s)
      (Real.sqrt_le_one.mpr hs) (n:=m)) hM0
    have hR : 1/((23/50:ℝ)^2*Y) ≤ 17/100 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith

end Borcea
