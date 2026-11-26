import Borcea.PairDisk
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace Borcea

/-- A single centered coordinate consumes at most n−1 times the mean square. -/
theorem centered_coordinate_sq_le {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ)
    (hz : ∑ j, z j=0) (i : Fin n) :
    ‖z i‖^2 ≤ ((n:ℝ)-1)*((∑ j, ‖z j‖^2)/(n:ℝ)) := by
  classical
  let S := Finset.univ.erase i
  have sum0 := Finset.add_sum_erase Finset.univ z (Finset.mem_univ i)
  rw [hz] at sum0
  have rest : ∑ j ∈ S, z j = -z i := eq_neg_of_add_eq_zero_right sum0
  have norm := norm_sum_le S z
  rw [rest, norm_neg] at norm
  have cs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun j => ‖z j‖)
  have card : (S.card : ℝ) = n-1 := by simp [S, Nat.cast_sub (by omega : 1 ≤ n)]
  rw [card] at cs
  have sum2 := Finset.add_sum_erase Finset.univ (fun j => ‖z j‖^2) (Finset.mem_univ i)
  change ‖z i‖^2 + (∑ j ∈ S, ‖z j‖^2) = _ at sum2
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  rw [← mul_div_assoc, le_div_iff₀ hnR, ← sum2]
  nlinarith only [cs, pow_le_pow_left₀ (norm_nonneg _) norm 2]

private lemma sum_rpow_le {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    {e : ℝ} (he : 1 ≤ e) : ∑ i ∈ s, x i^e ≤ (∑ i ∈ s, x i)^e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow (by linarith : e ≠ 0)]
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    grw [ih]
    exact Real.add_rpow_le_rpow_add (hx j) (Finset.sum_nonneg (fun i _ => hx i)) he

/-- A normalized squared-modulus vector attains its largest power sum, under
only the coordinate cap n−1, at (n−1,1,0,…,0). -/
theorem squared_moduli_cap {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hm : ∀ j, x j ≤ n-1) (hs : ∑ j, x j = n) {e : ℝ} (he : 1 ≤ e) :
    ∑ j, x j^e ≤ ((n:ℝ)-1)^e+1 := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hnR : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hi : ∃ i, 1 ≤ x i := by
    by_contra! h
    have hlt := Finset.sum_lt_sum_of_nonempty
      (Finset.univ_nonempty (α := Fin n)) (fun j _ => h j)
    simp [hs] at hlt
  obtain ⟨i, hi⟩ := hi
  let m := (n:ℝ)-1
  have hpair : x i^e + ((n:ℝ)-x i)^e ≤ m^e+1 := by
    by_cases h : m=1
    · have heq : x i=1 := le_antisymm ((hm i).trans_eq h) hi
      have heq' : (n:ℝ)-x i=1 := by rw [heq]; exact h
      rw [heq', heq, h, Real.one_rpow]
    have hm1 : 1 < m := lt_of_le_of_ne (by dsimp [m]; linarith) (Ne.symm h)
    let a := (m-x i)/(m-1)
    let b := (x i-1)/(m-1)
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr (hm i)) (by linarith)
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hi) (by linarith)
    have hab : a+b=1 := by dsimp [a,b]; field_simp; ring
    have hconv := (convexOn_rpow he).2 (show 1 ∈ Set.Ici (0:ℝ) by norm_num)
      (show m ∈ Set.Ici (0:ℝ) by exact (by linarith : 0 ≤ m))
    have hl := hconv ha hb hab
    have hr := hconv hb ha ((add_comm ..).trans hab)
    simp only [smul_eq_mul, mul_one, Real.one_rpow] at hl hr
    have eq1 : a+b*m=x i := by dsimp [a,b]; field_simp; ring
    have eq2 : b+a*m=(n:ℝ)-x i := by
      have hm' : (n:ℝ)=m+1 := by dsimp [m]; ring
      rw [hm']; dsimp only [a,b]; field_simp; ring
    rw [eq1] at hl; rw [eq2] at hr
    nlinarith only [hl,hr,hab,congrArg (· * m^e) hab]
  let S := Finset.univ.erase i
  have sumx := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)
  rw [hs] at sumx
  have rest : ∑ j ∈ S, x j = n-x i := by dsimp [S]; linarith
  rw [← Finset.add_sum_erase Finset.univ (fun j => x j^e) (Finset.mem_univ i)]
  calc
    _ ≤ x i^e + (∑ j ∈ S, x j)^e := add_le_add le_rfl (sum_rpow_le S x hx he)
    _ ≤ _ := by simpa only [rest] using hpair

/-- The unconditional upper bound used to initialize the 33/20 degree
checkers before imposing the sharper conditional or product-slab caps. -/
theorem variance_cap_33_20 {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ)
    (hz : ∑ j, z j=0) (hv : variance (33/20) z < 1) :
    ((∑ j, ‖z j‖^2)/(n:ℝ)) ≤ 1 + (26/33)*((n:ℝ)-1)/n*(((n:ℝ)-1)^(7/26:ℝ)-1) := by
  let U := (∑ j, ‖z j‖^2)/(n:ℝ)
  let m := (n:ℝ)-1
  have hnR : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hm : 1 ≤ m := by dsimp [m]; linarith
  have hU : 0 ≤ U := by dsimp [U]; positivity
  change U ≤ 1 + (26/33)*m/n*(m^(7/26:ℝ)-1)
  rcases hU.eq_or_lt with hzero | hpos
  · rw [← hzero]
    have := Real.one_le_rpow hm (by norm_num : (0:ℝ) ≤ 7/26)
    positivity
  let x := fun i => ‖z i‖^2/U
  have xnonneg (i) : 0 ≤ x i := div_nonneg (sq_nonneg _) hU
  have xle (i) : x i ≤ m := (div_le_iff₀ hpos).2
    (centered_coordinate_sq_le (by omega) z hz i)
  have total : ∑ i, x i=n := by
    change (∑ i, ‖z i‖^2/U) = _
    rw [← Finset.sum_div, div_eq_iff hpos.ne']
    dsimp [U]; field_simp
  have hsum := squared_moduli_cap hn x xnonneg xle total (by norm_num : (1:ℝ) ≤ 33/26)
  have eqpow (i) : ‖z i‖^(33/13:ℝ) = x i^(33/26:ℝ)*U^(33/26:ℝ) := by
    rw [← Real.mul_rpow (xnonneg _) hU, show x i * U = ‖z i‖^2 from div_mul_cancel₀ _ hpos.ne',
      ← Real.rpow_natCast_mul (norm_nonneg _) 2]
    norm_num
  have dual := second_moment_dual_33_20 (by omega) z hz hv
  change U^(33/13:ℝ) ≤ _ at dual
  simp only [eqpow, ← Finset.sum_mul] at dual
  have prodpow : U^(33/13:ℝ)=U^(33/26:ℝ)*U^(33/26:ℝ) := by
    rw [← Real.rpow_add hpos]; norm_num
  rw [prodpow, mul_div_right_comm] at dual
  have hmoment := (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hpos (33/26))).mp dual
  have hh := hmoment.trans (div_le_div_of_nonneg_right hsum hn0.le)
  have htan := one_add_mul_self_le_rpow_one_add (show -1 ≤ U-1 by linarith)
    (by norm_num : (1:ℝ) ≤ 33/26)
  rw [show 1+(U-1)=U by ring] at htan
  have hineq := (le_div_iff₀ hn0).mp (htan.trans hh)
  have hdecomp : m^(33/26:ℝ) = m^(7/26:ℝ)*m := by
    rw [← Real.rpow_add_one (by linarith : m ≠ 0)]; norm_num
  change _ ≤ m^(33/26:ℝ)+1 at hineq
  rw [hdecomp] at hineq
  have hnm : (n:ℝ)=m+1 := by dsimp [m]; ring
  rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ hn0]
  rw [hnm] at hineq ⊢
  nlinarith only [hineq]

end Borcea
