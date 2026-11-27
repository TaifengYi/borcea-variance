import Borcea.EndpointExteriorBinomialRefined
import Borcea.EndpointExteriorTailMoment
import Mathlib.Data.Nat.Choose.Sum

namespace Borcea

/-- Binomially shifted rows of a finite polynomial. -/
noncomputable def betaShiftRow (p : ℕ) (c : ℕ → ℝ) (z : ℂ) (l : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (p+1), (c j:ℂ)*z^j*((j+l).choose l:ℂ)

private theorem shifted_binomial_term {q δ : ℝ} (hq : 0≤q) (hδ : 0≤δ) (hdisc : q+δ≤1)
    (j l : ℕ) : δ^l*q^j*((j+l).choose l:ℝ) ≤ 1 := by
  have h := Finset.single_le_sum (s:=Finset.range (j+l+1))
    (f:=fun i : ℕ => δ^i*q^(j+l-i)*((j+l).choose i:ℝ))
    (fun i _ => by positivity) (Finset.mem_range.mpr (show l<j+l+1 by omega))
  rw [←add_pow,show j+l-l=j by omega] at h
  exact h.trans (pow_le_one₀ (by positivity) (by linarith))

/-- A positive disk margin controls the full shifted beta expansion relative to its first row. -/
theorem betaShiftRow_relative_refined (p : ℕ) (c : ℕ → ℝ) (A : ℝ) (hA : 0≤A) (hA1 : A≤1)
    (h0 : c 0=1) (hEnd : c (p+1)=0)
    (hvar : (∑ j ∈ Finset.range (p+1), |c (j+1)-A*c j|) ≤ 9/10)
    (z : ℂ) {δ : ℝ} (hδ : 0<δ) (hdisc : ‖z‖+δ ≤ 1) (l : ℕ) :
    δ^l*‖betaShiftRow p c z l‖ ≤ (1+27/8*l)*‖betaShiftRow p c z 0‖ := by
  let F := betaShiftRow p c z
  let d (j : ℕ) := c (j+1)-A*c j
  let E (k : ℕ) := ∑ j ∈ Finset.range (p+1), (d j:ℂ)*z^(j+1)*((j+k).choose k:ℂ)
  let D := ‖1-(A:ℂ)*z‖
  have hF (k : ℕ) : E k =
      (∑ j ∈ Finset.range (p+1), (c (j+1):ℂ)*z^(j+1)*((j+k).choose k:ℂ))-(A:ℂ)*z*F k := by
    dsimp only [F,betaShiftRow,E,d]
    rw [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    push_cast; rw [pow_succ]; ring
  have he0 : (1-(A:ℂ)*z)*F 0 = 1+E 0 := by
    rw [hF]
    have hh : F 0 = (∑ j ∈ Finset.range (p+1), (c (j+1):ℂ)*z^(j+1))+1 := by
      dsimp [F,betaShiftRow]
      rw [Finset.sum_range_succ' (n:=p),Finset.sum_range_succ (n:=p)]
      simp [hEnd,h0]
    simp only [Nat.choose_zero_right,Nat.cast_one,mul_one]
    linear_combination hh
  have he (k : ℕ) : (1-(A:ℂ)*z)*F (k+1) = F k + E (k+1) := by
    rw [hF]
    let g (j : ℕ) := (c j:ℂ)*z^j*((j+k).choose (k+1):ℂ)
    have hshift : (∑ j ∈ Finset.range (p+1),g (j+1)) = ∑ j ∈ Finset.range (p+1),g j := by
      rw [Finset.sum_range_succ (n:=p),Finset.sum_range_succ' (n:=p)]
      simp [g,hEnd]
    have hsplit : F (k+1) = F k + ∑ j ∈ Finset.range (p+1),g j := by
      dsimp [F,betaShiftRow,g]
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.add_succ,Nat.choose_succ_succ,Nat.cast_add]; ring
    rw [←hshift] at hsplit
    simp only [g,show ∀ j : ℕ, j+1+k=j+(k+1) by omega] at hsplit
    linear_combination hsplit
  have hE (k : ℕ) : δ^k*‖E k‖ ≤ 9/10 := by
    apply le_trans _ hvar
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hδ.le _)).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,norm_pow,pow_succ]
    have hh := shifted_binomial_term (norm_nonneg z) hδ.le hdisc j k
    have h1 := mul_le_of_le_one_right (show 0 ≤ δ^k*‖z‖^j*((j+k).choose k:ℝ) by positivity) (show ‖z‖≤1 by linarith)
    calc
      _ = |d j| * ((δ^k*‖z‖^j*((j+k).choose k:ℝ))*‖z‖) := by ring
      _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) (h1.trans hh)
  have hEplus (k : ℕ) : δ^(k+1)*‖E (k+1)‖ ≤ 27/80 := by
    have hv := mul_le_mul_of_nonneg_right hvar (show (0:ℝ)≤3/8 by norm_num)
    apply le_trans _ (by linarith only [hv] : (∑ j ∈ Finset.range (p+1), |c (j+1)-A*c j|)*(3/8) ≤ 27/80)
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hδ.le _)).trans
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,norm_pow]
    have hh := shifted_binomial_three_eighths (norm_nonneg z) hδ.le hdisc j k
    calc
      _ = |d j| * (δ^(k+1)*‖z‖^(j+1)*((j+(k+1)).choose (k+1):ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (abs_nonneg _)
  have hD : δ ≤ D := by
    have h := norm_add_le (1-(A:ℂ)*z) ((A:ℂ)*z)
    rw [sub_add_cancel,norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg hA] at h
    change δ ≤ ‖1-(A:ℂ)*z‖
    linarith only [h,hdisc,mul_le_mul_of_nonneg_right hA1 (norm_nonneg z)]
  have hbase : 1/10 ≤ D*‖F 0‖ := by
    have h := norm_sub_le ((1-(A:ℂ)*z)*F 0) (E 0)
    have hi : (1-(A:ℂ)*z)*F 0-E 0=1 := by rw [he0]; ring
    rw [hi,norm_one,norm_mul] at h
    change 1 ≤ D*‖F 0‖+‖E 0‖ at h
    have h0' := hE 0
    rw [pow_zero,one_mul] at h0'
    linarith only [h,h0']
  have htel (k : ℕ) : D*(δ^k*‖F k‖) ≤ D*‖F 0‖+(27/80)*k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := norm_add_le (F k) (E (k+1))
      rw [←he,norm_mul] at h
      change D*‖F (k+1)‖ ≤ _ at h
      have hlen := mul_le_mul_of_nonneg_left h (pow_nonneg hδ.le (k+1))
      have hcontract := mul_le_mul_of_nonneg_right hD (show 0≤δ^k*‖F k‖ by positivity)
      have hrem := hEplus k
      rw [pow_succ] at hlen hrem ⊢
      push_cast
      nlinarith only [hlen,hcontract,ih,hrem]
  change δ^l*‖F l‖ ≤ (1+27/8*l)*‖F 0‖
  apply (mul_le_mul_iff_right₀ (hδ.trans_le hD)).mp
  nlinarith only [htel l,mul_le_mul_of_nonneg_right hbase (show 0≤27/8*(l:ℝ) by positivity)]

theorem betaShiftRow_relative_half (p : ℕ) (c : ℕ → ℝ) (A : ℝ) (hA : 0≤A) (hA1 : A≤1)
    (h0 : c 0=1) (hEnd : c (p+1)=0)
    (hvar : (∑ j ∈ Finset.range (p+1), |c (j+1)-A*c j|) ≤ 9/10)
    (z : ℂ) {δ : ℝ} (hδ : 0<δ) (hdisc : ‖z‖+δ ≤ 1) (l : ℕ) :
    δ^l*‖betaShiftRow p c z l‖ ≤ (1+9/2*l)*‖betaShiftRow p c z 0‖ := by
  apply (betaShiftRow_relative_refined p c A hA hA1 h0 hEnd hvar z hδ hdisc l).trans
  exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) l]) (norm_nonneg _)

theorem betaShiftRow_relative (p : ℕ) (c : ℕ → ℝ) (A : ℝ) (hA : 0≤A) (hA1 : A≤1)
    (h0 : c 0=1) (hEnd : c (p+1)=0)
    (hvar : (∑ j ∈ Finset.range (p+1), |c (j+1)-A*c j|) ≤ 9/10)
    (z : ℂ) {δ : ℝ} (hδ : 0<δ) (hdisc : ‖z‖+δ ≤ 1) (l : ℕ) :
    δ^l*‖betaShiftRow p c z l‖ ≤ (1+9*l)*‖betaShiftRow p c z 0‖ := by
  apply (betaShiftRow_relative_half p c A hA hA1 h0 hEnd hvar z hδ hdisc l).trans
  exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) l]) (norm_nonneg _)

/-- Summing the relative rows against elementary symmetric means consumes at most ten elevenths
of the leading row when the mean displacement is at most one thirteenth of the disk margin. -/
theorem endpointBeta_relative_tail {H p : ℕ} (b : Fin H → ℂ) (u : ℂ) {δ : ℝ} (hδ : 0<δ)
    (hbudget : (∑ j, ‖b j‖)/(H:ℝ) ≤ δ/13)
    (hrow : ∀ k, k≤H → δ^k*‖endpointBetaRow H p k u‖ ≤ (1+9*k)*‖endpointBetaRow H p 0 u‖) :
    ‖∑ j ∈ Finset.range H, betaSymmetric b (j+1)/(H.choose (j+1):ℂ)*endpointBetaRow H p (j+1) u‖ ≤
      (10/11)*‖endpointBetaRow H p 0 u‖ := by
  let L := ‖endpointBetaRow H p 0 u‖
  let y := (∑ j, ‖b j‖)/(H:ℝ)
  have hy : 0≤y := by dsimp [y]; positivity
  have hL : 0≤L := norm_nonneg _
  have hlin (j : ℕ) : 1+9*((j:ℝ)+1) ≤ 10*(2:ℝ)^j := by
    induction j with
    | zero => norm_num
    | succ j ih => rw [pow_succ]; push_cast; linarith [one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=j)]
  have hgeom (k : ℕ) : ∑ j ∈ Finset.range k,(2/13:ℝ)^j ≤ 13/11 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ']
      simp only [pow_succ,← Finset.sum_mul,pow_zero]
      linarith only [ih]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ Finset.range H, ((10/13)*L)*(2/13:ℝ)^j := by
      apply Finset.sum_le_sum
      intro j hj
      have hjH : j+1≤H := by simpa using hj
      have hsym : ‖betaSymmetric b (j+1)/(H.choose (j+1):ℂ)‖ ≤ y^(j+1) := by
        rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast Nat.choose_pos hjH),mul_comm]
        exact beta_coefficient_abs b (j+1)
      rw [norm_mul]
      apply (mul_le_mul_of_nonneg_right (hsym.trans (pow_le_pow_left₀ hy hbudget _)) (norm_nonneg _)).trans
      calc
        _ = ((1/13:ℝ)^(j+1))*(δ^(j+1)*‖endpointBetaRow H p (j+1) u‖) := by rw [div_pow,one_div_pow]; ring
        _ ≤ ((1/13:ℝ)^(j+1))*(10*(2:ℝ)^j*L) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h := hrow (j+1) hjH
          push_cast at h
          exact h.trans (mul_le_mul_of_nonneg_right (hlin j) hL)
        _ = _ := by rw [pow_succ,show (2/13:ℝ)=2*(1/13) by norm_num,mul_pow]; ring
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      have h := mul_le_mul_of_nonneg_left (hgeom H) (show 0≤(10/13)*L by positivity)
      change _ ≤ (10/11)*L
      linarith only [h]

theorem endpointBeta_relative_half_tail {H p : ℕ} (b : Fin H → ℂ) (u : ℂ) {δ : ℝ} (hδ : 0<δ)
    (hbudget : (∑ j, ‖b j‖)/(H:ℝ) ≤ δ/8)
    (hrow : ∀ k, k≤H → δ^k*‖endpointBetaRow H p k u‖ ≤ (1+9/2*k)*‖endpointBetaRow H p 0 u‖) :
    ‖∑ j ∈ Finset.range H, betaSymmetric b (j+1)/(H.choose (j+1):ℂ)*endpointBetaRow H p (j+1) u‖ ≤
      (11/12)*‖endpointBetaRow H p 0 u‖ := by
  let L := ‖endpointBetaRow H p 0 u‖
  let y := (∑ j, ‖b j‖)/(H:ℝ)
  have hy : 0≤y := by dsimp [y]; positivity
  have hL : 0≤L := norm_nonneg _
  have hlin (j : ℕ) : 1+9/2*((j:ℝ)+1) ≤ (11/2)*(2:ℝ)^j := by
    induction j with
    | zero => norm_num
    | succ j ih => rw [pow_succ]; push_cast; linarith [one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=j)]
  have hgeom (k : ℕ) : ∑ j ∈ Finset.range k,(2/8:ℝ)^j ≤ 4/3 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ']
      simp only [pow_succ,← Finset.sum_mul,pow_zero]
      linarith only [ih]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ Finset.range H, ((11/16)*L)*(2/8:ℝ)^j := by
      apply Finset.sum_le_sum
      intro j hj
      have hjH : j+1≤H := by simpa using hj
      have hsym : ‖betaSymmetric b (j+1)/(H.choose (j+1):ℂ)‖ ≤ y^(j+1) := by
        rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast Nat.choose_pos hjH),mul_comm]
        exact beta_coefficient_abs b (j+1)
      rw [norm_mul]
      apply (mul_le_mul_of_nonneg_right (hsym.trans (pow_le_pow_left₀ hy hbudget _)) (norm_nonneg _)).trans
      calc
        _ = ((1/8:ℝ)^(j+1))*(δ^(j+1)*‖endpointBetaRow H p (j+1) u‖) := by rw [div_pow,one_div_pow]; ring
        _ ≤ ((1/8:ℝ)^(j+1))*((11/2)*(2:ℝ)^j*L) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h := hrow (j+1) hjH
          push_cast at h
          exact h.trans (mul_le_mul_of_nonneg_right (hlin j) hL)
        _ = _ := by rw [pow_succ,show (2/8:ℝ)=2*(1/8) by norm_num,mul_pow]; ring
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      have h := mul_le_mul_of_nonneg_left (hgeom H) (show 0≤(11/16)*L by positivity)
      change _ ≤ (11/12)*L
      linarith only [h]

theorem endpointBeta_relative_quarter_margin_tail {H p : ℕ} (b : Fin H → ℂ) (u : ℂ) {δ : ℝ} (hδ : 0<δ)
    (hbudget : (∑ j, ‖b j‖)/(H:ℝ) ≤ δ/(31/4))
    (hrow : ∀ k, k≤H → δ^k*‖endpointBetaRow H p k u‖ ≤ (1+9/2*k)*‖endpointBetaRow H p 0 u‖) :
    ‖∑ j ∈ Finset.range H, betaSymmetric b (j+1)/(H.choose (j+1):ℂ)*endpointBetaRow H p (j+1) u‖ ≤
      (22/23)*‖endpointBetaRow H p 0 u‖ := by
  let L := ‖endpointBetaRow H p 0 u‖
  let y := (∑ j, ‖b j‖)/(H:ℝ)
  have hy : 0≤y := by dsimp [y]; positivity
  have hL : 0≤L := norm_nonneg _
  have hlin (j : ℕ) : 1+9/2*((j:ℝ)+1) ≤ (11/2)*(2:ℝ)^j := by
    induction j with
    | zero => norm_num
    | succ j ih => rw [pow_succ]; push_cast; linarith [one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=j)]
  have hgeom (k : ℕ) : ∑ j ∈ Finset.range k,(8/31:ℝ)^j ≤ 31/23 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ']
      simp only [pow_succ,← Finset.sum_mul,pow_zero]
      linarith only [ih]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ Finset.range H, ((22/31)*L)*(8/31:ℝ)^j := by
      apply Finset.sum_le_sum
      intro j hj
      have hjH : j+1≤H := by simpa using hj
      have hsym : ‖betaSymmetric b (j+1)/(H.choose (j+1):ℂ)‖ ≤ y^(j+1) := by
        rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast Nat.choose_pos hjH),mul_comm]
        exact beta_coefficient_abs b (j+1)
      rw [norm_mul]
      apply (mul_le_mul_of_nonneg_right (hsym.trans (pow_le_pow_left₀ hy hbudget _)) (norm_nonneg _)).trans
      calc
        _ = ((4/31:ℝ)^(j+1))*(δ^(j+1)*‖endpointBetaRow H p (j+1) u‖) := by rw [div_eq_mul_inv, mul_pow]; norm_num; ring
        _ ≤ ((4/31:ℝ)^(j+1))*((11/2)*(2:ℝ)^j*L) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h := hrow (j+1) hjH
          push_cast at h
          exact h.trans (mul_le_mul_of_nonneg_right (hlin j) hL)
        _ = _ := by rw [pow_succ,show (8/31:ℝ)=2*(4/31) by norm_num,mul_pow]; ring
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      have h := mul_le_mul_of_nonneg_left (hgeom H) (show 0≤(22/31)*L by positivity)
      change _ ≤ (22/23)*L
      linarith only [h]

theorem endpointBeta_relative_seven_tail {H p : ℕ} (b : Fin H → ℂ) (u : ℂ) {δ : ℝ} (hδ : 0<δ)
    (hbudget : (∑ j, ‖b j‖)/(H:ℝ) ≤ δ/7)
    (hrow : ∀ k, k≤H → δ^k*‖endpointBetaRow H p k u‖ ≤ (1+27/8*k)*‖endpointBetaRow H p 0 u‖) :
    ‖∑ j ∈ Finset.range H, betaSymmetric b (j+1)/(H.choose (j+1):ℂ)*endpointBetaRow H p (j+1) u‖ ≤
      (7/8)*‖endpointBetaRow H p 0 u‖ := by
  let L := ‖endpointBetaRow H p 0 u‖
  let y := (∑ j, ‖b j‖)/(H:ℝ)
  have hy : 0≤y := by dsimp [y]; positivity
  have hL : 0≤L := norm_nonneg _
  have hlin (j : ℕ) : 1+27/8*((j:ℝ)+1) ≤ (35/8)*(2:ℝ)^j := by
    induction j with
    | zero => norm_num
    | succ j ih => rw [pow_succ]; push_cast; linarith [one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=j)]
  have hgeom (k : ℕ) : ∑ j ∈ Finset.range k,(2/7:ℝ)^j ≤ 7/5 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ']
      simp only [pow_succ,← Finset.sum_mul,pow_zero]
      linarith only [ih]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ Finset.range H, ((5/8)*L)*(2/7:ℝ)^j := by
      apply Finset.sum_le_sum
      intro j hj
      have hjH : j+1≤H := by simpa using hj
      have hsym : ‖betaSymmetric b (j+1)/(H.choose (j+1):ℂ)‖ ≤ y^(j+1) := by
        rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast Nat.choose_pos hjH),mul_comm]
        exact beta_coefficient_abs b (j+1)
      rw [norm_mul]
      apply (mul_le_mul_of_nonneg_right (hsym.trans (pow_le_pow_left₀ hy hbudget _)) (norm_nonneg _)).trans
      calc
        _ = ((1/7:ℝ)^(j+1))*(δ^(j+1)*‖endpointBetaRow H p (j+1) u‖) := by rw [div_pow,one_div_pow]; ring
        _ ≤ ((1/7:ℝ)^(j+1))*((35/8)*(2:ℝ)^j*L) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h := hrow (j+1) hjH
          push_cast at h
          exact h.trans (mul_le_mul_of_nonneg_right (hlin j) hL)
        _ = _ := by rw [pow_succ,show (2/7:ℝ)=2*(1/7) by norm_num,mul_pow]; ring
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      have h := mul_le_mul_of_nonneg_left (hgeom H) (show 0≤(5/8)*L by positivity)
      change _ ≤ (7/8)*L
      linarith only [h]


end Borcea