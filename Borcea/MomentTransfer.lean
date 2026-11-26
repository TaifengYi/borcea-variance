import Borcea.TwoRay
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FinCases

/-! Transfer from centered two-point inequalities to finite complex laws at exponents 1 < p ≤ 2. -/

open scoped BigOperators

namespace Borcea.MomentCertificate

private theorem twoPoint_holder_at {p q : ℝ} (hc : p.HolderConjugate q) {x y A B : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (x*y)^(1/p) * (A+B) ≤
      (x*A^p + y*B^p) ^ (1/p) *
      (x^(q/p) + y^(q/p)) ^ (1/q) := by
  let f : Fin 2 → ℝ := ![x^(1/p)*A, y^(1/p)*B]
  let g : Fin 2 → ℝ := ![y^(1/p), x^(1/p)]
  have hp0 := hc.ne_zero
  have hh := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ (f := f) (g := g) hc
    (by intro i hi; fin_cases i <;> dsimp [f] <;> positivity)
    (by intro i hi; fin_cases i <;> dsimp [g] <;> positivity)
  simp only [Fin.sum_univ_two, f, g, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hh
  rw [Real.mul_rpow hx hy]
  convert hh using 1
  · ring
  · rw [Real.mul_rpow (Real.rpow_nonneg hx _) hA, Real.mul_rpow (Real.rpow_nonneg hy _) hB]
    simp only [← Real.rpow_mul hx, ← Real.rpow_mul hy]
    rw [one_div_mul_cancel hp0, Real.rpow_one, Real.rpow_one,
      show 1/p*q=q/p by ring, add_comm (y^(q/p))]

/-- Comparison required on two-point laws for a moment of order s. -/
def TwoPointControl (s K α : ℝ) (p : ℝ := 33/20) : Prop :=
  ∀ {x y L A B : ℝ}, 0 ≤ x → 0 ≤ y → x+y=1 → 0 ≤ L → 0 ≤ A → 0 ≤ B → L ≤ A+B →
    x*(y*L)^s + y*(x*L)^s ≤ K*(x*A^p+y*B^p)^α

/-- The dimensionless coefficient after applying Hölder on two sites. -/
noncomputable def momentCoefficientAt (p q s x y : ℝ) : ℝ :=
  (x*y)^(1-1/p*s) * (x^(s-1) + y^(s-1)) *
    (x^(q/p) + y^(q/p))^(1/q*s)

theorem twoPointControl_of_coefficient_at {p q s K : ℝ} (hpq : p.HolderConjugate q)  (hs : 1 ≤ s) (hs' : 1/p*s ≤ 1)
    (hc : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x+y=1 → momentCoefficientAt p q s x y ≤ K) :
    TwoPointControl s K (1/p*s) p := by
  intro x y L A B hx hy hmass hL hA hB hsep
  have hp0 := hpq.pos
  have hxy : 0 ≤ x*y := mul_nonneg hx hy
  have hs0 : 0 ≤ s := by linarith
  have hhold := (mul_le_mul_of_nonneg_left hsep (Real.rpow_nonneg hxy (1/p))).trans
    (twoPoint_holder_at hpq hx hy hA hB)
  have hpow := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hxy _) hL) hhold hs0
  rw [Real.mul_rpow (Real.rpow_nonneg hxy _) hL,
    Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_mul hxy, ← Real.rpow_mul (by positivity : 0 ≤ x*A^p + y*B^p),
    ← Real.rpow_mul (by positivity : 0 ≤ x^(q/p) + y^(q/p))] at hpow
  have hr := hc x y hx hy hmass
  unfold momentCoefficientAt at hr
  have mulfrac (v : ℝ) (hv : 0 ≤ v) : v^s = v * v^(s-1) := by
    conv_lhs => rw [show s=1+(s-1) by ring, Real.rpow_add_of_nonneg hv (by norm_num) (by linarith),
      Real.rpow_one]
  have hsplit : (x*y)^(1-1/p*s) * (x*y)^(1/p*s) = x*y := by
    rw [← Real.rpow_add_of_nonneg hxy (by linarith) (by positivity), sub_add_cancel, Real.rpow_one]
  calc
    _ = ((x*y)^(1-1/p*s) * (x^(s-1) + y^(s-1))) *
        ((x*y)^(1/p*s) * L^s) := by
      rw [Real.mul_rpow hy hL, Real.mul_rpow hx hL, mulfrac x hx, mulfrac y hy]
      linear_combination (x^(s-1)+y^(s-1)) * L^s * -hsplit
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hpow (by positivity :
        0 ≤ (x*y)^(1-1/p*s) * (x^(s-1) + y^(s-1)))
      have h' := mul_le_mul_of_nonneg_right hr (by positivity :
        0 ≤ (x*A^p + y*B^p)^(1/p*s))
      exact h.trans (by convert h' using 1; ring)

/-- Specialization used in the 33/20 certificate. -/
noncomputable def momentCoefficient (s x y : ℝ) : ℝ :=
  (x*y)^(1-20/33*s) * (x^(s-1)+y^(s-1)) * (x^(20/13:ℝ)+y^(20/13:ℝ))^(13/33*s)

theorem twoPointControl_of_coefficient {s K : ℝ} (hs : 1 ≤ s) (hs' : 20/33*s ≤ 1)
    (hc : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x+y=1 → momentCoefficient s x y ≤ K) :
    TwoPointControl s K (20/33*s) := by
  have hpq : (33/20:ℝ).HolderConjugate (33/13:ℝ) := by rw [Real.holderConjugate_iff]; norm_num
  have hd : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x+y=1 → momentCoefficientAt (33/20) (33/13) s x y ≤ K := by
    intro x y hx hy hm
    norm_num [momentCoefficientAt]
    exact hc x y hx hy hm
  convert @twoPointControl_of_coefficient_at _ _ _ _ hpq hs (by norm_num; exact hs') hd using 1
  norm_num

private noncomputable def residual (s K α r cost : ℝ) : ℝ := r^s - K*(1-α+α*cost)

private theorem residual_pair {p s K α : ℝ} (hK : 0 ≤ K) (hα : 0 ≤ α) (hα' : α ≤ 1)
    (hctrl : TwoPointControl s K α p) {r u c : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u) :
    u * residual s K α r (|r-c|^p) +
      r * residual s K α u (|-u-c|^p) ≤ 0 := by
  rcases eq_or_lt_of_le (add_nonneg hr hu) with h | h
  · have hr' : r = 0 := by linarith
    have hu' : u = 0 := by linarith
    simp [hr', hu']
  let L := r+u
  let x := u/L
  let y := r/L
  have hL : 0 < L := h
  have h1 : x+y=1 := by dsimp [x,y,L]; field_simp; ring
  have hx : 0 ≤ x := div_nonneg hu hL.le
  have hy : 0 ≤ y := div_nonneg hr hL.le
  have he := hctrl hx hy h1 hL.le (abs_nonneg (r-c)) (abs_nonneg (-u-c))
    (show L ≤ |r-c|+|-u-c| by dsimp [L]; linarith [le_abs_self (r-c), neg_abs_le (-u-c)])
  have hxl : x*L=u := div_mul_cancel₀ _ hL.ne'
  have hyl : y*L=r := div_mul_cancel₀ _ hL.ne'
  rw [hxl,hyl] at he
  let C := x*|r-c|^p + y*|-u-c|^p
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have htan := rpow_one_add_le_one_add_mul_self (s := C-1)
    (by linarith) hα hα'
  rw [show 1+(C-1)=C by ring] at htan
  have he' : x*residual s K α r (|r-c|^p) + y*residual s K α u (|-u-c|^p) ≤ 0 := by
    unfold residual
    change _ ≤ K * C^α at he
    have := he.trans (mul_le_mul_of_nonneg_left htan hK)
    calc
      _ = x*r^s+y*u^s - K*((1-α)*(x+y) + α*C) := by dsimp [C]; ring
      _ ≤ 0 := by rw [h1,mul_one]; nlinarith only [this]
  calc
    _ = (x*residual s K α r (|r-c|^p) + y*residual s K α u (|-u-c|^p))*L := by
      rw [add_mul]
      linear_combination -residual s K α r (|r-c|^p)*hxl -
        residual s K α u (|-u-c|^p)*hyl
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg he' hL.le

private theorem match_first_moments {ι : Type*} [Fintype ι] (a b r f g : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (he : ∑ i, a i*r i = ∑ j, b j*r j) (hp : 0 < ∑ i, a i*r i)
    (hpair : ∀ i j, r j*f i + r i*g j ≤ 0) :
    (∑ i, a i*f i) + (∑ j, b j*g j) ≤ 0 := by
  have hsum : ∑ i, ∑ j, (a i*b j)*(r j*f i + r i*g j) ≤ 0 :=
    Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (ha i) (hb j)) (hpair i j)
  have heq : (∑ i, a i*f i) * (∑ j, b j*r j) +
      (∑ i, a i*r i) * (∑ j, b j*g j) =
      ∑ i, ∑ j, (a i*b j)*(r j*f i + r i*g j) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [← heq, ← he, mul_comm (∑ i, a i*r i), ← add_mul] at hsum
  exact nonpos_of_mul_nonpos_left hsum hp

private theorem centered_real {p s K α : ℝ} (hp₀ : 0 ≤ p) (hp₂ : p ≤ 2) (hs : 0 < s) (hK : 0 ≤ K) (hα : 0 ≤ α)
    (hα' : α ≤ 1) (ht : TwoPointControl s K α p) {n : ℕ} (z : Fin n → ℂ) (c : ℝ)
    (hz : ∑ i, z i = 0) (hcost : ∑ i, ‖z i - (c : ℂ)‖ ^ p ≤ n) :
    ∑ i, ‖z i‖ ^ s ≤ K*n := by
  let r (i : Fin n) := ‖z i‖
  let a (i : Fin n) := positiveRay (r i) (z i).re
  let b (i : Fin n) := 1 - a i
  let A (i : Fin n) := |r i-c| ^ p
  let B (i : Fin n) := |-r i-c| ^ p
  have hr (i) : 0 ≤ r i := norm_nonneg _
  have ha (i) : 0 ≤ a i := (positiveRay_props (Complex.abs_re_le_norm (z i))).1
  have hb (i) : 0 ≤ b i := sub_nonneg.mpr (positiveRay_props (Complex.abs_re_le_norm (z i))).2.1
  have hab (i) : a i+b i=1 := by dsimp [b]; ring
  have hm (i) : a i*r i-b i*r i=(z i).re :=
    (positiveRay_props (Complex.abs_re_le_norm (z i))).2.2
  have hcenter : ∑ i, a i*r i = ∑ i, b i*r i := by
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib]
    simp_rw [hm]
    rw [← Complex.re_sum, hz, Complex.zero_re]
  have cost : ∑ i, (a i*A i + b i*B i) ≤ n :=
    (Finset.sum_le_sum fun i _ => twoRay_cost (z i) c hp₀ hp₂).trans hcost
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => mul_nonneg (ha i) (hr i)) with h | hp
  · have hsumzero : ∑ i, r i = 0 := by
      calc
        _ = ∑ i, (a i*r i+b i*r i) := Finset.sum_congr rfl fun i _ => by rw [← add_mul,hab,one_mul]
        _ = 0 := by rw [Finset.sum_add_distrib, ← hcenter, ← h]; ring
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i (_ : i ∈ Finset.univ) => hr i).mp hsumzero
    have hrz (i : Fin n) : ‖z i‖ = 0 := hzero i (Finset.mem_univ _)
    simp only [hrz, Real.zero_rpow hs.ne', Finset.sum_const_zero]
    positivity
  · have hneg := match_first_moments a b r (fun i => residual s K α (r i) (A i))
        (fun i => residual s K α (r i) (B i)) ha hb hcenter hp
        (fun i j => residual_pair hK hα hα' ht (hr i) (hr j))
    rw [← Finset.sum_add_distrib] at hneg
    have hid (i) : a i*residual s K α (r i) (A i) + b i*residual s K α (r i) (B i) =
        r i^s - K*(1-α+α*(a i*A i+b i*B i)) := by
      unfold residual
      linear_combination (r i^s-K*(1-α))*(hab i)
    simp_rw [hid] at hneg
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hneg
    rw [Finset.sum_add_distrib] at cost
    change ∑ i, r i^s ≤ K*n
    apply (sub_nonpos.mp hneg).trans (mul_le_mul_of_nonneg_left _ hK)
    nlinarith only [mul_le_mul_of_nonneg_left cost hα]

/-- A two-point estimate gives the corresponding normalized centered moment
bound for arbitrary complex tuples and every trial center. -/
theorem centeredMoment_of_twoPointAt {p s K α : ℝ} (hp₀ : 0 ≤ p) (hp₂ : p ≤ 2) (hs : 0 < s) (hK : 0 ≤ K)
    (hα : 0 ≤ α) (hα' : α ≤ 1) (ht : TwoPointControl s K α p) {n : ℕ} (z : Fin n → ℂ) (c : ℂ)
    (hz : ∑ i, z i = 0) (hcost : ∑ i, ‖z i - c‖ ^ p ≤ n) :
    ∑ i, ‖z i‖ ^ s ≤ K*n := by
  by_cases h : c=0
  · subst c
    exact centered_real hp₀ hp₂ hs hK hα hα' ht z 0 hz (by simpa using hcost)
  let k := (‖c‖ : ℂ)/c
  have hk : ‖k‖ = 1 := by simp [k, h]
  have hkc : k*c = (‖c‖ : ℂ) := div_mul_cancel₀ _ h
  have hmean : ∑ i, k*z i=0 := by rw [← Finset.mul_sum,hz,mul_zero]
  have hd (i) : ‖k*z i-(‖c‖:ℂ)‖=‖z i-c‖ := by rw [← hkc, ← mul_sub, norm_mul, hk, one_mul]
  have hc := centered_real hp₀ hp₂ hs hK hα hα' ht (fun i => k*z i) ‖c‖ hmean (by simpa only [hd] using hcost)
  simpa only [norm_mul,hk,one_mul] using hc


theorem centeredMoment_of_twoPoint {s K α : ℝ} (hs : 0 < s) (hK : 0 ≤ K)
    (hα : 0 ≤ α) (hα' : α ≤ 1) (ht : TwoPointControl s K α) {n : ℕ} (z : Fin n → ℂ) (c : ℂ)
    (hz : ∑ i, z i = 0) (hcost : ∑ i, ‖z i-c‖^(33/20:ℝ) ≤ n) :
    ∑ i, ‖z i‖^s ≤ K*n :=
  centeredMoment_of_twoPointAt (by norm_num) (by norm_num) hs hK hα hα' ht z c hz hcost

end Borcea.MomentCertificate
