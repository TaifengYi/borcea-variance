import Borcea.CriticalMoments
import Borcea.Monotonicity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The reciprocal angular trace and the reciprocal second-moment floor in
`modules/current/degree149/high149/positive.cpp`. Here the ordinary-root
mean radius is one, the mark is the nonnegative real number `a`, and
`q = (a - ξ)⁻¹` for each critical occurrence `ξ`. -/

namespace Borcea

private lemma angular_point (a : ℝ) (ha : 0 ≤ a) (q : ℂ) (hq : ‖q‖ ≤ 1) :
    a^2*q.im^2 ≤ 2*(1+a)*(‖1-(a:ℂ)*q‖-(1-a*q.re)) := by
  let z : ℂ := 1-(a:ℂ)*q
  have hre : z.re=1-a*q.re := by simp [z]
  have him : z.im= -a*q.im := by simp [z]
  have hsq : ‖z‖^2 = z.re^2 + z.im^2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hle := Complex.re_le_norm z
  have hn : ‖z‖ ≤ 1+a := by
    calc
      _ ≤ ‖(1:ℂ)‖ + ‖(a:ℂ)*q‖ := norm_sub_le _ _
      _ ≤ _ := by rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
                  linarith [mul_le_mul_of_nonneg_left hq ha]
  have hprod := mul_le_mul_of_nonneg_right
    (show ‖z‖+z.re ≤ 2*(1+a) by linarith) (sub_nonneg.mpr hle)
  change _ ≤ 2*(1+a)*(‖z‖-(1-a*q.re))
  rw [← hre]
  nlinarith only [hsq,hprod,congrArg (fun x : ℝ => x^2) him]

private lemma reciprocal_tangent {A d : ℝ} (hA : 0 < A) (hd : 0 < d) :
    3*A-2*d ≤ A^3*(d⁻¹)^2 := by
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hd)]
  nlinarith only [mul_nonneg (sq_nonneg (A-d)) (by linarith : 0 ≤ A+2*d)]

/-- Two necessary inequalities for the angular verifier. The first gives the
Jensen floor on the average of |q|². The second bounds the reciprocal drift
from below in terms of the imaginary second moment. -/
theorem angular_trace_floor {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) {a : ℝ} (ha : 0 < a)
    (hmean : ∑ i, ‖z i‖ = n)
    (hsep : ∀ ξ, (rootPoly z).derivative.eval ξ = 0 → 1 ≤ dist (a:ℂ) ξ) :
    let m := (n:ℝ)-1
    let crit := (rootPoly z).derivative.roots
    let q := fun ξ : ℂ => ((a:ℂ)-ξ)⁻¹
    m ≤ (1+a)^2 * (crit.map (fun ξ => ‖q ξ‖^2)).sum ∧
    a * (crit.map (fun ξ => (q ξ).im^2)).sum ≤ 2*(1+a)*(crit.map (fun ξ => (q ξ).re)).sum := by
  classical
  let P := rootPoly z
  have hnR : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have deg : P.natDegree=n := by simp [P,rootPoly]
  have hd := Polynomial.natDegree_derivative P
  have hne : P.derivative ≠ 0 := by intro e; rw [e,Polynomial.natDegree_zero,deg] at hd; omega
  obtain ⟨w,hw⟩ := BorceaVariance.multiset_fin_enumeration P.derivative.roots
  let k := P.derivative.roots.card
  have hk : (k:ℝ)=(n:ℝ)-1 := by
    dsimp [k]; rw [BorceaVariance.roots_card, hd, deg, Nat.cast_sub (by omega), Nat.cast_one]
  let d := fun j : Fin k => dist (a:ℂ) (w j)
  let q := fun j : Fin k => ((a:ℂ)-w j)⁻¹
  have d1 (j : Fin k) : 1 ≤ d j := by
    apply hsep
    apply (Polynomial.mem_roots hne).mp
    rw [← hw]
    simp [List.mem_ofFn]
  have dp (j : Fin k) : 0 < d j := zero_lt_one.trans_le (d1 j)
  have qi (j : Fin k) : ‖q j‖ = (d j)⁻¹ := by simp [q,d,dist_eq_norm]
  have qu (j : Fin k) : ‖q j‖ ≤ 1 := by rw [qi]; exact inv_le_one_of_one_le₀ (d1 j)
  have hnorm := critical_convex_average hn z (convexOn_norm (convex_univ : Convex ℝ (Set.univ : Set ℂ)))
    (fun _ => Set.mem_univ _) (Set.mem_univ _) norm_zero
  rw [hmean,div_self (by linarith : (n:ℝ)≠0), div_le_one (by linarith)] at hnorm
  change (P.derivative.roots.map norm).sum ≤ _ at hnorm
  rw [← hw, ← hk] at hnorm
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn, Function.comp_def] at hnorm
  have hdtotal : ∑ j, d j ≤ (1+a)*k := by
    calc
      _ ≤ ∑ j, (a+‖w j‖) := by
        apply Finset.sum_le_sum; intro j _
        simpa [d,dist_eq_norm,abs_of_nonneg ha.le] using norm_sub_le (a:ℂ) (w j)
      _ ≤ _ := by simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                             Fintype.card_fin, nsmul_eq_mul]; linarith
  have hf := Finset.sum_le_sum (s:=Finset.univ) (fun (j : Fin k) _ => reciprocal_tangent
    (show 0<1+a by linarith) (dp j))
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, ← qi] at hf
  have hlower : (k:ℝ) ≤ (1+a)^2 * ∑ j, ‖q j‖^2 := by
    apply (mul_le_mul_iff_right₀ (show 0<1+a by linarith)).mp
    nlinarith only [hf, hdtotal]
  have zq (j : Fin k) : 1-(a:ℂ)*q j = -(w j * q j) := by
    have he : (a:ℂ)-w j ≠ 0 := sub_ne_zero.mpr (dist_pos.mp (dp j))
    dsimp [q]; field_simp; ring
  have trace : ∑ j, ‖1-(a:ℂ)*q j‖ ≤ k := by
    refine (Finset.sum_le_sum (s:=Finset.univ) ?_).trans hnorm
    intro j _
    rw [zq,norm_neg,norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (qu _)
  have hangle := Finset.sum_le_sum (s:=Finset.univ) (fun (j:Fin k) _ => angular_point a ha.le (q j) (qu j))
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hangle
  have hu : a * (∑ j, (q j).im^2) ≤ 2*(1+a)*(∑ j, (q j).re) := by
    apply (mul_le_mul_iff_right₀ ha).mp
    nlinarith only [hangle, mul_le_mul_of_nonneg_left trace (by linarith : 0 ≤ 2*(1+a))]
  dsimp only
  change _ ≤ _ * (P.derivative.roots.map _).sum ∧ _ * (P.derivative.roots.map _).sum ≤
    _ * (P.derivative.roots.map _).sum
  have he (f : ℂ → ℝ) : (P.derivative.roots.map f).sum = ∑ j, f (w j) := by
    calc
      _ = ((((List.ofFn w : List ℂ) : Multiset ℂ).map f).sum) :=
        congrArg (fun s : Multiset ℂ => (s.map f).sum) hw.symm
      _ = _ := by simp [List.map_ofFn, List.sum_ofFn, Function.comp_def]
  rw [← hk, he, he, he]
  exact ⟨hlower,hu⟩

private lemma re_moment_cauchy (s : Multiset ℂ) (q : ℂ → ℂ) :
    (s.map (fun z => (q z).re)).sum^2 ≤ (s.card:ℝ) *
      ((s.map (fun z => ‖q z‖^2)).sum - (s.map (fun z => (q z).im^2)).sum) := by
  obtain ⟨w,hw⟩ := BorceaVariance.multiset_fin_enumeration s
  have he (f : ℂ → ℝ) : (s.map f).sum = ∑ j, f (w j) := by
    calc
      _ = ((((List.ofFn w : List ℂ) : Multiset ℂ).map f).sum) :=
        congrArg (fun u : Multiset ℂ => (u.map f).sum) hw.symm
      _ = _ := by simp [List.map_ofFn,List.sum_ofFn,Function.comp_def]
  rw [he,he,he, ← Finset.sum_sub_distrib]
  have hid (j) : ‖q (w j)‖^2-(q (w j)).im^2=(q (w j)).re^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]; ring
  simp only [hid]
  simpa [nsmul_eq_mul] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin s.card => (1:ℝ)) (fun j => (q (w j)).re)

/-- An angular fraction at least 199/200 is impossible under critical
separation throughout the indicated radius interval, in all degrees. -/
theorem high_angular_exclusion_extended {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) {a : ℝ}
    (hal : 47/200 ≤ a) (hah : a ≤ 19/4) (hmean : ∑ i, ‖z i‖ = n)
    (hsep : ∀ ξ, (rootPoly z).derivative.eval ξ = 0 → 1 ≤ dist (a:ℂ) ξ) :
    let crit := (rootPoly z).derivative.roots
    let q := fun ξ : ℂ => ((a:ℂ)-ξ)⁻¹
    (crit.map (fun ξ => (q ξ).im^2)).sum <
      (199/200) * (crit.map (fun ξ => ‖q ξ‖^2)).sum := by
  let C := (rootPoly z).derivative.roots
  let q := fun ξ : ℂ => ((a:ℂ)-ξ)⁻¹
  let S := (C.map (fun ξ => ‖q ξ‖^2)).sum
  let X := (C.map (fun ξ => (q ξ).re)).sum
  let Y := (C.map (fun ξ => (q ξ).im^2)).sum
  let m := (n:ℝ)-1
  have mp : 0 < m := by dsimp [m]; exact sub_pos.mpr (by exact_mod_cast (show 1<n by omega))
  have ha : 0<a := by linarith
  have A : 0<1+a := by linarith
  obtain ⟨hl,hu⟩ := angular_trace_floor hn z ha hmean hsep
  change m ≤ (1+a)^2*S at hl
  change a*Y ≤ 2*(1+a)*X at hu
  have hcard : (C.card:ℝ)=m := by
    dsimp [C,m]
    rw [BorceaVariance.roots_card, Polynomial.natDegree_derivative, show (rootPoly z).natDegree=n by
      simp [rootPoly], Nat.cast_sub (by omega), Nat.cast_one]
  have hc := re_moment_cauchy C q
  rw [hcard] at hc
  change X^2 ≤ m*(S-Y) at hc
  have hp : 0<S := pos_of_mul_pos_right (mp.trans_le hl) (sq_nonneg _)
  change Y < (199/200)*S
  by_contra! h
  have ha2 : (1+a)^2 < 7*(199/200)*a := by
    nlinarith only [hah, mul_nonneg (sub_nonneg.mpr hal) (sub_nonneg.mpr hah)]
  have hX : (1+a)*S < 14*X := by
    apply (mul_lt_mul_iff_right₀ A).mp
    nlinarith only [mul_lt_mul_of_pos_right ha2 hp, mul_le_mul_of_nonneg_left h ha.le, hu]
  have hs := pow_lt_pow_left₀ hX (mul_nonneg A.le hp.le) (by decide : 2≠0)
  nlinarith only [hs, hc, mul_le_mul_of_nonneg_left h mp.le,
    mul_le_mul_of_nonneg_right hl hp.le, sq_pos_of_pos (mul_pos A hp)]

/-- The angular exclusion on the radius interval of the positive-angular
degree-149 box certificate. -/
theorem high_angular_exclusion {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) {a : ℝ}
    (hal : 47/200 ≤ a) (hah : a ≤ 7/10) (hmean : ∑ i, ‖z i‖ = n)
    (hsep : ∀ ξ, (rootPoly z).derivative.eval ξ = 0 → 1 ≤ dist (a:ℂ) ξ) :
    let crit := (rootPoly z).derivative.roots
    let q := fun ξ : ℂ => ((a:ℂ)-ξ)⁻¹
    (crit.map (fun ξ => (q ξ).im^2)).sum <
      (199/200) * (crit.map (fun ξ => ‖q ξ‖^2)).sum :=
  high_angular_exclusion_extended hn z hal (by linarith) hmean hsep

/-- Endpoint and all higher exponents on a continuous high-angular region
extending from the degree-149 positive-angular branch into the radial branch.
The ordinary roots are normalized about a geometric median. -/
theorem high_angular_markedBound_extended {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ)
    (i : Fin n) {a : ℝ} (hmark : z i = (a:ℂ))
    (hal : 47/200 ≤ a) (hah : a ≤ 19/4) (hmean : ∑ i, ‖z i‖ = n)
    (hmedian : ∀ c : ℂ, (∑ j, ‖z j‖) ≤ ∑ j, dist (z j) c)
    (hu : let C := (rootPoly z).derivative.roots
          let q := fun ξ : ℂ => ((a:ℂ)-ξ)⁻¹
          (199/200) * (C.map (fun ξ => ‖q ξ‖^2)).sum ≤ (C.map (fun ξ => (q ξ).im^2)).sum)
    {p : ℝ} (hp : 1≤p) : MarkedBound p z i := by
  apply MarkedBound.mono (p:=1) _ (by norm_num) hp
  have hex : ∃ ξ, (rootPoly z).derivative.eval ξ=0 ∧ dist (a:ℂ) ξ < 1 := by
    by_contra! h
    exact hu.not_gt (high_angular_exclusion_extended hn z hal hah hmean h)
  obtain ⟨ξ,hξ,hd⟩ := hex
  intro c
  refine ⟨ξ,hξ,?_⟩
  simp only [Real.rpow_one, hmark]
  apply hd.le.trans
  rw [le_div_iff₀ (by exact_mod_cast (show 0<n by omega)), one_mul, ← hmean]
  exact hmedian c

/-- Endpoint in the original positive-angular radius range. -/
theorem high_angular_markedBound {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ)
    (i : Fin n) {a : ℝ} (hmark : z i = (a:ℂ))
    (hal : 47/200 ≤ a) (hah : a ≤ 7/10) (hmean : ∑ i, ‖z i‖ = n)
    (hmedian : ∀ c : ℂ, (∑ j, ‖z j‖) ≤ ∑ j, dist (z j) c)
    (hu : let C := (rootPoly z).derivative.roots
          let q := fun ξ : ℂ => ((a:ℂ)-ξ)⁻¹
          (199/200) * (C.map (fun ξ => ‖q ξ‖^2)).sum ≤ (C.map (fun ξ => (q ξ).im^2)).sum)
    {p : ℝ} (hp : 1≤p) : MarkedBound p z i :=
  high_angular_markedBound_extended hn z i hmark hal (by linarith) hmean hmedian hu hp

end Borcea
