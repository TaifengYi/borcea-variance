import Borcea.Angular149
import Borcea.ExteriorIntegral

/-! Degree 149, small reciprocal imaginary second moment on the median-to-mark
segment. The argument bounds the phase of the normalized derivative product. -/

namespace Borcea

open scoped Interval

private lemma unit_prod_error {ι : Type*} [DecidableEq ι] (s : Finset ι) (u : ι → ℂ)
    (hu : ∀ j, ‖u j‖ = 1) : ‖(∏ j ∈ s, u j) - 1‖ ≤ ∑ j ∈ s, ‖u j - 1‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      show u j * (∏ k ∈ s, u k) - 1 = (u j - 1) + u j * ((∏ k ∈ s, u k) - 1) by ring]
    exact (norm_add_le _ _).trans (by rw [norm_mul, hu j, one_mul]; linarith)

private lemma segment_product_re {k : ℕ} (q : Fin k → ℂ) (hq : ∀ j, ‖q j‖ ≤ 1)
    (hs : ∑ j, |(q j).im| ≤ 1/20) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 7/10) :
    (97/100 : ℝ) * (1-b)^k ≤ (∏ j, (1-(b:ℂ)*q j)).re := by
  classical
  let f (j : Fin k) : ℂ := 1-(b:ℂ)*q j
  have hre (j) : 1-b ≤ (f j).re := by
    have := mul_le_mul_of_nonneg_left ((Complex.re_le_norm (q j)).trans (hq j)) hb
    simp [f]; linarith
  have hn (j) : 3/10 ≤ ‖f j‖ := by linarith [hre j, Complex.re_le_norm (f j)]
  have hn0 (j) : 0 < ‖f j‖ := by linarith [hn j]
  let u (j : Fin k) : ℂ := f j / (‖f j‖ : ℂ)
  have hu (j) : ‖u j‖=1 := by simp [u,(hn0 j).ne']
  have hue (j) : ‖u j - 1‖ ≤ (14/3)*|(q j).im| := by
    have hh := Complex.norm_le_abs_re_add_abs_im (f j - (‖f j‖ : ℂ))
    have hj := Complex.norm_le_abs_re_add_abs_im (f j)
    have hr : 0 ≤ (f j).re := by linarith [hre j]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero,
      abs_of_nonpos (sub_nonpos.mpr (Complex.re_le_norm _))] at hh
    rw [abs_of_nonneg hr] at hj
    have hIm : |(f j).im| = b*|(q j).im| := by simp [f,abs_mul,abs_of_nonneg hb]
    rw [hIm] at hh hj
    rw [show u j-1=(f j-(‖f j‖:ℂ))/(‖f j‖:ℂ) by
      dsimp [u]; field_simp [Complex.ofReal_ne_zero.mpr (hn0 j).ne'] ]
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      div_le_iff₀ (hn0 j)]
    nlinarith only [hh,hj,mul_le_mul_of_nonneg_right hb' (abs_nonneg (q j).im),
      mul_le_mul_of_nonneg_right (hn j) (abs_nonneg (q j).im)]
  let U := ∏ j, u j
  have hU : ‖U‖ = 1 := by simp [U,norm_prod,hu]
  have he : ‖U-1‖ ≤ 7/30 := calc
    _ ≤ ∑ j, ‖u j-1‖ := unit_prod_error _ u hu
    _ ≤ ∑ j, (14/3)*|(q j).im| := Finset.sum_le_sum fun j _ => hue j
    _ ≤ _ := by rw [← Finset.mul_sum]; linarith
  have he2 := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,hU] at he2
  simp only [one_pow,map_one,mul_one] at he2
  have hRU : 97/100 ≤ U.re := by linarith
  have hfac (j) : f j = (‖f j‖:ℂ)*u j := by
    dsimp [u]; field_simp [Complex.ofReal_ne_zero.mpr (hn0 j).ne']
  have hF : (∏ j, f j) = ((∏ j, ‖f j‖ : ℝ):ℂ)*U := by
    rw [Complex.ofReal_prod,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => hfac j
  change _ ≤ (∏ j, f j).re
  rw [hF,Complex.re_ofReal_mul]
  have hnorm : (1-b)^k ≤ ∏ j, ‖f j‖ := by
    simpa using Finset.prod_le_prod (s:=Finset.univ) (f:=fun _ : Fin k => 1-b)
      (g:=fun j => ‖f j‖) (fun _ _ => by linarith) (fun j _ => (hre j).trans (Complex.re_le_norm _))
  rw [mul_comm _ U.re]
  exact mul_le_mul (by exact hRU) hnorm (by positivity [show 0 ≤ 1-b by linarith]) (by linarith)

private lemma small_mark_scalar {a : ℝ} (ha : a ≤ 7/10) :
    a * Real.exp (1-a) < 96/100 := by
  have h1 : a ≤ (7/10)*Real.exp (a-7/10) := by nlinarith only [Real.add_one_le_exp (a-7/10), ha]
  have h2 : Real.exp (3/10) < 136/100 := by
    apply lt_of_pow_lt_pow_left₀ 10 (by norm_num)
    rw [← Real.exp_nat_mul,show ((10:ℕ):ℝ)*(3/10) = 3 by norm_num,
        show (3:ℝ)= (3:ℕ)*(1:ℝ) by norm_num,Real.exp_nat_mul]
    exact (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos _).le (by decide : 3 ≠ 0)).trans
      (by norm_num)
  have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1-a)).le
  rw [mul_assoc,← Real.exp_add,show a-7/10+(1-a)=3/10 by ring] at this
  linarith

private lemma segment_integral_lower {k : ℕ} (hk : k = 148) (q : Fin k → ℂ)
    (hq : ∀ j, ‖q j‖ ≤ 1) (hs : ∑ j, |(q j).im| ≤ 1/20)
    {a : ℝ} (ha : 23/100 ≤ a) (ha' : a ≤ 7/10) :
    96/100 < a*149*‖∫ t : ℝ in 0..1, ∏ j, (1-((a*t:ℝ):ℂ)*q j)‖ := by
  subst k
  let F (t : ℝ) : ℂ := ∏ j, (1-((a*t:ℝ):ℂ)*q j)
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hG : Continuous (fun t : ℝ => (97/100 : ℝ)*(1-a*t)^148) := by fun_prop
  have ha0 : 0 ≤ a := by linarith
  have hmon := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) (a:=(0:ℝ)) (b:=1) zero_le_one
    (hG.intervalIntegrable _ _) ((Complex.continuous_re.comp hF).intervalIntegrable _ _)
    (fun t ht => segment_product_re q hq hs (mul_nonneg ha0 ht.1)
        ((mul_le_of_le_one_right ha0 ht.2).trans ha'))
  change (∫ t : ℝ in 0..1, (97/100 : ℝ)*(1-a*t)^148) ≤
    ∫ t : ℝ in 0..1, RCLike.re (F t) at hmon
  rw [intervalIntegral.intervalIntegral_re (hF.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hmon
  have hnorm := hmon.trans (Complex.re_le_norm _)
  have hd (t : ℝ) : HasDerivAt (fun x : ℝ => -(1-a*x)^149) (a*149*(1-a*t)^148) t := by
    have d : HasDerivAt (fun x : ℝ => 1-a*x) (-a) t := by
      exact (hasDerivAt_const_mul (x := t) a).const_sub 1
    apply ((d.pow 149).neg).congr_deriv
    change -(((149:ℝ)*(1-a*t)^148)* -a) = a*149*(1-a*t)^148
    rw [mul_neg,neg_neg,mul_comm _ a,mul_assoc]
  have hg := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1) (fun t _ => hd t)
    ((by fun_prop : Continuous (fun t : ℝ => a*149*(1-a*t)^148)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hg
  simp only [mul_zero,sub_zero,one_pow,mul_one,sub_neg_eq_add] at hg
  have htail := pow_le_pow_left₀ (by linarith : 0 ≤ 1-a) (by linarith : 1-a ≤ 77/100) 149
  have ht : (77/100:ℝ)^149 < 1/1000 := by norm_num
  change _ < a*149*‖∫ t : ℝ in 0..1, F t‖
  nlinarith only [hg,htail,ht,mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ a*149)]

/-- Every normalized degree-149 configuration in the full closed radius interval
[23/100,7/10] satisfies the marked bound when the reciprocal imaginary second
moment is at most one ten-millionth of the reciprocal squared-norm sum. -/
theorem degree149_low_angular_markedBound (z : Fin 149 → ℂ) (i : Fin 149) {a : ℝ}
    (hmark : z i = (a:ℂ)) (ha : 23/100 ≤ a) (ha' : a ≤ 7/10)
    (hmean : ∑ j, ‖z j‖ = 149)
    (hmedian : ∀ c : ℂ, (∑ j, ‖z j‖) ≤ ∑ j, dist (z j) c)
    (hang : let C := (rootPoly z).derivative.roots
            let q := fun ξ : ℂ => ((a:ℂ)-ξ)⁻¹
            (C.map (fun ξ => (q ξ).im^2)).sum ≤
              (1/10000000) * (C.map (fun ξ => ‖q ξ‖^2)).sum)
    {p : ℝ} (hp : 1 ≤ p) : MarkedBound p z i := by
  classical
  apply MarkedBound.mono (p:=1) _ (by norm_num) hp
  have ha0 : 0 < a := by linarith
  suffices h : ∃ ξ, (rootPoly z).derivative.eval ξ = 0 ∧ dist (a:ℂ) ξ ≤ 1 by
    obtain ⟨ξ,hξ,hd⟩ := h
    intro c
    refine ⟨ξ,hξ,?_⟩
    simp only [Real.rpow_one,hmark]
    apply hd.trans
    have := hmedian c
    rw [hmean] at this
    norm_num
    linarith
  by_contra! hsep
  let C := (rootPoly z).derivative.roots
  let k := C.card
  have hk : k = 148 := by
    dsimp [k,C]
    rw [BorceaVariance.roots_card, Polynomial.natDegree_derivative]
    simp [rootPoly]
  obtain ⟨w,hw⟩ := BorceaVariance.multiset_fin_enumeration C
  let q (j : Fin k) := ((a:ℂ)-w j)⁻¹
  have hq (j : Fin k) : ‖q j‖ ≤ 1 := by
    have hmem : w j ∈ C := by rw [← hw]; simp [List.mem_ofFn]
    have hd := hsep (w j) (Polynomial.isRoot_of_mem_roots hmem)
    simpa [q,dist_eq_norm] using inv_le_one_of_one_le₀ hd.le
  change (C.map _).sum ≤ _*(C.map _).sum at hang
  rw [← hw] at hang
  simp only [Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn,Function.comp_def] at hang
  change ∑ j, (q j).im^2 ≤ (1/10000000)*∑ j, ‖q j‖^2 at hang
  have hss : ∑ j, ‖q j‖^2 ≤ 148 := by
    calc
      _ ≤ ∑ _ : Fin k, (1:ℝ)^2 := Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hq j) _
      _ = _ := by simp [hk]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin k => (1:ℝ)) (fun j => |(q j).im|)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,hk,nsmul_eq_mul,
    Nat.cast_ofNat,mul_one,sq_abs] at hcs
  have hsum : ∑ j, |(q j).im| ≤ 1/20 := by nlinarith only [hcs,hang,hss,sq_nonneg ((∑ j, |(q j).im|)-1/20)]
  have hlo := segment_integral_lower hk q hq hsum ha ha'
  have hupper := exterior_primitive_bound (by decide : 2 ≤ 149) z i 0
    (by simpa [hmark] using ha0.ne') (by simpa using hmean)
    (fun ξ hξ => by rw [hmark]; exact (hsep ξ hξ).le)
  rw [hmark] at hupper
  change 149 * ‖∫ t : ℝ in 0..1, (C.map _).prod‖ ≤ _ at hupper
  rw [← hw] at hupper
  simp only [Multiset.map_coe,Multiset.prod_coe,List.map_ofFn,List.prod_ofFn,Function.comp_def,
    zero_sub,neg_mul,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha0] at hupper
  have he (t : ℝ) (j : Fin k) :
      1 + ((a:ℂ) - w j)⁻¹ * -((a:ℂ)*(t:ℂ)) = 1-((a*t:ℝ):ℂ)*q j := by
    simp only [q,Complex.ofReal_mul]; ring
  simp_rw [he] at hupper
  nlinarith only [hlo,mul_le_mul_of_nonneg_left hupper ha0.le,small_mark_scalar ha']

end Borcea
