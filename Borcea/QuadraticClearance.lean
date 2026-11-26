import Borcea.Definitions
import Borcea.SharpMoment
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Product-slab variance estimates used by `cap` and `marked_eta` in the
33/20 certificate. See the radial deficit argument in `exponent_199.tex`. -/

namespace Borcea

noncomputable def logDeficit (x : ℝ) := x - 1 - Real.log x
noncomputable def powerDeficit (s x : ℝ) := x ^ s - 1 - s * (x - 1)

private noncomputable def deficitSlope (s x : ℝ) := s * ((x ^ s - 1) / (x - 1) - 1)

private lemma deriv_logDeficit {x : ℝ} (hx : 0 < x) :
    HasDerivAt logDeficit (1 - x⁻¹) x :=
  ((hasDerivAt_id x).sub_const 1).sub (Real.hasDerivAt_log hx.ne')

private lemma deriv_powerDeficit {s x : ℝ} (hx : 0 < x) :
    HasDerivAt (powerDeficit s) (s * x ^ (s-1) - s) x := by
  unfold powerDeficit
  convert! (((Real.hasStrictDerivAt_rpow_const_of_ne hx.ne' s).hasDerivAt.sub_const 1).sub
      (((hasDerivAt_id x).sub_const 1).const_mul s)) using 1
  ring

private lemma deficitSlope_mono {s x y : ℝ} (hs : 1 ≤ s) (hx : 0 < x) (hy : 0 < y)
    (hx' : x ≠ 1) (hy' : y ≠ 1) (hxy : x ≤ y) : deficitSlope s x ≤ deficitSlope s y := by
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hs)
  apply sub_le_sub_right
  simpa only [Real.one_rpow] using
    (convexOn_rpow hs).secant_mono (a := (1:ℝ)) (Set.mem_Ici.mpr (by norm_num))
      (Set.mem_Ici.mpr hx.le) (Set.mem_Ici.mpr hy.le) hx' hy' hxy

private lemma deficit_mean_value {s u v : ℝ} (hu : 0 < u) (huv : u < v)
    (h1 : ∀ c ∈ Set.Ioo u v, c ≠ 1) :
    ∃ c ∈ Set.Ioo u v, powerDeficit s v - powerDeficit s u =
      deficitSlope s c * (logDeficit v - logDeficit u) := by
  obtain ⟨c, hc, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (powerDeficit s) (fun y => s*y^(s-1)-s) huv
    (fun y hy => (deriv_powerDeficit (hu.trans_le hy.1)).continuousAt.continuousWithinAt)
    (fun y hy => deriv_powerDeficit (hu.trans hy.1))
    logDeficit (fun y => 1-y⁻¹)
    (fun y hy => (deriv_logDeficit (hu.trans_le hy.1)).continuousAt.continuousWithinAt)
    (fun y hy => deriv_logDeficit (hu.trans hy.1))
  have hcpos := hu.trans hc.1
  have hcne := sub_ne_zero.mpr (h1 c hc)
  refine ⟨c,hc,?_⟩
  rw [Real.rpow_sub_one hcpos.ne'] at he
  dsimp [deficitSlope]
  field_simp [hcpos.ne'] at he
  field_simp [hcne]
  linear_combination -he

theorem logDeficit_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ logDeficit x :=
  sub_nonneg.mpr (Real.log_le_sub_one_of_pos hx)

private theorem logDeficit_pos {x : ℝ} (hx : 0 < x) (h : x ≠ 1) : 0 < logDeficit x :=
  sub_pos.mpr (Real.log_lt_sub_one_of_pos hx h)

theorem logDeficit_strictMono : StrictMonoOn logDeficit (Set.Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun x hx => (deriv_logDeficit (zero_lt_one.trans_le hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx' : 1 < x := hx
    rw [(deriv_logDeficit (zero_lt_one.trans hx')).deriv]
    have := inv_lt_one_of_one_lt₀ hx'
    linarith

/-- Sharp ratio of the power and logarithmic deficits on 0 < x ≤ X.
The derivative ratio is a secant slope of the convex power function. -/
theorem powerDeficit_le_ratio {s x X : ℝ} (hs : 1 ≤ s)
    (hx : 0 < x) (hX : 1 < X) (hcap : x ≤ X) :
    powerDeficit s x ≤ (powerDeficit s X / logDeficit X) * logDeficit x := by
  have gX := logDeficit_pos (zero_lt_one.trans hX) hX.ne'
  have h₁ : powerDeficit s 1 = 0 := by simp [powerDeficit]
  have g₁ : logDeficit 1 = 0 := by simp [logDeficit]
  have finish {k : ℝ} (he : powerDeficit s x = k * logDeficit x)
      (h : k * logDeficit X ≤ powerDeficit s X) :
      powerDeficit s x ≤ powerDeficit s X / logDeficit X * logDeficit x := by
    rw [he]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ gX).2 h) (logDeficit_nonneg hx)
  rcases lt_trichotomy x 1 with h | rfl | h
  · obtain ⟨u,hu,hux⟩ := deficit_mean_value (s := s) hx h (fun _ h => h.2.ne)
    obtain ⟨v,hv,hvX⟩ := deficit_mean_value (s := s) zero_lt_one hX (fun _ h => h.1.ne')
    rw [h₁, g₁] at hux hvX
    have hmono := deficitSlope_mono hs (hx.trans hu.1) (zero_lt_one.trans hv.1)
      hu.2.ne hv.1.ne' (hu.2.trans hv.1).le
    apply finish (k := deficitSlope s u) (by linarith)
    linarith [mul_le_mul_of_nonneg_right hmono gX.le]
  · simp [h₁,g₁]
  · rcases eq_or_lt_of_le hcap with he | hxx
    · subst X
      rw [div_mul_cancel₀ _ gX.ne']
    obtain ⟨u,hu,hux⟩ := deficit_mean_value (s := s) zero_lt_one h (fun _ h => h.1.ne')
    obtain ⟨v,hv,hvX⟩ := deficit_mean_value (s := s) hx hxx
      (fun _ hv => (h.trans hv.1).ne')
    simp only [h₁, g₁, sub_zero] at hux
    have hmono := deficitSlope_mono hs (zero_lt_one.trans hu.1) (hx.trans hv.1)
      hu.1.ne' (h.trans hv.1).ne' (hu.2.trans hv.1).le
    apply finish hux
    have hg := logDeficit_strictMono h.le hX.le hxx
    nlinarith [mul_le_mul_of_nonneg_right hmono (sub_nonneg.mpr hg.le)]

/-- The checker's second, division-free upper bound for the deficit ratio. -/
theorem deficit_ratio_le_curvature {s X : ℝ} (hs : 1 ≤ s) (hX : 1 < X) :
    powerDeficit s X / logDeficit X ≤ s*(s-1)*X^s := by
  let H' (x : ℝ) := s*x^(s-1)-s
  let G' (x : ℝ) := 1-x⁻¹
  have hdH (x : ℝ) (h : 0 < x) : HasDerivAt H' (s*((s-1)*x^(s-1-1))) x := by
    exact (((Real.hasStrictDerivAt_rpow_const_of_ne h.ne' (s-1)).hasDerivAt.const_mul s).sub_const s)
  have hdG (x : ℝ) (h : 0 < x) : HasDerivAt G' (x^2)⁻¹ x := by
    simpa [G'] using (hasDerivAt_inv h.ne').const_sub (1 : ℝ)
  obtain ⟨v,hv,hsec⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (powerDeficit s) H' hX
    (fun x hx => (deriv_powerDeficit (zero_lt_one.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => deriv_powerDeficit (zero_lt_one.trans hx.1)) logDeficit G'
    (fun x hx => (deriv_logDeficit (zero_lt_one.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => deriv_logDeficit (zero_lt_one.trans hx.1))
  obtain ⟨u,hu,hcurv⟩ := exists_ratio_hasDerivAt_eq_ratio_slope H' _ hv.1
    (fun x hx => (hdH _ (zero_lt_one.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => hdH _ (zero_lt_one.trans hx.1)) G' _
    (fun x hx => (hdG _ (zero_lt_one.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => hdG _ (zero_lt_one.trans hx.1))
  have hGv : 0 < G' v := sub_pos.mpr (inv_lt_one_of_one_lt₀ hv.1)
  have hGX := logDeficit_pos (zero_lt_one.trans hX) hX.ne'
  have hup : 0 < u := zero_lt_one.trans hu.1
  have hpow : u^(s-1-1) * u^2 = u^s := by
    rw [← Real.rpow_natCast (x := u) 2, ← Real.rpow_add hup]
    congr 1
    push_cast
    ring
  have hHz : H' 1 = 0 := by simp [H']
  have hGz : G' 1 = 0 := by simp [G']
  rw [hHz, hGz, sub_zero, sub_zero] at hcurv
  have hid := (mul_inv_eq_iff_eq_mul₀ (pow_ne_zero 2 hup.ne')).1 hcurv.symm
  have hder : H' v = G' v * (s*(s-1)*u^s) := by
    linear_combination hid + G' v * s * (s-1) * hpow
  rw [hder, show powerDeficit s 1 = 0 by simp [powerDeficit],
    show logDeficit 1 = 0 by simp [logDeficit], sub_zero, sub_zero] at hsec
  apply (div_le_iff₀ hGX).2
  calc
    _ = (s*(s-1)*u^s) * logDeficit X := by
      apply mul_right_cancel₀ hGv.ne'
      linear_combination -hsec
    _ ≤ _ := by gcongr; exact (hu.2.trans hv.2).le

private lemma powerDeficit_nonneg {s x : ℝ} (hs : 1 ≤ s) (hx : 0 ≤ x) :
    0 ≤ powerDeficit s x := by
  have hh := one_add_mul_self_le_rpow_one_add (s := x-1) (by linarith) hs
  rw [show (1:ℝ)+(x-1) = x by ring] at hh
  dsimp [powerDeficit]
  linarith

private lemma positive_radius {n : ℕ} {z : Fin n → ℂ} {L : ℝ}
    (hL : 0 < L) (hM : L ≤ ∏ j, ‖z j‖) (j : Fin n) : 0 < ‖z j‖ := by
  have h := Finset.prod_ne_zero_iff.mp (hL.trans_le hM).ne' j (Finset.mem_univ _)
  exact lt_of_le_of_ne (norm_nonneg _) h.symm

/-- The product slab gives an additive budget on logarithmic deficits. -/
theorem product_slab_deficit {n : ℕ} (z : Fin n → ℂ) {t L : ℝ}
    (ht : 0 < t) (hL : 0 < L) (hM : L ≤ ∏ j, ‖z j‖) (hm : ∑ j, ‖z j‖ ^ t ≤ n) :
    ∑ j, logDeficit (‖z j‖ ^ t) ≤ -t * Real.log L := by
  have hlog := Real.log_le_log hL hM
  rw [Real.log_prod (fun j _ => (positive_radius hL hM j).ne')] at hlog
  simp only [logDeficit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Real.log_rpow (positive_radius hL hM _),
    ← Finset.mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left hlog ht.le]

/-- Each candidate radius can be bounded either by the total moment or by the
logarithmic deficit. This justifies the native search for a common endpoint X. -/
theorem product_slab_radius_cap {n : ℕ} (z : Fin n → ℂ) {t L X : ℝ}
    (ht : 0 < t) (hL : 0 < L) (hM : L ≤ ∏ j, ‖z j‖) (hm : ∑ j, ‖z j‖ ^ t ≤ n)
    (hX : 1 ≤ X) (hcap : (n : ℝ) ≤ X ∨ -t * Real.log L ≤ logDeficit X)
    (j : Fin n) : ‖z j‖ ^ t ≤ X := by
  rcases hcap with h | h
  · exact ((Finset.single_le_sum (fun k _ => Real.rpow_nonneg (norm_nonneg (z k)) t)
      (Finset.mem_univ j)).trans hm).trans h
  · by_contra! hbad
    have hg := logDeficit_strictMono hX (hX.trans hbad.le) hbad
    have hsmall := Finset.single_le_sum (fun k _ =>
      logDeficit_nonneg (Real.rpow_pos_of_pos (positive_radius hL hM k) t)) (Finset.mem_univ j)
    exact hg.not_ge ((hsmall.trans (product_slab_deficit z ht hL hM hm)).trans h)

private lemma quadratic_excess {n : ℕ} (z : Fin n → ℂ) {t : ℝ}
    (ht : 0 < t) (hm : ∑ j, ‖z j‖ ^ t ≤ n) :
    (∑ j, ‖z j‖ ^ 2) - n ≤ ∑ j, powerDeficit (2/t) (‖z j‖ ^ t) := by
  have he (j : Fin n) : (‖z j‖^t) ^ (2/t) = ‖z j‖^2 := by
    rw [← Real.rpow_mul (norm_nonneg _), show t * (2/t) = 2 by field_simp, Real.rpow_two]
  simp only [powerDeficit, he, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (2:ℝ)/t by positivity) (sub_nonpos.mpr hm)]

/-- The cap used in the 33/20 checker's unmarked product slab, in exact real
arithmetic. Set t = 19/13 for that checker. -/
theorem product_slab_variance_cap {n : ℕ} (hnat : 0 < n) (z : Fin n → ℂ) {t L X : ℝ}
    (ht : 0 < t) (ht2 : t ≤ 2) (hL : 0 < L) (hM : L ≤ ∏ j, ‖z j‖)
    (hm : ∑ j, ‖z j‖ ^ t ≤ n) (hX : 1 < X)
    (hcap : (n : ℝ) ≤ X ∨ -t * Real.log L ≤ logDeficit X) :
    (∑ j, ‖z j‖ ^ 2) / (n : ℝ) ≤ 1 +
      (powerDeficit (2/t) X / logDeficit X) * (-t * Real.log L) / (n : ℝ) := by
  let K := powerDeficit (2/t) X / logDeficit X
  have hs : 1 ≤ 2/t := (one_le_div ht).2 ht2
  have K0 : 0 ≤ K := div_nonneg (powerDeficit_nonneg hs (by linarith)) (logDeficit_nonneg (by linarith))
  have hbudget := product_slab_deficit z ht hL hM hm
  have hfactor : ∑ j, powerDeficit (2/t) (‖z j‖ ^ t) ≤ K * ∑ j, logDeficit (‖z j‖ ^ t) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => powerDeficit_le_ratio hs
      (Real.rpow_pos_of_pos (positive_radius hL hM _) _) hX
      (product_slab_radius_cap z ht hL hM hm hX.le hcap j))
  have h := (quadratic_excess z ht hm).trans (hfactor.trans (mul_le_mul_of_nonneg_left hbudget K0))
  have hn : (0:ℝ) < n := by exact_mod_cast hnat
  apply (div_le_iff₀ hn).2
  change _ ≤ (1 + K * _ / _) * _
  rw [add_mul, one_mul, div_mul_cancel₀ _ hn.ne']
  linarith

/-- The exponential guard used to stop the native quarter-step search. -/
theorem deficit_cap_of_exponential_test {t L X : ℝ} (ht2 : t ≤ 2) (hL : 0 < L)
    (hL1 : L ≤ 1) (hX : 0 < X) (htest : X * Real.exp (1-X) ≤ L^2) :
    -t * Real.log L ≤ logDeficit X := by
  have hlog := Real.log_le_log (mul_pos hX (Real.exp_pos _)) htest
  rw [Real.log_mul hX.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow] at hlog
  dsimp [logDeficit]
  have signL := Real.log_nonpos hL.le hL1
  push_cast at hlog
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht2) signL]

/-- Radius and variance come directly from a normalized configuration at
p=33/20. M is the modulus of the constant coefficient of the monic polynomial. -/
theorem product_slab_variance_33_20 {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) (c : ℂ)
    (hz : ∑ j, z j = 0) (hc : ∑ j, ‖z j-c‖^(33/20:ℝ) ≤ n)
    {L X : ℝ} (hL : 0 < L) (hL1 : L ≤ 1) (hM : L ≤ ‖(rootPoly z).eval 0‖)
    (hX : 1 < X) (hcap : (n : ℝ) ≤ X ∨ X * Real.exp (1-X) ≤ L^2) :
    (∑ j, ‖z j‖ ^ 2) / (n : ℝ) ≤ 1 +
      (powerDeficit (26/19) X / logDeficit X) * (-(19/13) * Real.log L) / (n : ℝ) := by
  have hr := MomentCertificate.sharpCenteredMoment_budget z c hz hc
  have hprod : ‖(rootPoly z).eval 0‖ = ∏ j, ‖z j‖ := by simp [rootPoly, Polynomial.eval_prod]
  rw [hprod] at hM
  have h := product_slab_variance_cap hn z (t := (19/13:ℝ)) (by norm_num) (by norm_num)
    hL hM hr hX (hcap.imp_right (deficit_cap_of_exponential_test (by norm_num) hL hL1
      (zero_lt_one.trans hX)))
  norm_num at h ⊢
  exact h

private lemma powerDeficit_convex {s : ℝ} (hs : 1 ≤ s) :
    ConvexOn ℝ (Set.Ici 0) (powerDeficit s) := by
  have ha : ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ => x - 1) :=
    (concaveOn_id (𝕜 := ℝ) (convex_Ici (0:ℝ))).sub (convexOn_const (1:ℝ) (convex_Ici _))
  exact ((convexOn_rpow hs).sub (concaveOn_const (1:ℝ) (convex_Ici _))).sub
    (ha.smul (zero_le_one.trans hs))

private lemma logDeficit_strictAnti : StrictAntiOn logDeficit (Set.Ioc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · exact fun _ hx => (deriv_logDeficit hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(deriv_logDeficit hx.1).deriv]
    exact sub_neg.mpr ((one_lt_inv₀ hx.1).2 hx.2)

noncomputable def markedDeficitLower (A B : ℝ) : ℝ :=
  if 1 < A then logDeficit A else if B < 1 then logDeficit B else 0

private lemma markedDeficitLower_le {x A B : ℝ} (hx : 0 < x) (hxAB : x ∈ Set.Icc A B) :
    markedDeficitLower A B ≤ logDeficit x := by
  unfold markedDeficitLower
  split_ifs with h h
  · exact logDeficit_strictMono.monotoneOn h.le (h.le.trans hxAB.1) hxAB.1
  · exact logDeficit_strictAnti.antitoneOn ⟨hx,hxAB.2.trans h.le⟩
      ⟨hx.trans_le hxAB.2,h.le⟩ hxAB.2
  · exact logDeficit_nonneg hx

/-- Subtract the marked deficit before bounding the unmarked roots. This is
the analytic upper cap and the empty-slab check in `marked_eta_uncached`.
A and B bound the marked t-power; X bounds the unmarked t-powers. -/
theorem marked_product_slab_variance_cap {n : ℕ} (z : Fin n → ℂ) (i : Fin n)
    {t L A B : ℝ} (ht : 0 < t) (ht2 : t ≤ 2) (hL : 0 < L) (hM : L ≤ ∏ j, ‖z j‖)
    (hm : ∑ j, ‖z j‖ ^ t ≤ n) (hA : 0 ≤ A) (hbound : ‖z i‖^t ∈ Set.Icc A B) :
    let D := -t * Real.log L - markedDeficitLower A B
    0 ≤ D ∧ ∀ X : ℝ, 1 < X → ((n : ℝ) ≤ X ∨ D ≤ logDeficit X) →
      (∑ j, ‖z j‖^2) / (n : ℝ) ≤ 1 +
        (max (powerDeficit (2/t) A) (powerDeficit (2/t) B) +
        (powerDeficit (2/t) X / logDeficit X) * D) / (n : ℝ) := by
  classical
  let S := Finset.univ.erase i
  let x j := ‖z j‖^t
  have hx (j) : 0 < x j := Real.rpow_pos_of_pos (positive_radius hL hM j) _
  have hg (j) := logDeficit_nonneg (hx j)
  have total := product_slab_deficit z ht hL hM hm
  change ∑ j, logDeficit (x j) ≤ _ at total
  rw [← Finset.add_sum_erase Finset.univ (fun j => logDeficit (x j)) (Finset.mem_univ i)] at total
  let D := -t * Real.log L - markedDeficitLower A B
  have hrem : ∑ j ∈ S, logDeficit (x j) ≤ D := by
    dsimp only [D, S]
    linarith [markedDeficitLower_le (hx i) hbound]
  have hn : 0 < (n : ℝ) := by exact_mod_cast i.pos
  have hs : 1 ≤ 2/t := (one_le_div ht).2 ht2
  refine ⟨(Finset.sum_nonneg fun j _ => hg j).trans hrem, ?_⟩
  intro X hX hcap
  let K := powerDeficit (2/t) X / logDeficit X
  have K0 : 0 ≤ K := div_nonneg (powerDeficit_nonneg hs (by linarith))
    (logDeficit_nonneg (by linarith))
  have hXs (j) (hj : j ∈ S) : x j ≤ X := by
    rcases hcap with h | h
    · exact product_slab_radius_cap z ht hL hM hm hX.le (Or.inl h) j
    · by_contra! hb
      exact (logDeficit_strictMono hX.le (hX.le.trans hb.le) hb).not_ge
        (((Finset.single_le_sum (fun k _ => hg k) hj).trans hrem).trans h)
  have hrem' : ∑ j ∈ S, powerDeficit (2/t) (x j) ≤ K * D := by
    calc
      _ ≤ ∑ j ∈ S, K * logDeficit (x j) :=
        Finset.sum_le_sum (fun j hj => powerDeficit_le_ratio hs (hx j) hX (hXs j hj))
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hrem K0
  have hmark := (powerDeficit_convex hs).le_max_of_mem_Icc (Set.mem_Ici.mpr hA)
    (Set.mem_Ici.mpr (hA.trans (hbound.1.trans hbound.2))) hbound
  have hex := quadratic_excess z ht hm
  change _ ≤ ∑ j, powerDeficit (2/t) (x j) at hex
  rw [← Finset.add_sum_erase Finset.univ (fun j => powerDeficit (2/t) (x j)) (Finset.mem_univ i)] at hex
  apply (div_le_iff₀ hn).2
  rw [add_mul, one_mul, div_mul_cancel₀ _ hn.ne']
  change _ ≤ n + (max _ _ + K*D)
  change powerDeficit (2/t) (x i) ≤ _ at hmark
  change ∑ j ∈ Finset.univ.erase i, _ ≤ K * D at hrem'
  linarith

/-- A strict 33/20 counterexample has a strict centered moment budget. -/
theorem strict_centered_moment_33_20 {n : ℕ} (z : Fin n → ℂ) (c : ℂ) (hz : ∑ j, z j=0)
    (hc : ∑ j, ‖z j-c‖^(33/20:ℝ) < n) : ∑ j, ‖z j‖^(19/13:ℝ) < n := by
  let A := ∑ j, ‖z j-c‖^(33/20:ℝ)
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hA : A < n := hc
  let B := ((n:ℝ)+1)/(A+1)
  have hden : 0 < A+1 := by positivity
  have hB : 1 < B := (one_lt_div hden).2 (by linarith)
  have hBA : B*A ≤ n := by
    dsimp [B]
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    nlinarith
  let k := B^((33/20:ℝ)⁻¹)
  have hk : 1 < k := Real.one_lt_rpow hB (by norm_num)
  have hk0 := (zero_lt_one.trans hk).le
  have hkn : ‖(k : ℂ)‖ = k := by simp [Real.norm_of_nonneg hk0]
  have hkp : k^(33/20:ℝ)=B := Real.rpow_inv_rpow (zero_le_one.trans hB.le) (by norm_num)
  have ht := MomentCertificate.sharpCenteredMoment_budget (fun j => (k:ℂ)*z j) ((k:ℂ)*c)
    (by rw [← Finset.mul_sum,hz,mul_zero])
    (by simpa only [← mul_sub, norm_mul, hkn, Real.mul_rpow hk0 (norm_nonneg _),
      ← Finset.mul_sum,hkp] using! hBA)
  simp only [norm_mul,hkn, Real.mul_rpow hk0 (norm_nonneg _), ← Finset.mul_sum] at ht
  by_contra! he
  have hpos : 0 < ∑ j, ‖z j‖^(19/13:ℝ) := (hA0.trans_lt hA).trans_le he
  nlinarith [mul_pos (sub_pos.mpr (Real.one_lt_rpow hk (by norm_num : (0:ℝ)<19/13))) hpos]

/-- The edge M = 1 cannot contain a normalized strict counterexample. -/
theorem strict_centroid_product_33_20 {n : ℕ} (z : Fin n → ℂ) (c : ℂ) (hz : ∑ j, z j=0)
    (hc : ∑ j, ‖z j-c‖^(33/20:ℝ) < n) : ‖(rootPoly z).eval 0‖ < 1 := by
  rw [show ‖(rootPoly z).eval 0‖ = ∏ j, ‖z j‖ by simp [rootPoly, Polynomial.eval_prod]]
  by_contra! hM
  have hpos := positive_radius zero_lt_one hM
  have hm := strict_centered_moment_33_20 z c hz hc
  have hlog := Real.log_nonneg hM
  rw [Real.log_prod (fun j _ => (hpos j).ne')] at hlog
  have hsum := Finset.sum_nonneg (s := Finset.univ) (fun (j : Fin n) _ =>
    logDeficit_nonneg (Real.rpow_pos_of_pos (hpos j) (19/13:ℝ)))
  simp only [logDeficit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Real.log_rpow (hpos _), ← Finset.mul_sum] at hsum
  linarith

end Borcea
