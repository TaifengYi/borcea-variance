import Borcea.Separation
import BorceaVariance.ReciprocalAlgebra
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.RingTheory.SimpleRing.Principal

namespace Borcea
open BorceaVariance

/-- A uniform error bound for the sum of the logarithmic Taylor series.
Summation before taking the modulus retains the signed power sums. -/
theorem log_product_taylor_bound {m : ℕ} (x : Fin m → ℂ) (k : ℕ) {R : ℝ}
    (hR : R < 1) (hx : ∀ j, ‖x j‖ ≤ R) :
    ‖(∑ j, Complex.log (1+x j)) - ∑ j, Complex.logTaylor (k+1) (x j)‖ ≤
      (∑ j, ‖x j‖^(k+1)) * (1-R)⁻¹/(k+1) := by
  rw [← Finset.sum_sub_distrib,Finset.sum_mul,Finset.sum_div]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  refine (Complex.norm_log_sub_logTaylor_le k ((hx j).trans_lt hR)).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) (by linarith [hx j])) (by positivity)

private theorem integral_ne_zero_of_phase (F L : ℝ → ℂ) (θ : ℝ) (hcont : Continuous F)
    (hexp : ∀ t ∈ Set.Icc (0:ℝ) 1, F t = Complex.exp (L t))
    (hθ : ∀ t ∈ Set.Icc (0:ℝ) 1, |(L t).im-θ| < Real.pi/2) :
    (∫ t : ℝ in (0:ℝ)..1, F t) ≠ 0 := by
  let v := Complex.exp (-((θ:ℂ)*Complex.I))
  have hpos (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 < (v*F t).re := by
    rw [hexp t ht,show v=Complex.exp (-(θ*Complex.I)) by rfl,← Complex.exp_add,Complex.exp_re]
    apply mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo _)
    have hh := abs_lt.mp (hθ t ht)
    simp only [Complex.add_im,Complex.neg_im,Complex.mul_I_im,Complex.ofReal_re]
    constructor <;> linarith
  have hc : Continuous (fun t => v * F t) := continuous_const.mul hcont
  have pos := intervalIntegral.integral_pos zero_lt_one (Complex.continuous_re.comp hc).continuousOn
    (fun t ht => (hpos t ⟨ht.1.le,ht.2⟩).le) ⟨0,⟨le_rfl,zero_le_one⟩,hpos 0 ⟨le_rfl,zero_le_one⟩⟩
  have he := intervalIntegral.intervalIntegral_re (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
  change (∫ t : ℝ in (0:ℝ)..1, (v*F t).re) = _ at he
  change 0 < ∫ t : ℝ in (0:ℝ)..1, (v*F t).re at pos
  rw [he,intervalIntegral.integral_const_mul] at pos
  intro h
  simp [h] at pos

/-- A signed-moment enclosure for the arguments of the derivative along its
primitive proves that the primitive misses zero on the whole segment. -/
theorem primitive_nonzero_of_taylor_phase {m : ℕ} (x : Fin m → ℂ) (k : ℕ) (θ : ℝ)
    {R : ℝ} (hR : R < 1) (hx : ∀ j, ‖x j‖ ≤ R)
    (phase : ∀ t ∈ Set.Icc (0:ℝ) 1,
      |(∑ j, Complex.logTaylor (k+1) ((t:ℂ)*x j)).im-θ| +
        (∑ j, ‖(t:ℂ)*x j‖^(k+1))*(1-R)⁻¹/(k+1) < Real.pi/2) :
    (∫ t : ℝ in (0:ℝ)..1, ∏ j, (1+(t:ℂ)*x j)) ≠ 0 := by
  let L (t : ℝ) := ∑ j, Complex.log (1+(t:ℂ)*x j)
  have hr (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (j : Fin m) : ‖(t:ℂ)*x j‖ ≤ R := by
    rw [norm_mul,Complex.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hx j)
  apply integral_ne_zero_of_phase _ L θ (by fun_prop)
  · intro t ht
    rw [show L t = ∑ j, Complex.log (1+(t:ℂ)*x j) by rfl, Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro j _
    exact (Complex.exp_log (Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one
      ((hr t ht j).trans_lt hR)))).symm
  · intro t ht
    let T := ∑ j, Complex.logTaylor (k+1) ((t:ℂ)*x j)
    have h := log_product_taylor_bound (fun j => (t:ℂ)*x j) k hR (hr t ht)
    change ‖L t-T‖ ≤ _ at h
    calc |(L t).im-θ|
      _ = |(T.im-θ)+(L t-T).im| := by rw [Complex.sub_im]; ring_nf
      _ ≤ |T.im-θ|+|(L t-T).im| := abs_add_le _ _
      _ ≤ _ := add_le_add le_rfl ((Complex.abs_im_le_norm _).trans h)
      _ < _ := phase t ht

/-- An angle-free whole-region test, requiring only the norm of the first
signed sum and the sum of the squared moduli. -/
theorem primitive_nonzero_of_phase_budget {m : ℕ} (x : Fin m → ℂ)
    {R : ℝ} (hR : R < 1) (hx : ∀ j, ‖x j‖ ≤ R)
    (hphase : ‖∑ j, x j‖ + (∑ j, ‖x j‖^2)*(1-R)⁻¹ < Real.pi) :
    (∫ t : ℝ in (0:ℝ)..1, ∏ j, (1+(t:ℂ)*x j)) ≠ 0 := by
  let X := ∑ j, x j
  apply primitive_nonzero_of_taylor_phase x 1 (X.im/2) hR hx
  intro t ht
  have htay (w : ℂ) : Complex.logTaylor 2 w = w := by
    norm_num [Complex.logTaylor,Finset.sum_range_succ]
  simp only [show 1+1=2 by decide,htay,← Finset.mul_sum]
  have hab : |t-1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have ha : |((t:ℂ)*X).im-X.im/2| ≤ ‖X‖/2 := by
    rw [Complex.im_ofReal_mul,show t*X.im-X.im/2=(t-1/2)*X.im by ring,abs_mul]
    exact (mul_le_mul hab (Complex.abs_im_le_norm X) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hsq : ∑ j, ‖(t:ℂ)*x j‖^2 ≤ ∑ j, ‖x j‖^2 := by
    apply Finset.sum_le_sum
    intro j _
    rw [norm_mul,Complex.norm_of_nonneg ht.1]
    exact pow_le_pow_left₀ (mul_nonneg ht.1 (norm_nonneg _)) (mul_le_of_le_one_left (norm_nonneg _) ht.2) _
  have hp := mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr (sub_nonneg.mpr hR.le))
  dsimp only [X] at ha ⊢
  norm_num only [Nat.cast_one] at *
  linarith only [ha,hp,hphase]

/-- The reciprocal-coordinate phase test at any point of the entire disk. -/
theorem primitive_nonzero_of_register {m : ℕ} (hm : 0 < m) (q : Fin m → ℂ)
    {R : ℝ} (hR : R < 1) (hq : ∀ j, ‖q j‖ ≤ 1)
    (hphase : R*m*‖mean q‖ + R^2*m*secondMoment q/(1-R) < Real.pi)
    (Y : ℂ) (hY : ‖Y‖ ≤ R) :
    (∫ t : ℝ in (0:ℝ)..1, ∏ j, (1+(t:ℂ)*((-Y)*q j))) ≠ 0 := by
  apply primitive_nonzero_of_phase_budget (fun j => (-Y)*q j) hR
  · intro j
    rw [norm_mul,norm_neg]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hq j)).trans hY
  · rw [← Finset.mul_sum,sum_eq_card_mul_mean hm q,norm_mul,norm_neg,norm_mul,Complex.norm_natCast]
    simp only [norm_mul,norm_neg,mul_pow,← Finset.mul_sum,sum_sq_eq_card_mul_secondMoment hm q]
    have hY₂ := pow_le_pow_left₀ (norm_nonneg Y) hY 2
    have h₁ := mul_le_mul_of_nonneg_right hY (mul_nonneg (Nat.cast_nonneg m) (norm_nonneg (mean q)))
    have h₂ := mul_le_mul_of_nonneg_right hY₂ (mul_nonneg (Nat.cast_nonneg m) (QuadraticTangZhang.secondMoment_nonneg q))
    have h₃ := mul_le_mul_of_nonneg_right h₂ (inv_nonneg.mpr (sub_nonneg.mpr hR.le))
    refine (add_le_add h₁ h₃).trans_lt ?_
    simpa only [div_eq_mul_inv,mul_assoc] using hphase

/-- A successful single phase inequality separates every other ordinary root
from the real marked zero, uniformly on the disk. -/
theorem ordinary_separation_of_phase {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) (i : Fin n)
    (hs : (rootPoly z).derivative.eval (z i) ≠ 0) (a : ℝ) (ha : z i=(a:ℂ))
    (ζ : Fin (n-1) → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots)
    (hf : ∀ j, 1 ≤ ‖(a:ℂ)-ζ j‖) {R : ℝ} (hR : R < 1)
    (hphase : let q := reciprocalFamily a ζ
      R*((n-1:ℕ):ℝ)*‖mean q‖ + R^2*((n-1:ℕ):ℝ)*secondMoment q/(1-R) < Real.pi) :
    ∀ j : Fin n, j ≠ i → R < dist (z i) (z j) := by
  let q := reciprocalFamily a ζ
  have hq (j : Fin (n-1)) : ‖q j‖ ≤ 1 := by
    change ‖((a:ℂ)-ζ j)⁻¹‖ ≤ 1
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (hf j)
  intro j hji
  by_contra! he
  let Y := z i-z j
  have hY : ‖Y‖ ≤ R := by simpa only [dist_eq_norm] using he
  have hp := primitive_nonzero_of_register (by omega : 0 < n-1) q hR hq hphase Y hY
  have hi := markedPrimitive_integral z i hs Y
  rw [← hζ,ha] at hi
  simp only [Multiset.map_coe,Multiset.prod_coe,List.map_ofFn,List.prod_ofFn,Function.comp_def] at hi
  have heq (t : ℝ) : (∏ k, (1+((a:ℂ)-ζ k)⁻¹*((-Y)*t))) = ∏ k, (1+(t:ℂ)*((-Y)*q k)) := by
    apply Finset.prod_congr rfl
    intro k _
    dsimp [q,reciprocalFamily]; ring
  simp_rw [heq] at hi
  apply hp
  rw [← hi]
  have hj' := Finset.mem_erase.mpr ⟨hji,Finset.mem_univ j⟩
  have hne : z i-z j ≠ 0 := by
    intro hv
    apply hs
    rw [derivative_eval_mark]
    exact Finset.prod_eq_zero hj' hv
  simp only [markedPrimitive,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_one,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  apply Finset.prod_eq_zero hj'
  exact sub_eq_zero.mpr (inv_mul_cancel₀ hne).symm

/-- One entire register rectangle admits separation 8/n in all degrees n≥21. -/
theorem ordinary_separation_quarter {n : ℕ} (hn : 21 ≤ n) (z : Fin n → ℂ) (i : Fin n)
    (hs : (rootPoly z).derivative.eval (z i) ≠ 0) (a : ℝ) (ha : z i=(a:ℂ))
    (ζ : Fin (n-1) → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots)
    (hf : ∀ j, 1 ≤ ‖(a:ℂ)-ζ j‖)
    (hr : ‖mean (reciprocalFamily a ζ)‖ ≤ 1/4)
    (hsq : secondMoment (reciprocalFamily a ζ) ≤ 1/4) :
    ∀ j : Fin n, j ≠ i → 8/(n:ℝ) < dist (z i) (z j) := by
  have hn' : (21:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hR : 8/(n:ℝ) < 1 := (div_lt_one hp).2 (by linarith)
  let q := reciprocalFamily a ζ
  apply ordinary_separation_of_phase (by omega) z i hs a ha ζ hζ hf hR
  dsimp only
  have h₁ := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 8/(n:ℝ)*((n-1:ℕ):ℝ))
  have h₂ := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (8/(n:ℝ))^2*((n-1:ℕ):ℝ))
  apply lt_of_le_of_lt (add_le_add h₁ (div_le_div_of_nonneg_right h₂ (sub_nonneg.mpr hR.le)))
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  have he : 8/(n:ℝ)*(n-1)*(1/4) + ((8/(n:ℝ))^2*(n-1)*(1/4))/(1-8/(n:ℝ)) =
      2*(n-1)/((n:ℝ)-8) := by
    rw [show 1-8/(n:ℝ) = ((n:ℝ)-8)/n by field_simp]
    field_simp [hp.ne',show (n:ℝ)-8 ≠ 0 by linarith]
    ring
  rw [he]
  exact lt_of_le_of_lt ((div_le_iff₀ (by linarith : 0 < (n:ℝ)-8)).2 (by linarith))
    Real.pi_gt_d2

end Borcea
