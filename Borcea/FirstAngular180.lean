import Borcea.UniformScalar
import Borcea.AngularDisk
import Borcea.CriticalMoments
import Mathlib.Tactic.IntervalCases

/-! Exact comparisons on the first positive-angular parent of the degree
180–189 source packet, whose radius interval is [0.196, 0.225]. -/

namespace Borcea

private noncomputable def markedProductSquare (n : ℕ) (b : ℝ) :=
  (((n:ℝ)^2+(((n:ℝ)-1)^2-1)*b^2)/((n:ℝ)-1)^2)^(n-1)

private lemma square_bound_at {n : ℕ} (hn : 180 ≤ n) (z : Fin n → ℂ) (i : Fin n)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 6/25) (hmark : z i = (a:ℂ))
    (hsum : ∑ j, ‖z j‖ = n) (hm : ∀ c : ℂ, (∑ j, ‖z j‖) ≤ ∑ j, dist (z j) c) :
    ‖(rootPoly z).derivative.eval (z i)‖^2 ≤ markedProductSquare n b := by
  have hsum' := Finset.sum_erase_add Finset.univ (fun j => ‖z j‖) (Finset.mem_univ i)
  rw [hsum,hmark,Complex.norm_real,Real.norm_of_nonneg ha] at hsum'
  have h := largeDegree_scalar_quadratic (by omega : 149 ≤ n) z i ha (hab.trans hb) hsum' hm
  rw [derivative_eval_mark,norm_prod]
  simp only [dist_eq_norm, ← hmark] at h
  apply h.trans
  dsimp [markedProductSquare]
  have hn' : (180:ℝ) ≤ n := by exact_mod_cast hn
  have hm1 : 1 ≤ (n:ℝ)-1 := by linarith
  have hcoef : 0 ≤ ((n:ℝ)-1)^2-1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hm1) (by linarith : 0 ≤ (n:ℝ)-1+1)]
  apply pow_le_pow_left₀ (by positivity)
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab 2) hcoef) _

set_option maxHeartbeats 1000000 in
private lemma packet_comparisons {n : ℕ} (h₀ : 180 ≤ n) (h₁ : n ≤ 189) :
    markedProductSquare n (9/40) < ((n:ℝ)*(71/50))^2 ∧
      markedProductSquare n (43/200) < (n:ℝ)^2 := by
  interval_cases n <;> norm_num [markedProductSquare]

/-- The normalized critical-distance product is below 1.42 on the entire
first parent, at every angle. This closes all seven source strata whose
dyadic product lower edge is at least 2. -/
theorem first_angular180_product_cap {n : ℕ} (h₀ : 180 ≤ n) (h₁ : n ≤ 189)
    (z : Fin n → ℂ) (i : Fin n) {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 9/40)
    (hmark : z i = (a:ℂ)) (hsum : ∑ j, ‖z j‖ = n)
    (hm : ∀ c : ℂ, (∑ j, ‖z j‖) ≤ ∑ j, dist (z j) c) :
    ‖(rootPoly z).derivative.eval (z i)‖ < (n:ℝ)*(71/50) := by
  have he := (square_bound_at h₀ z i ha hb (by norm_num) hmark hsum hm).trans_lt
    (packet_comparisons h₀ h₁).1
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  nlinarith only [he,mul_pos hn (by norm_num : (0:ℝ)<71/50)]

/-- All angles on the initial part of the first parent, including its
former scalar-to-Fock seam, at every exponent at least one. -/
theorem first_angular180_inner {n : ℕ} (h₀ : 180 ≤ n) (h₁ : n ≤ 189)
    (z : Fin n → ℂ) (i : Fin n) {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 43/200)
    (hmark : z i = (a:ℂ)) (hsum : ∑ j, ‖z j‖ = n)
    (hm : ∀ c : ℂ, (∑ j, ‖z j‖) ≤ ∑ j, dist (z j) c) {p : ℝ} (hp : 1 ≤ p) :
    MarkedBound p z i := by
  have he := (square_bound_at h₀ z i ha hb (by norm_num) hmark hsum hm).trans_lt
    (packet_comparisons h₀ h₁).2
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hd : ‖(rootPoly z).derivative.eval (z i)‖ ≤ (n:ℝ) := by nlinarith only [he,hn]
  obtain ⟨ξ,hξ,hclose⟩ := critical_in_disk_of_derivative_bound (by omega : 2 ≤ n) z (z i)
    (by norm_num : (0:ℝ) ≤ 1) (by simpa using hd)
  apply MarkedBound.mono (p:=1) _ (by norm_num) hp
  intro c
  refine ⟨ξ,hξ,?_⟩
  simp only [Real.rpow_one]
  apply hclose.trans
  rw [le_div_iff₀ hn,one_mul,← hsum]
  exact hm c

private lemma second_log_atom {u : ℂ} {r : ℝ} (hu : ‖u‖ ≤ r) (hr : r < 1) :
    -Real.log ‖1-u‖ ≤ (u+u^2/2).re + r^3/(3*(1-r)) := by
  have he := (Complex.re_le_norm _).trans
    (Complex.norm_log_one_sub_inv_add_logTaylor_neg_le 2 (hu.trans_lt hr))
  have ht : Complex.logTaylor (2+1) (-u) = -(u+u^2/2) := by
    norm_num [Complex.logTaylor,Finset.sum_range_succ]; ring
  rw [ht,Complex.add_re,Complex.log_re,norm_inv,Real.log_inv,Complex.neg_re] at he
  norm_num at he
  have hp := pow_le_pow_left₀ (norm_nonneg _) hu 3
  have hi : (1-‖u‖)⁻¹ ≤ (1-r)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have hm := mul_le_mul hp hi (inv_nonneg.mpr (by linarith)) (pow_nonneg ((norm_nonneg _).trans hu) _)
  rw [div_mul_eq_div_div,div_eq_mul_inv (r^3/3)]
  rw [Complex.add_re,Complex.div_ofNat_re]
  linarith

private lemma real_probe_drop (P : Polynomial ℂ) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hne : P.eval (a:ℂ) ≠ 0) (hsep : ∀ ξ ∈ P.roots, 1 ≤ dist (a:ℂ) ξ) :
    let q := fun ξ : ℂ => ((a:ℂ)-ξ)⁻¹
    let C := P.roots
    Real.log ‖P.eval (a:ℂ)‖-Real.log ‖P.eval 0‖ ≤
      a*((C.map (fun ξ => (q ξ).re)).sum) +
      a^2*((C.map (fun ξ => ‖q ξ‖^2)).sum-2*(C.map (fun ξ => (q ξ).im^2)).sum)/2 +
      (C.card:ℝ)*(a^3/(3*(1-a))) := by
  let q := fun ξ : ℂ => ((a:ℂ)-ξ)⁻¹
  have haC : ‖(a:ℂ)‖=a := by rw [Complex.norm_real,Real.norm_of_nonneg ha]
  have he := log_probe_identity P a a hne hsep (haC.trans_lt ha')
  rw [sub_self] at he
  rw [he]
  have hx (ξ : ℂ) (hξ : ξ ∈ P.roots) : ‖(a:ℂ)*q ξ‖ ≤ a := by
    rw [norm_mul,haC]
    exact mul_le_of_le_one_right ha ((norm_inv _).trans_le (inv_le_one_of_one_le₀
      (by simpa [dist_eq_norm] using hsep ξ hξ)))
  have hterm (y : ℂ) : ((a:ℂ)*y+((a:ℂ)*y)^2/2).re =
      a*y.re + a^2*(‖y‖^2-2*y.im^2)/2 := by
    rw [Complex.sq_norm y,Complex.normSq_apply]
    simp only [pow_two,Complex.add_re,Complex.div_ofNat_re,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]; ring
  have hf (s : Multiset ℂ) (hs : ∀ ξ ∈ s, ξ ∈ P.roots) :
      -(s.map (fun ξ => Real.log ‖1-(a:ℂ)*q ξ‖)).sum ≤
      a*(s.map (fun ξ => (q ξ).re)).sum +
      a^2*((s.map (fun ξ => ‖q ξ‖^2)).sum-2*(s.map (fun ξ => (q ξ).im^2)).sum)/2 +
      (s.card:ℝ)*(a^3/(3*(1-a))) := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons ξ s ih =>
      have hz := second_log_atom (hx ξ (hs _ (Multiset.mem_cons_self _ _))) ha'
      rw [hterm] at hz
      have hh := ih (fun z hz => hs z (Multiset.mem_cons_of_mem hz))
      simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
      linarith
  simpa only [q,div_eq_mul_inv] using hf P.roots (fun _ h => h)

/-- On the entire first 180–189 radius parent, the zero-centered probe
excludes the angular/drift region `U ≥ ρ + 0.39`. In source coordinates
the displayed hypothesis is exactly this comparison after clearing the
positive second reciprocal moment and the positive radius. -/
theorem first_angular180_drift {n : ℕ} (h₀ : 180 ≤ n) (h₁ : n ≤ 189)
    (z : Fin n → ℂ) (i : Fin n) {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 9/40)
    (hmark : z i = (a:ℂ)) (hsum : ∑ j, ‖z j‖ = n)
    (hm : ∀ c : ℂ, (∑ j, ‖z j‖) ≤ ∑ j, dist (z j) c)
    (hregion : let C := (rootPoly z).derivative.roots
               let q := fun ξ : ℂ => ((a:ℂ)-ξ)⁻¹
               (C.map (fun ξ => (q ξ).re)).sum ≤ a*((C.map (fun ξ => (q ξ).im^2)).sum -
                 (39/100)*(C.map (fun ξ => ‖q ξ‖^2)).sum))
    {p : ℝ} (hp : 1 ≤ p) : MarkedBound p z i := by
  let D := (rootPoly z).derivative
  let C := D.roots
  let q := fun ξ : ℂ => ((a:ℂ)-ξ)⁻¹
  let X := (C.map (fun ξ => (q ξ).re)).sum
  let Y := (C.map (fun ξ => (q ξ).im^2)).sum
  let S := (C.map (fun ξ => ‖q ξ‖^2)).sum
  have hn : (180:ℝ) ≤ n := by exact_mod_cast h₀
  have hn' : (n:ℝ) ≤ 189 := by exact_mod_cast h₁
  have hcc : (C.card:ℝ)=(n:ℝ)-1 := by
    dsimp [C,D]
    rw [BorceaVariance.roots_card,Polynomial.natDegree_derivative,show (rootPoly z).natDegree=n by
      simp [rootPoly],Nat.cast_sub (by omega),Nat.cast_one]
  have hex : ∃ ξ, D.eval ξ=0 ∧ dist (a:ℂ) ξ ≤ 1 := by
    by_contra! hfail
    have hsep (ξ : ℂ) (hξ : ξ ∈ C) := (hfail ξ (Polynomial.isRoot_of_mem_roots hξ)).le
    have hDa : D.eval (a:ℂ) ≠ 0 := by intro h; have hh := hfail _ h; rw [dist_self] at hh; linarith
    have hDz : D.eval 0 ≠ 0 := by
      intro h
      have hh := hfail _ h
      rw [dist_zero_right,Complex.norm_real,Real.norm_of_nonneg ha] at hh
      linarith
    have hS : S ≤ (C.card:ℝ) := by
      have hlen (s : Multiset ℂ) (hs : ∀ ξ ∈ s, ξ ∈ C) :
          (s.map (fun ξ => ‖q ξ‖^2)).sum ≤ (s.card:ℝ) := by
        induction s using Multiset.induction_on with
        | empty => simp
        | cons ξ s ih =>
          have hi : ‖q ξ‖ ≤ 1 := (norm_inv _).trans_le (inv_le_one_of_one_le₀
            (by simpa [dist_eq_norm] using hsep ξ (hs _ (Multiset.mem_cons_self _ _))))
          have hs' := ih (fun ξ h => hs _ (Multiset.mem_cons_of_mem h))
          simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
          nlinarith [pow_le_pow_left₀ (norm_nonneg _) hi 2]
      exact hlen C (fun _ h => h)
    have hlog := real_probe_drop D ha (by linarith) hDa hsep
    change Real.log ‖D.eval (a:ℂ)‖-Real.log ‖D.eval 0‖ ≤
      a*X+a^2*(S-2*Y)/2+(C.card:ℝ)*(a^3/(3*(1-a))) at hlog
    change X ≤ a*(Y-(39/100)*S) at hregion
    have h₃ : a^3/(3*(1-a)) ≤ (9/40:ℝ)^3/(3*(1-9/40)) :=
      div_le_div₀ (by norm_num) (pow_le_pow_left₀ ha hb 3) (by linarith) (by linarith)
    have hc := mul_le_mul (show (C.card:ℝ) ≤ 188 by linarith) h₃
      (div_nonneg (pow_nonneg ha _) (by linarith)) (by norm_num)
    have h₂ := mul_le_mul (pow_le_pow_left₀ ha hb 2)
      (show S ≤ 188 by linarith) (by
        exact Multiset.sum_nonneg (fun j hj => by
          obtain ⟨ξ,_,rfl⟩ := Multiset.mem_map.mp hj; exact sq_nonneg _)) (by norm_num)
    have hdiff : Real.log ‖D.eval (a:ℂ)‖-Real.log ‖D.eval 0‖ ≤ 2 := by
      nlinarith only [hlog,mul_le_mul_of_nonneg_left hregion ha,hc,h₂]
    have hgauss := normalized_gaussian_derivative z hsum hm 0 0 1
      (by norm_num : (0:ℝ)<1/14) (by norm_num)
    norm_num [probePick] at hgauss
    rw [show (n:ℝ)*(1/196)/2=(n:ℝ)/392 by ring] at hgauss
    have hz : ‖D.eval 0‖ ≤ 24 := by
      have hhalf : (Real.exp ((n:ℝ)/392))^2 ≤ Real.exp 1 := by
        rw [← Real.exp_nat_mul,Real.exp_le_exp]; norm_num; linarith
      have hE : Real.exp ((n:ℝ)/392) ≤ 12/7 := by nlinarith only [hhalf,Real.exp_one_lt_d9]
      change ‖D.eval 0‖ ≤ _
      convert (hgauss.trans (mul_le_mul_of_nonneg_right hE (by norm_num : (0:ℝ)≤14))).trans_eq
        (by norm_num : (12/7:ℝ)*14=24) using 1 <;> ring
    have hratio := Real.exp_le_exp.mpr hdiff
    rw [Real.exp_sub,Real.exp_log (norm_pos_iff.mpr hDa),Real.exp_log (norm_pos_iff.mpr hDz),
      div_le_iff₀ (norm_pos_iff.mpr hDz)] at hratio
    have htwo : Real.exp 2 ≤ 15/2 := by
      rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
      nlinarith only [pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 2]
    have hd : ‖D.eval (a:ℂ)‖ ≤ n := hratio.trans ((mul_le_mul htwo hz (norm_nonneg _) (by norm_num)).trans (by linarith))
    obtain ⟨ξ,hξ,hc'⟩ := critical_in_disk_of_derivative_bound (by omega : 2 ≤ n) z (a:ℂ)
      (by norm_num : (0:ℝ)≤1) (by simpa using hd)
    exact (hfail ξ hξ).not_ge hc'
  obtain ⟨ξ,hξ,hclose⟩ := hex
  apply MarkedBound.mono (p:=1) _ (by norm_num) hp
  intro c
  refine ⟨ξ,hξ,?_⟩; simp only [Real.rpow_one,hmark]
  apply hclose.trans
  rw [le_div_iff₀ (by linarith),one_mul,← hsum]; exact hm c

end Borcea
