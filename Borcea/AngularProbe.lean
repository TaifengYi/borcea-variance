import Borcea.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The signed logarithmic probe in the degree-149 high-angular verifier.
The Taylor estimate comes from mathlib's complex logarithm remainder.
All orders through four retain their real signs. -/

namespace Borcea

private noncomputable def probeTaylor (u : ℂ) := u + u^2/2 + u^3/3 + u^4/4

private lemma log_probe_atom {u : ℂ} {R : ℝ} (h : ‖u‖ ≤ R) (hr : R < 1) :
    -Real.log ‖1-u‖ ≤ (probeTaylor u).re + R^5/(5*(1-R)) := by
  have e := Complex.norm_log_one_sub_inv_add_logTaylor_neg_le 4 (h.trans_lt hr)
  have he := (Complex.re_le_norm _).trans e
  have ht : Complex.logTaylor (4+1) (-u) = -probeTaylor u := by
    norm_num [Complex.logTaylor, Finset.sum_range_succ, probeTaylor]; ring
  rw [ht, Complex.add_re, Complex.log_re, norm_inv, Real.log_inv, Complex.neg_re] at he
  norm_num at he
  have hp := pow_le_pow_left₀ (norm_nonneg u) h 5
  have hrp : 0 < 1-R := by linarith
  have hi : (1-‖u‖)⁻¹ ≤ (1-R)⁻¹ := inv_anti₀ hrp (by linarith)
  have hh := mul_le_mul hp hi (inv_nonneg.mpr (by linarith)) (pow_nonneg ((norm_nonneg _).trans h) _)
  rw [div_mul_eq_div_div, div_eq_mul_inv (R^5 / 5)]
  linarith

private lemma probe_atom_norm {v a w : ℂ} (hw : 1 ≤ dist a w) : ‖v/(a-w)‖ ≤ ‖v‖ := by
  rw [show ‖v/(a-w)‖ = ‖v‖ / dist a w by simp [dist_eq_norm]]
  exact div_le_self (norm_nonneg _) hw

/-- Exact factorization of the off-center logarithmic modulus drop over
the reciprocal roots, counted with multiplicity. -/
theorem log_probe_identity (P : Polynomial ℂ) (a v : ℂ) (ha : P.eval a ≠ 0)
    (hsep : ∀ w ∈ P.roots, 1 ≤ dist a w) (hv : ‖v‖ < 1) :
    Real.log ‖P.eval a‖ - Real.log ‖P.eval (a-v)‖ =
      -(P.roots.map (fun w => Real.log ‖1-v/(a-w)‖)).sum := by
  classical
  let s := P.roots
  let u := fun w => v/(a-w)
  have ne (w : ℂ) (hw : w ∈ s) : 1-u w ≠ 0 := by
    intro hzero
    have hun : u w=1 := (sub_eq_zero.mp hzero).symm
    have hh : ‖u w‖ < 1 := (probe_atom_norm (hsep w hw)).trans_lt hv
    simp [hun] at hh
  have hfac : P.eval (a-v) = P.eval a * (s.map (fun w => 1-u w)).prod := by
    have hpol := congrArg (Polynomial.eval (-v)) (shifted_poly_eq_reciprocal_product P a ha)
    simp only [Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,
      Polynomial.eval_mul,Polynomial.eval_multiset_prod,Multiset.map_map,Function.comp_def,
      Polynomial.eval_one] at hpol
    rw [show -v+a=a-v by ring] at hpol
    rw [hpol]
    congr 2
    apply Multiset.map_congr rfl
    intro w _
    dsimp [u]; ring
  have hnorm : ‖(s.map (fun w => 1-u w)).prod‖ =
      (s.map (fun w => ‖1-u w‖)).prod := by
    simpa [Function.comp_def] using
      map_multiset_prod (normHom (α:=ℂ)) (s.map (fun w => 1-u w))
  have hNZ (r : ℝ) (hr : r ∈ s.map (fun w => ‖1-u w‖)) : r ≠ 0 := by
    obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hr
    exact (norm_pos_iff.mpr (ne w hw)).ne'
  rw [hfac,norm_mul,hnorm,Real.log_mul (norm_ne_zero_iff.mpr ha)
    (Multiset.prod_ne_zero (fun h => hNZ 0 h rfl)), Real.log_multiset_prod hNZ]
  simp only [s, u, Multiset.map_map, Function.comp_def, sub_add_eq_sub_sub,sub_self,zero_sub]

/-- Product form of the off-real derivative probe. Taking `P` to be the
actual derivative bounds its drop in log modulus using the signed first
four empirical moments of its reciprocal roots and a geometric tail. -/
theorem log_probe_polynomial (P : Polynomial ℂ) (a v : ℂ) (ha : P.eval a ≠ 0)
    (hsep : ∀ w ∈ P.roots, 1 ≤ dist a w) (hv : ‖v‖ < 1) :
    Real.log ‖P.eval a‖ - Real.log ‖P.eval (a-v)‖ ≤
      (P.roots.map (fun w => let u := v/(a-w)
                           (u + u^2/2 + u^3/3 + u^4/4).re)).sum +
        (P.roots.card:ℝ) * (‖v‖^5/(5*(1-‖v‖))) := by
  classical
  rw [log_probe_identity P a v ha hsep hv]
  let s := P.roots
  let u := fun w => v/(a-w)
  have sum_est (t : Multiset ℂ) (ht : ∀ w ∈ t, w ∈ s) :
      -(t.map (fun w => Real.log ‖1-u w‖)).sum ≤
        (t.map (fun w => (probeTaylor (u w)).re)).sum + (t.card:ℝ)*(‖v‖^5/(5*(1-‖v‖))) := by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons w t ih =>
      have hw : -Real.log ‖1-u w‖ ≤ (probeTaylor (u w)).re + ‖v‖^5/(5*(1-‖v‖)) :=
        log_probe_atom (probe_atom_norm (hsep w (ht _ (Multiset.mem_cons_self _ _)))) hv
      have hh := ih (fun x hx => ht x (Multiset.mem_cons_of_mem hx))
      simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
      linarith
  simpa only [s, u, probeTaylor] using (sum_est s (fun _ h => h))

open Metric Set Filter ComplexConjugate
open scoped Topology

private lemma automorphism_norm {b z : ℂ} (hb : ‖b‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - conj b * z ≠ 0 ∧ ‖(z-b)/(1-conj b*z)‖ ≤ 1 := by
  have hprod : ‖conj b*z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [mul_nonneg (norm_nonneg b) (sub_nonneg.mpr hz)]
  have hne : 1 - conj b*z ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h, norm_one] at hprod
    exact hprod.false
  refine ⟨hne, ?_⟩
  have hid : ‖1 - conj b*z‖^2 - ‖z-b‖^2 = (1-‖b‖^2)*(1-‖z‖^2) := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    ring
  rw [norm_div, div_le_one (norm_pos_iff.mpr hne)]
  nlinarith [mul_nonneg (show 0 ≤ 1-‖b‖^2 by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb.le) (by positivity : 0 ≤ 1+‖b‖)])
    (show 0 ≤ 1-‖z‖^2 by
      nlinarith [mul_nonneg (sub_nonneg.mpr hz) (by positivity : 0 ≤ 1+‖z‖)]),
    norm_nonneg (1-conj b*z), norm_nonneg (z-b)]

/-- The centered Schwarz–Pick estimate used on the exponentially tilted probe
polynomial after division by its disk majorant. -/
theorem unit_disk_probe_deriv (F : ℂ → ℂ) {r : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ F (ball 0 r)) (hbound : ∀ z ∈ ball 0 r, ‖F z‖ ≤ 1) :
    r * ‖deriv F 0‖ ≤ 1 - ‖F 0‖^2 := by
  let b := F 0
  have hball : (0:ℂ) ∈ ball 0 r := mem_ball_self hr
  have hb : ‖b‖ ≤ 1 := hbound 0 hball
  have hNH : ball (0:ℂ) r ∈ 𝓝 0 := ball_mem_nhds _ hr
  have hFA : ∀ᶠ z in 𝓝 (0:ℂ), DifferentiableAt ℂ F z := by
    filter_upwards [hNH] with z hz
    exact (hd z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  rcases hb.lt_or_eq with h | h
  · let g := fun z => (F z-b)/(1-conj b*F z)
    have hg0 : g 0=0 := by simp [g,b]
    have hden (z) (hz : z ∈ ball 0 r) := (automorphism_norm h (hbound z hz)).1
    have hgd : DifferentiableOn ℂ g (ball 0 r) :=
      (hd.sub_const _).div ((hd.const_mul _).const_sub _) hden
    have hm : MapsTo g (ball 0 r) (closedBall (g 0) 1) := by
      intro z hz
      simpa only [hg0,mem_closedBall,dist_zero_right] using (automorphism_norm h (hbound z hz)).2
    have he := Complex.norm_deriv_le_div_of_mapsTo_ball hgd hm hr
    have hD := ((hd 0 hball).differentiableAt (isOpen_ball.mem_nhds hball)).hasDerivAt
    have hgD := (hD.sub_const b).div ((hasDerivAt_const 0 (1:ℂ)).sub (hD.const_mul (conj b)))
      (hden 0 hball)
    have hderiv : deriv g 0 = deriv F 0 / (1-conj b*b) := by
      rw [show deriv g 0 = _ from hgD.deriv]
      change (_*(1-conj b*b) - (b-b)*_) / (1-conj b*b)^2 = _
      rw [sub_self,zero_mul,sub_zero]
      field_simp [hden 0 hball]
    have hreal : 1-conj b*b = ((1-‖b‖^2:ℝ):ℂ) := by
      rw [← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm]
      push_cast; rfl
    have hpos : 0 < 1-‖b‖^2 := by nlinarith [mul_pos (sub_pos.mpr h) (by positivity : 0 < 1+‖b‖)]
    rw [hderiv, norm_div, hreal, Complex.norm_real, Real.norm_of_nonneg hpos.le] at he
    simpa only [mul_comm ‖deriv F 0‖ r, one_mul] using ((div_le_div_iff₀ hpos hr).mp he)
  · have hl : IsLocalMax (norm ∘ F) 0 := by
      filter_upwards [hNH] with z hz
      exact (hbound z hz).trans_eq h.symm
    have hconst := Complex.eventually_eq_of_isLocalMax_norm hFA hl
    have hd0 : deriv F 0 = 0 := (Filter.EventuallyEq.deriv_eq hconst).trans (deriv_const ..)
    rw [hd0,norm_zero,mul_zero,show ‖F 0‖=1 from h]; norm_num

/-- Optimal scalar bound for the linear combination of a function value and
its derivative at the center of a disk. The parameters are the modulus of
the coefficient of the value and the modulus of the derivative coefficient
divided by the disk radius. -/
noncomputable def probePick (L W : ℝ) := if 2*W ≤ L then L else W+L^2/(4*W)

private lemma probePick_bound {L W h : ℝ} (hL : 0 ≤ L) (hW : 0 ≤ W)
    (h₁ : h ≤ 1) : L*h + W*(1-h^2) ≤ probePick L W := by
  unfold probePick
  split_ifs with hc
  · have hu : W*(1+h) ≤ L := by nlinarith [mul_nonneg hW (sub_nonneg.mpr h₁)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hu)]
  · have hWp : 0 < 4*W := by linarith
    rw [← sub_le_iff_le_add', le_div_iff₀ hWp]
    nlinarith [sq_nonneg (2*W*h-L)]

/-- Analytic `pick` inequality applied by the polynomial upper-bound probe. -/
theorem unit_disk_linear_probe (F : ℂ → ℂ) (A B : ℂ) {r : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ F (ball 0 r)) (hbound : ∀ z ∈ ball 0 r, ‖F z‖ ≤ 1) :
    ‖A*F 0+B*deriv F 0‖ ≤ probePick ‖A‖ (‖B‖/r) := by
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  apply le_trans _ (probePick_bound (norm_nonneg A) (div_nonneg (norm_nonneg B) hr.le)
    (hbound _ (mem_ball_self hr)))
  apply add_le_add_right
  calc
    ‖B‖*‖deriv F 0‖ = (‖B‖/r)*(r*‖deriv F 0‖) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (unit_disk_probe_deriv F hr hd hbound) (by positivity)

/-- The tilted polynomial probe. On a radius-`r` disk about `w` an upper
bound `E` for the tilted modulus supplies the value/derivative comparison
used by the angular verifier. -/
theorem tilted_polynomial_probe (P : Polynomial ℂ) (w α A B : ℂ) {E r : ℝ}
    (hE : 0 < E) (hr : 0 < r)
    (hbound : ∀ z ∈ ball (0:ℂ) r, ‖P.eval (w+z)*Complex.exp (-(α*z))‖ ≤ E) :
    ‖A*P.eval w+B*P.derivative.eval w‖ ≤ E * probePick ‖A+B*α‖ (‖B‖/r) := by
  let g := fun z : ℂ => (P.eval (w+z)*Complex.exp (-(α*z)))/(E:ℂ)
  have hg (z : ℂ) : HasDerivAt g
      ((P.derivative.eval (w+z)*Complex.exp (-(α*z)) +
        P.eval (w+z)*(Complex.exp (-(α*z))*(-α)))/(E:ℂ)) z := by
    have hp := (P.hasDerivAt (w+z)).comp z ((hasDerivAt_id z).const_add w)
    have hf := ((hasDerivAt_id z).const_mul α).neg.cexp
    simpa [g, Function.comp_def, mul_comm, mul_left_comm, mul_assoc, add_comm] using
      (hp.mul hf).div_const (E:ℂ)
  have hb (z : ℂ) (hz : z ∈ ball 0 r) : ‖g z‖ ≤ 1 := by
    rw [show ‖g z‖ = _ from norm_div _ _, Complex.norm_real,Real.norm_of_nonneg hE.le,
      div_le_one hE]
    exact hbound z hz
  have h := unit_disk_linear_probe g (A+B*α) B hr
    (fun z _ => (hg z).differentiableAt.differentiableWithinAt) hb
  rw [(hg 0).deriv] at h
  simp only [g,mul_zero,neg_zero,Complex.exp_zero,add_zero,mul_one,one_mul] at h
  rw [show (A+B*α)*(P.eval w/(E:ℂ))+B*((P.derivative.eval w+P.eval w*(-α))/(E:ℂ)) =
    (A*P.eval w+B*P.derivative.eval w)/(E:ℂ) by ring,norm_div,Complex.norm_real,
    Real.norm_of_nonneg hE.le, div_le_iff₀ hE] at h
  exact h.trans_eq (mul_comm _ _)

end Borcea
