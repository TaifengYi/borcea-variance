import Borcea.EndpointExteriorFineSound
import Borcea.EndpointExteriorDriftBulk300
import Borcea.ExteriorPositive
import Borcea.ExteriorPhase
import Borcea.EndpointExteriorBeta

namespace Borcea
open ExteriorFineGrid

theorem exterior_drift_local_shift {a t : ℝ} (ha : 6≤a) (ht : 0≤t) (ht' : t≤3/2) :
    (1-t/a)⁻¹ ≤ (21/20)*Real.exp ((6/7)*(t-Real.log (1+t))) := by
  have hap : 0<a := by linarith
  have hd : 0<1-t/a := sub_pos.mpr ((div_lt_one hap).mpr (by linarith))
  have hd1 : t/a≤t/6 := div_le_div_of_nonneg_left ht (by norm_num) ha
  have hx : 3/14*t^2 ≤ (6/7)*(t-Real.log (1+t)) := by
    have h : t^2/4 ≤ t^2/(2+4/3*t) := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    linarith only [h.trans (exterior_log_pade ht)]
  have he := Real.add_one_le_exp ((6/7)*(t-Real.log (1+t)))
  rw [inv_eq_one_div,div_le_iff₀ hd]
  nlinarith only [mul_le_mul_of_nonneg_right (show 1+3/14*t^2 ≤ Real.exp ((6/7)*(t-Real.log (1+t))) by linarith only [hx,he]) hd.le,
    mul_nonneg (show 0≤1-t/a-3/4 by linarith only [hd1,ht']) (sq_nonneg t),
    sq_nonneg (t-14/27),hd1]

/-- Every exterior mark from degree 300 has bounded signed drift on the
intermediate ratio interval starting at 21. -/
theorem EndpointViolation.exterior_drift_lt_shifted_level_of_grid
    (grid : ∀ i b : ℕ, i<33 → b<24 → good i b = true)
    {n : ℕ} (hN : 300≤n) {z : Fin n → ℂ} {i : Fin n} {a : ℝ}
    (V : EndpointViolation z i a) (ha : 6≤a)
    (hKmin : 21 ≤ ((n:ℝ)-1)/a) (hKmax : ((n:ℝ)-1)/a < 350) :
    ((rootPoly z).derivative.roots.map (fun v => (((a:ℂ)-v)⁻¹).re)).sum < (level ⌊((((n:ℝ)-1)/a)-21)/10⌋₊:ℝ)+1 := by
  by_contra! hM
  have hn : 2≤n := by omega
  have ha6 : 6≤a := by linarith
  have hap : 0<a := by linarith
  apply (show ¬∃ w : ℂ, (rootPoly z).derivative.eval w = 0 ∧ dist (z i) w ≤ 1 by
    rintro ⟨w,hw,hd⟩; exact (V.outside w hw).not_ge hd)
  apply exterior_positive_of_omitted_bound_300 hN z i ha6 V.mark_eq V.total
  intro hsep w hw
  let s := (rootPoly z).derivative.roots
  let K := ((n:ℝ)-1)/a
  let W := (s.map (fun v => ‖((a:ℂ)-v)⁻¹‖^2)).sum
  let M := (s.map (fun v => (((a:ℂ)-v)⁻¹).re)).sum
  let f (t : ℝ) := ((s.erase w).map (fun v => 1-(t:ℂ)/((a:ℂ)-v))).prod
  let P (t : ℝ) := (t:ℂ)*f t
  change 21≤K at hKmin
  change K<350 at hKmax
  have hW0 : 0≤W := Multiset.sum_nonneg (by intro x hx; obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp hx; positivity)
  have hWub : W ≤ (4/3)*K := exterior_reciprocal_mass hn z ha6 V.total hsep
  let K' := K-1
  let W' := min W ((4/3)*K')
  have hK' : 20≤K' := by dsimp [K']; linarith only [hKmin]
  have hW' : 0≤W' := le_min hW0 (by dsimp [K']; linarith only [hKmin])
  have hWle : W'≤W := min_le_left _ _
  have hWdiff : W≤W'+4/3 := by
    dsimp only [W',K']; rcases le_total W ((4/3)*(K-1)) with h|h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith only [hWub]
  have hWrel : W≤(21/20)*W' := by
    dsimp only [W',K']; rcases le_total W ((4/3)*(K-1)) with h|h
    · rw [min_eq_left h]; linarith only [hW0]
    · rw [min_eq_right h]; linarith only [hWub,hKmin]
  let r := ⌊(K'-20)/10⌋₊
  let b := ⌊W'/20⌋₊
  have her : K-21=K'-20 := by dsimp only [K']; ring
  change (level ⌊(K-21)/10⌋₊:ℝ)+1≤M at hM
  rw [her] at hM
  change (level r:ℝ)+1≤M at hM
  have hlevel : 0≤(level r:ℝ) := Nat.cast_nonneg _
  have hr0 : (r:ℝ)≤(K'-20)/10 := Nat.floor_le (by linarith)
  have hr1 : (K'-20)/10 < (r:ℝ)+1 := Nat.lt_floor_add_one _
  have hb0 : (b:ℝ)≤W'/20 := Nat.floor_le (by positivity)
  have hb1 : W'/20 < (b:ℝ)+1 := Nat.lt_floor_add_one _
  have hWhi : W'≤(4/3)*K' := min_le_right _ _
  have hkmax' : K'<350 := by dsimp [K']; linarith only [hKmax]
  have hir : r<33 := by exact_mod_cast (show (r:ℝ)<33 by linarith only [hr0,hkmax'])
  have hib : b<24 := by exact_mod_cast (show (b:ℝ)<24 by linarith only [hWhi,hb0,hkmax'])
  have hk : (kLo r:ℝ) ≤ K' := by dsimp [kLo]; push_cast; linarith only [hr0]
  have hw0 : (wLo b:ℝ) ≤ W' := by dsimp [wLo]; push_cast; linarith only [hb0]
  have hwu : W' ≤ (wHi r b:ℝ) := by
    dsimp only [wHi,wLo,kLo]; push_cast
    apply le_min <;> linarith only [hr1,hb1,hWhi]
  have hpcont (m : Multiset ℂ) : Continuous (fun t : ℝ => (m.map (fun v => 1-(t:ℂ)/((a:ℂ)-v))).prod) := by
    induction m using Multiset.induction_on with
    | empty => simp [continuous_const]
    | cons v t ih => simp only [Multiset.map_cons,Multiset.prod_cons]; exact Continuous.mul (by fun_prop) ih
  have hf : Continuous f := hpcont _
  have hc : Continuous P := Complex.continuous_ofReal.mul hf
  have hlocScaled : W'*‖∫ t : ℝ in 0..(3/2),P t‖ ≤ 9/10 := by
    apply drift_grid_sound_bounded r b (grid r b hir hib) hk hw0 hwu f hf
    · intro t ht
      have he := (exterior_local_radial hn z ha ht.1 ht.2 V.total hsep).2 w hw
      have hshift := exterior_drift_local_shift ha ht.1 ht.2
      rw [div_eq_mul_inv] at he
      apply he.trans ((mul_le_mul_of_nonneg_left hshift (Real.exp_pos _).le).trans_eq ?_)
      change Real.exp (-K*(6/7)*(t-Real.log (1+t)))*((21/20)*Real.exp ((6/7)*(t-Real.log (1+t)))) = _
      rw [mul_left_comm,←Real.exp_add]
      congr 2; dsimp only [K']; ring
    · intro t h ht hth hh
      have hphase := exterior_phase_bound hn z ha6 ht hth (by linarith) V.total hsep (show 0≤M by linarith) w hw
      apply hphase.trans
      apply Real.exp_le_exp.mpr
      change -(1-7/3*h)*t*M-(1/2-h/(3*(1-h)))*t^2*W+t/(1-h) ≤ _
      have hcoeff : 0≤(1-7/3*h)*t := mul_nonneg (by linarith) ht
      have hdiv := div_le_div_of_nonneg_right hth (show 0≤1-h by linarith)
      have hquad : 0≤1/2-h/(3*(1-h)) := by
        apply sub_nonneg.mpr ((div_le_iff₀ (by positivity [show 0<1-h by linarith])).mpr (by linarith))
      nlinarith only [mul_le_mul_of_nonneg_left (show (level r:ℝ)≤M by linarith only [hM]) hcoeff,hdiv,
        mul_le_mul_of_nonneg_left hWle (mul_nonneg hquad (sq_nonneg t))]
    · intro t ht htu
      apply (exterior_linear_omitted z ht hsep w hw).trans
      apply Real.exp_le_exp.mpr
      change -t*(M-1)+t^2/2*W ≤ _
      have htu' := mul_le_mul_of_nonneg_left htu ht
      nlinarith only [mul_le_mul_of_nonneg_left hM ht,mul_le_mul_of_nonneg_left hWdiff (sq_nonneg t),htu']
  have hloc : W*‖∫ t : ℝ in 0..(3/2),P t‖ ≤ 189/200 := by
    nlinarith only [mul_le_mul_of_nonneg_right hWrel (norm_nonneg (∫ t : ℝ in 0..(3/2),P t)),hlocScaled]
  have hbulk : W*‖∫ t : ℝ in (3/2)..a,P t‖ ≤ 1/32 := by
    have H := exterior_signed_drift_tail hn z ha hKmin V.total hsep w hw
    exact (mul_le_mul_of_nonneg_right (by simpa only [mul_comm] using hWub) (norm_nonneg _)).trans H
  change W*‖∫ t : ℝ in 0..a, P t‖ ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (b:=3/2) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have ht := mul_le_mul_of_nonneg_left (norm_add_le (∫ t : ℝ in 0..(3/2),P t) (∫ t : ℝ in (3/2)..a,P t)) hW0
  linarith only [ht,hloc,hbulk]

end Borcea
