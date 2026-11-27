import Borcea.EndpointExteriorFineSound
import Borcea.EndpointExteriorDriftTails
import Borcea.ExteriorPositive
import Borcea.ExteriorPhase
import Borcea.EndpointExteriorBeta

namespace Borcea
open ExteriorFineGrid

/-- At a large marked radius the small-interval envelopes force drift below 25
throughout the intermediate range of collision ratios. -/
theorem EndpointViolation.exterior_drift_lt_fine_level_low_radius_of_grid
    (grid : ∀ i b : ℕ, i<33 → b<24 → good i b = true)
    {n : ℕ} (hN : 2101≤n) {z : Fin n → ℂ} {i : Fin n} {a : ℝ}
    (V : EndpointViolation z i a) (ha : 27≤a)
    (hKmin : 20 ≤ ((n:ℝ)-1)/a) (hKmax : ((n:ℝ)-1)/a < 350) :
    ((rootPoly z).derivative.roots.map (fun v => (((a:ℂ)-v)⁻¹).re)).sum < (level ⌊((((n:ℝ)-1)/a)-20)/10⌋₊:ℝ) := by
  by_contra! hM
  have hn : 2≤n := by omega
  have ha6 : 6≤a := by linarith
  have hap : 0<a := by linarith
  apply (show ¬∃ w : ℂ, (rootPoly z).derivative.eval w = 0 ∧ dist (z i) w ≤ 1 by
    rintro ⟨w,hw,hd⟩; exact (V.outside w hw).not_ge hd)
  apply exterior_positive_of_omitted_bound hN z i ha6 V.mark_eq V.total
  intro hsep w hw
  let s := (rootPoly z).derivative.roots
  let K := ((n:ℝ)-1)/a
  let W := (s.map (fun v => ‖((a:ℂ)-v)⁻¹‖^2)).sum
  let M := (s.map (fun v => (((a:ℂ)-v)⁻¹).re)).sum
  let f (t : ℝ) := ((s.erase w).map (fun v => 1-(t:ℂ)/((a:ℂ)-v))).prod
  let P (t : ℝ) := (t:ℂ)*f t
  change 20≤K at hKmin
  change K<350 at hKmax
  have hW0 : 0≤W := Multiset.sum_nonneg (by intro x hx; obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp hx; positivity)
  have hWub : W ≤ (4/3)*K := exterior_reciprocal_mass hn z ha6 V.total hsep
  let r := ⌊(K-20)/10⌋₊
  let b := ⌊W/20⌋₊
  change (level r:ℝ) ≤ M at hM
  have hlevel : 0≤(level r:ℝ) := Nat.cast_nonneg _
  have hr0 : (r:ℝ)≤(K-20)/10 := Nat.floor_le (by linarith)
  have hr1 : (K-20)/10 < (r:ℝ)+1 := Nat.lt_floor_add_one _
  have hb0 : (b:ℝ)≤W/20 := Nat.floor_le (by positivity)
  have hb1 : W/20 < (b:ℝ)+1 := Nat.lt_floor_add_one _
  have hir : r<33 := by exact_mod_cast (show (r:ℝ)<33 by linarith only [hr0,hKmax])
  have hib : b<24 := by exact_mod_cast (show (b:ℝ)<24 by linarith only [hWub,hb0,hKmax])
  have hk : (kLo r:ℝ) ≤ K := by dsimp [kLo]; push_cast; linarith only [hr0]
  have hw0 : (wLo b:ℝ) ≤ W := by dsimp [wLo]; push_cast; linarith only [hb0]
  have hwu : W ≤ (wHi r b:ℝ) := by
    dsimp only [wHi,wLo,kLo]; push_cast
    apply le_min <;> linarith only [hr1,hb1,hWub]
  have hpcont (m : Multiset ℂ) : Continuous (fun t : ℝ => (m.map (fun v => 1-(t:ℂ)/((a:ℂ)-v))).prod) := by
    induction m using Multiset.induction_on with
    | empty => simp [continuous_const]
    | cons v t ih => simp only [Multiset.map_cons,Multiset.prod_cons]; exact Continuous.mul (by fun_prop) ih
  have hf : Continuous f := hpcont _
  have hc : Continuous P := Complex.continuous_ofReal.mul hf
  let g (t : ℝ) := (100/101:ℂ)*f t
  have hg : Continuous g := continuous_const.mul hf
  have hgN (t : ℝ) : ‖g t‖ = (100/101)*‖f t‖ := by
    dsimp only [g]; rw [norm_mul]; norm_num
  have hgsmall (t : ℝ) : ‖g t‖ ≤ ‖f t‖ := by rw [hgN]; linarith [norm_nonneg (f t)]
  have hlocScaled : W*‖∫ t : ℝ in 0..(3/2), (t:ℂ)*g t‖ ≤ 9/10 := by
    apply drift_grid_sound r b (grid r b hir hib) hk hw0 hwu g hg
    · intro t ht
      have he := (exterior_local_radial hn z (by linarith) ht.1 ht.2 V.total hsep).2 w hw
      have hden : 0<1-t/a := sub_pos.mpr ((div_lt_one hap).mpr (by linarith [ht.2]))
      have hq : (1-t/a)⁻¹ ≤ 2121/2000 := by
        rw [inv_eq_one_div,div_le_iff₀ hden]
        linarith [(div_le_iff₀ hap).mpr (by linarith [ht.2] : t≤(121/2121)*a)]
      rw [div_eq_mul_inv] at he
      rw [hgN]
      apply (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le)) (by norm_num : (0:ℝ)≤100/101)).trans
      change (100/101)*(Real.exp (-K*(6/7)*(t-Real.log (1+t)))*(2121/2000)) ≤ _
      rw [show -K*(6/7)*(t-Real.log (1+t))= -(K*(6/7)*(t-Real.log (1+t))) by ring]
      exact le_of_eq (by ring)
    · intro t h ht hth hh
      have hphase := exterior_phase_bound hn z ha6 ht hth (by linarith) V.total hsep (show 0≤M by linarith) w hw
      apply (hgsmall t).trans (hphase.trans ?_)
      apply Real.exp_le_exp.mpr
      change -(1-7/3*h)*t*M-(1/2-h/(3*(1-h)))*t^2*W+t/(1-h) ≤ _
      have hcoeff : 0≤(1-7/3*h)*t := mul_nonneg (by linarith) ht
      have hdiv := div_le_div_of_nonneg_right hth (show 0≤1-h by linarith)
      nlinarith only [mul_le_mul_of_nonneg_left hM hcoeff,hdiv]
    · intro t ht
      apply (hgsmall t).trans ((exterior_linear_omitted z ht hsep w hw).trans ?_)
      apply Real.exp_le_exp.mpr
      change -t*(M-1)+t^2/2*W ≤ _
      nlinarith only [mul_le_mul_of_nonneg_left hM ht]
  have hloc : W*‖∫ t : ℝ in 0..(3/2), P t‖ ≤ 909/1000 := by
    have he (t : ℝ) : (t:ℂ)*g t = (100/101:ℂ)*P t := by dsimp [g,P]; ring
    simp only [he,intervalIntegral.integral_const_mul,norm_mul] at hlocScaled
    norm_num at hlocScaled
    linarith only [hlocScaled]
  have hbulk : W*‖∫ t : ℝ in (3/2)..a, P t‖ ≤ 1/15 := by
    have H := absolute_bulk_integral20_low hn z ha hKmin V.total hsep w hw
    exact (mul_le_mul_of_nonneg_right (by simpa only [mul_comm] using hWub) (norm_nonneg _)).trans H
  change W*‖∫ t : ℝ in 0..a, P t‖ ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (b:=3/2) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have ht := mul_le_mul_of_nonneg_left (norm_add_le (∫ t : ℝ in 0..(3/2),P t) (∫ t : ℝ in (3/2)..a,P t)) hW0
  linarith only [ht,hloc,hbulk]

end Borcea