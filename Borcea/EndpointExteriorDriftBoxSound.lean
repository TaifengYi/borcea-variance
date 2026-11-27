import Borcea.EndpointExteriorDriftBoxes
import Borcea.EndpointExteriorSignedDrift300
import Borcea.EndpointExteriorDriftMoments

namespace Borcea
open ExteriorDriftBoxes

/-- The physical sign test for an arbitrary certified rectangle tree. -/
theorem EndpointViolation.exterior_signed_drift_box {n : ℕ} (hN : 300≤n) {z : Fin n → ℂ}
    {i : Fin n} {a : ℝ} (V : EndpointViolation z i a) (ha : 6≤a)
    (root : Box) (tree : Split) (hpass : passes root tree=true) (hcap : 2≤root.cap)
    (hKmin : 21≤((n:ℝ)-1)/a ∨ 13≤a ∧ 47/4≤((n:ℝ)-1)/a) (hklo : root.kl≤((n:ℝ)-1)/a)
    (hkup : ((n:ℝ)-1)/a≤root.ku) (hwlo : root.wl=0) (hwup : (4/3:ℝ)*root.ku≤root.wu) :
    ((rootPoly z).derivative.roots.map (fun v => (((a:ℂ)-v)⁻¹).re)).sum < root.cap := by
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
  change 21≤K ∨ 13≤a ∧ 47/4≤K at hKmin
  have hKlo : 47/4≤K := hKmin.elim (fun h => by linarith only [h]) And.right
  change (root.kl:ℝ)≤K at hklo
  change K≤root.ku at hkup
  have hW0 : 0≤W := Multiset.sum_nonneg (by intro x hx; obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp hx; positivity)
  have hWub : W ≤ (4/3)*K := exterior_reciprocal_mass hn z ha6 V.total hsep
  have hM0 : 0≤M := by
    change (root.cap:ℝ)≤M at hM
    exact (Nat.cast_nonneg _).trans hM
  have hKp : 0<K := by linarith only [hKlo]
  have hmoment := (exterior_signed_moment_bounds hn z ha V.total hsep).2.2.1
  change W/K≤1+(M/K)/a at hmoment
  have hh := (div_le_iff₀ hKp).mp hmoment
  have hc' : (1+M/K/a)*K=K+M/a := by field_simp
  rw [hc'] at hh
  have hM6 : 6*(W-K) ≤ M := by
    have c := div_le_div_of_nonneg_left hM0 (by norm_num : (0:ℝ)<6) ha
    linarith only [hh,c]
  obtain ⟨c,hgood,hcap',hkl,hku,hwl,hwu⟩ := passes_leaf root tree hpass K W hklo hkup
    (by simpa [hwlo] using hW0) (hWub.trans ((mul_le_mul_of_nonneg_left hkup (by norm_num)).trans hwup))
  have hk : (kLo c:ℝ) ≤ K-1 := by
    by_cases hp : 1≤c.kl
    · dsimp [kLo]; push_cast [Nat.cast_sub hp]; linarith only [hkl]
    · have hz : c.kl=0 := by omega
      norm_num [kLo,hz]; linarith only [hKlo]
  have hwlo' : (wLo c:ℝ)≤W := by simpa [wLo] using hwl
  have hwu' : W≤(wHi c:ℝ) := by
    dsimp [wHi]; push_cast
    exact le_min hwu (hWub.trans (mul_le_mul_of_nonneg_left hku (by norm_num)))
  have hM' : (level c:ℝ)≤M := by
    dsimp [level]; push_cast
    apply max_le (by exact_mod_cast (show (2:ℝ)≤M by
      linarith only [hM,show (2:ℝ)≤root.cap by exact_mod_cast hcap])) (max_le (by simpa only [hcap'] using hM) ?_)
    by_cases h : c.ku≤c.wl
    · rw [Nat.cast_sub h]; linarith only [hwl,hku,hM6]
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h)]; simpa using hM0
  have hpcont (m : Multiset ℂ) : Continuous (fun t : ℝ => (m.map (fun v => 1-(t:ℂ)/((a:ℂ)-v))).prod) := by
    induction m using Multiset.induction_on with
    | empty => simp [continuous_const]
    | cons v t ih => simp only [Multiset.map_cons,Multiset.prod_cons]; exact Continuous.mul (by fun_prop) ih
  have hf : Continuous f := hpcont _
  have hc : Continuous P := Complex.continuous_ofReal.mul hf
  have hloc : W*‖∫ t : ℝ in 0..(3/2),P t‖ ≤ 189/200 := by
    apply ExteriorDriftBoxes.drift_grid_sound_bounded c hgood hk hwlo' hwu' f hf
    · intro t ht
      have he := (exterior_local_radial hn z ha ht.1 ht.2 V.total hsep).2 w hw
      have hshift := exterior_drift_local_shift ha ht.1 ht.2
      rw [div_eq_mul_inv] at he
      apply he.trans ((mul_le_mul_of_nonneg_left hshift (Real.exp_pos _).le).trans_eq ?_)
      change Real.exp (-K*(6/7)*(t-Real.log (1+t)))*((21/20)*Real.exp ((6/7)*(t-Real.log (1+t)))) = _
      rw [mul_left_comm,←Real.exp_add]
      congr 2; ring
    · intro t h ht hth hh
      have hphase := exterior_phase_bound hn z ha6 ht hth (by linarith) V.total hsep (show 0≤M by linarith) w hw
      apply hphase.trans
      apply Real.exp_le_exp.mpr
      change -(1-7/3*h)*t*M-(1/2-h/(3*(1-h)))*t^2*W+t/(1-h) ≤ _
      have hcoeff : 0≤(1-7/3*h)*t := mul_nonneg (by linarith) ht
      have hdiv := div_le_div_of_nonneg_right hth (show 0≤1-h by linarith)
      nlinarith only [mul_le_mul_of_nonneg_left hM' hcoeff,hdiv]
    · intro t ht htu
      apply (exterior_linear_omitted z ht hsep w hw).trans
      apply Real.exp_le_exp.mpr
      change -t*(M-1)+t^2/2*W ≤ _
      nlinarith only [mul_le_mul_of_nonneg_left hM' ht]
  have hbulk : W*‖∫ t : ℝ in (3/2)..a,P t‖ ≤ 1/32 := by
    apply (mul_le_mul_of_nonneg_right (by simpa only [mul_comm] using hWub) (norm_nonneg _)).trans
    rcases hKmin with h|⟨ha13,h⟩
    · exact exterior_signed_drift_tail hn z ha h V.total hsep w hw
    · exact exterior_signed_drift_tail_twelve hn z ha13 h V.total hsep w hw
  change W*‖∫ t : ℝ in 0..a, P t‖ ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (b:=3/2) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have ht := mul_le_mul_of_nonneg_left (norm_add_le (∫ t : ℝ in 0..(3/2),P t) (∫ t : ℝ in (3/2)..a,P t)) hW0
  linarith only [ht,hloc,hbulk]

end Borcea
