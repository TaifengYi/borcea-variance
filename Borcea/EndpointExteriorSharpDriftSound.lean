import Borcea.EndpointExteriorSharpDrift
import Borcea.EndpointExteriorSignedDrift300
import Borcea.EndpointExteriorDriftMoments

namespace Borcea
open ExteriorSharpDrift

/-- The physical sign test for an arbitrary certified rectangle tree. -/
theorem EndpointViolation.exterior_sharp_drift_box {n : ℕ} (hN : 300≤n) {z : Fin n → ℂ}
    {i : Fin n} {a : ℝ} (V : EndpointViolation z i a) (ha : 6≤a)
    (root : Box) (tree : Split) (hpass : passes root tree=true) (hcap : 2≤root.cap)
    (hKmin : 21≤((n:ℝ)-1)/a ∨ 13≤a ∧ 47/4≤((n:ℝ)-1)/a) (hklo : (root.kl:ℝ)/8≤((n:ℝ)-1)/a)
    (hkup : ((n:ℝ)-1)/a≤(root.ku:ℝ)/8) (hwlo : root.wl=0) (hwup : (4/3:ℝ)*root.ku≤root.wu) :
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
  change (root.kl:ℝ)/8≤K at hklo
  change K≤(root.ku:ℝ)/8 at hkup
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
    (by simpa [hwlo] using hW0) (hWub.trans (by linarith only [hkup,hwup]))
  have hk : (kLo c:ℝ)≤K := by simpa [kLo] using hkl
  have hwlo' : (wLo c:ℝ)≤W := by simpa [wLo] using hwl
  have hwu' : W≤(wHi c:ℝ) := by
    dsimp [wHi]; push_cast
    exact le_min hwu (hWub.trans (mul_le_mul_of_nonneg_left hku (by norm_num)))
  have hM' : (level c:ℝ)≤M := by
    dsimp [level]; push_cast
    have htwo : (2:ℝ)≤root.cap := by exact_mod_cast hcap
    exact max_le (by linarith only [hM,htwo]) (max_le (by simpa only [hcap'] using hM)
      (by linarith only [hwl,hku,hM6]))
  have hpcont (m : Multiset ℂ) : Continuous (fun t : ℝ => (m.map (fun v => 1-(t:ℂ)/((a:ℂ)-v))).prod) := by
    induction m using Multiset.induction_on with
    | empty => simp [continuous_const]
    | cons v t ih => simp only [Multiset.map_cons,Multiset.prod_cons]; exact Continuous.mul (by fun_prop) ih
  have hf : Continuous f := hpcont _
  have hc : Continuous P := Complex.continuous_ofReal.mul hf
  have hloc : W*‖∫ t : ℝ in 0..(3/2),P t‖ ≤ 19/20 := by
    apply ExteriorSharpDrift.drift_grid_sound_bounded c hgood hk hwlo' hwu' f hf
    · intro t ht
      have he := (exterior_local_radial_unit hn z ha ht.1 (show t≤23/10 by linarith only [ht.2]) V.total hsep).2 w hw
      have hd : 0<1-t/a := sub_pos.mpr ((div_lt_one hap).mpr (by linarith only [ht.2,ha]))
      have hi : (1-t/a)⁻¹ ≤ Real.exp (t/(6-t)) := by
        have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hd)
        rw [show (1-t/a)⁻¹-1=t/(a-t) by field_simp [show a-t≠0 by linarith only [ha,ht.2]]; ring] at h
        exact (Real.log_le_iff_le_exp (inv_pos.mpr hd)).mp (h.trans
          (div_le_div_of_nonneg_left ht.1 (by linarith only [ht.2]) (by linarith only [ha])))
      rw [div_eq_mul_inv] at he
      apply he.trans ((mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le).trans_eq ?_)
      rw [←Real.exp_add]; congr 1; dsimp only [K]; ring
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
