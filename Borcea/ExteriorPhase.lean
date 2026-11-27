import Borcea.GaussianProduct
import Borcea.Angular149
import Borcea.ExteriorDrift

namespace Borcea

private lemma phase_real (s : Multiset ℂ) (u : ℝ) :
    (-(u:ℂ)*s.sum-(u:ℂ)^2/2*(s.map (fun q => q^2)).sum).re =
    -u*(s.map Complex.re).sum-u^2/2*(s.map (fun q => ‖q‖^2)).sum+
      u^2*(s.map (fun q => q.im^2)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons q s ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons]
    have h : (-(u:ℂ)*(q+s.sum)-(u:ℂ)^2/2*(q^2+(s.map (fun v => v^2)).sum)) =
        (-(u:ℂ)*q-(u:ℂ)^2/2*q^2)+(-(u:ℂ)*s.sum-(u:ℂ)^2/2*(s.map (fun v => v^2)).sum) := by ring
    rw [h,Complex.add_re,ih]
    have h1 : (-(u:ℂ)*q-(u:ℂ)^2/2*q^2).re = -u*q.re-u^2/2*‖q‖^2+u^2*q.im^2 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      simp [pow_two,Complex.mul_re,Complex.mul_im]; ring
    rw [h1]; ring

private lemma phase_omitted (s : Multiset ℂ) (w : ℂ) (hw : w ∈ s)
    {u H : ℝ} (hu : 0 ≤ u) (huH : u ≤ H) (hH : H < 1) (hs : ∀ q ∈ s, ‖q‖ ≤ 1)
    (hang : (s.map (fun q => q.im^2)).sum ≤ (7/3)*(s.map Complex.re).sum) :
    ‖((s.erase w).map (fun q => 1-(u:ℂ)*q)).prod‖ ≤
      Real.exp (-(1-(7/3)*H)*u*(s.map Complex.re).sum -
        (1/2-H/(3*(1-H)))*u^2*(s.map (fun q => ‖q‖^2)).sum + u/(1-H)) := by
  have hm : 0 ≤ (s.map Complex.re).sum := by
    have ht : 0 ≤ (s.map (fun q => q.im^2)).sum := Multiset.sum_nonneg (by
      intro x hx; obtain ⟨q,_,rfl⟩ := Multiset.mem_map.mp hx; positivity)
    linarith
  have hmass : 0 ≤ (s.map (fun q => ‖q‖^2)).sum := Multiset.sum_nonneg (by
    intro x hx; obtain ⟨q,_,rfl⟩ := Multiset.mem_map.mp hx; positivity)
  have hd : 0 < 1-H := by linarith
  have hu1 : 0 < 1-u := by linarith
  obtain ⟨e, he, hE⟩ := gaussian_product_exponent s hu huH hH hs
  have hcoef : u^3/(3*(1-H)) ≤ (H/(3*(1-H)))*u^2 := by
    rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right huH (sq_nonneg u)]
  have hfull : ‖(s.map (fun q => 1-(u:ℂ)*q)).prod‖ ≤
      Real.exp (-(1-(7/3)*H)*u*(s.map Complex.re).sum -
        (1/2-H/(3*(1-H)))*u^2*(s.map (fun q => ‖q‖^2)).sum) := by
    rw [he,Complex.norm_exp,Complex.add_re,phase_real]
    apply Real.exp_le_exp.mpr
    nlinarith only [Complex.re_le_norm e, hE, mul_le_mul_of_nonneg_left hang (sq_nonneg u),
      mul_nonneg (mul_nonneg hu hm) (sub_nonneg.mpr huH),
      mul_le_mul_of_nonneg_right hcoef hmass]
  have hnorm : 1-u ≤ ‖1-(u:ℂ)*w‖ := by
    have h := norm_sub_le_norm_sub_add_norm_sub (1:ℂ) ((u:ℂ)*w) (0:ℂ)
    simp only [sub_zero,norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu] at h
    linarith [mul_le_of_le_one_right hu (hs w hw)]
  have hx : (1-u)⁻¹ ≤ Real.exp (u/(1-H)) := by
    have hlo := Real.log_le_sub_one_of_pos (inv_pos.mpr hu1)
    have h1 : (1-u)⁻¹-1 = u/(1-u) := by field_simp; ring
    rw [h1] at hlo
    have h := div_le_div_of_nonneg_left hu hd (by linarith : 1-H≤1-u)
    exact (Real.log_le_iff_le_exp (inv_pos.mpr hu1)).mp (hlo.trans h)
  have eq := congrArg (fun l : Multiset ℂ => ‖(l.map (fun q => 1-(u:ℂ)*q)).prod‖) (Multiset.cons_erase hw)
  simp only [Multiset.map_cons,Multiset.prod_cons,norm_mul] at eq
  rw [Real.exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le)
  rw [← div_eq_mul_inv,le_div_iff₀ hu1]
  nlinarith only [eq, hfull, mul_le_mul_of_nonneg_right hnorm (norm_nonneg (((s.erase w).map
    (fun q => 1-(u:ℂ)*q)).prod))]

/-- The normalized initial Gaussian envelope in radial-six, with the
published constants 0.178 and 0.426 and the exact critical second moment. -/
theorem exterior_initial_gaussian {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) {a u : ℝ}
    (ha : 6 ≤ a) (hK : 350 ≤ ((n:ℝ)-1)/a) (hu : 0 ≤ u) (hu' : u ≤ 9/50)
    (hmean : ∑ i, ‖z i‖ = n)
    (hsep : ∀ w, (rootPoly z).derivative.eval w=0 → 1 ≤ dist (a:ℂ) w)
    (hDrift : (((n:ℝ)-1)/a)/40 ≤ ((rootPoly z).derivative.roots.map
      (fun v => (((a:ℂ)-v)⁻¹).re)).sum) (w : ℂ) (hw : w ∈ (rootPoly z).derivative.roots) :
    let s := (rootPoly z).derivative.roots
    let W := (s.map (fun v => ‖((a:ℂ)-v)⁻¹‖^2)).sum
    let t := Real.sqrt W*u
    ‖((s.erase w).map (fun v => 1-(u:ℂ)/((a:ℂ)-v))).prod‖ ≤
      Real.exp (-(89/500)*t-(213/500)*t^2) := by
  classical
  let s := (rootPoly z).derivative.roots
  let q (v : ℂ) := ((a:ℂ)-v)⁻¹
  let W := (s.map (fun v => ‖q v‖^2)).sum
  let M := (s.map (fun v => (q v).re)).sum
  let J := (s.map (fun v => (q v).im^2)).sum
  let K := ((n:ℝ)-1)/a
  have hap : 0 < a := by linarith
  change 350 ≤ K at hK
  change K/40 ≤ M at hDrift
  have hW : 0 ≤ W := Multiset.sum_nonneg (by
    intro x hx; obtain ⟨v,_,rfl⟩ := Multiset.mem_map.mp hx; positivity)
  have hk : W ≤ (4/3)*K := exterior_reciprocal_mass hn z ha hmean hsep
  have hphase := (angular_trace_floor hn z hap hmean hsep).2
  change a*J ≤ 2*(1+a)*M at hphase
  have hang : J ≤ (7/3)*M := by
    apply (mul_le_mul_iff_right₀ hap).mp
    nlinarith only [hphase, mul_nonneg (by linarith : 0≤M) (show 0≤a-6 by linarith)]
  have hs (v : ℂ) (hv : v ∈ s) : ‖q v‖ ≤ 1 := by
    dsimp [q]; rw [norm_inv]; apply inv_le_one_of_one_le₀
    simpa only [dist_eq_norm] using hsep v (Polynomial.isRoot_of_mem_roots hv)
  have h := phase_omitted (s.map q) (q w) (Multiset.mem_map_of_mem _ hw) hu hu' (by norm_num) (by
    intro d hd; obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp hd; exact hs v hv) (by
      simpa only [Multiset.map_map,Function.comp_def] using hang)
  rw [← Multiset.map_erase_of_mem q s hw] at h
  simp only [Multiset.map_map,Function.comp_def] at h
  change ‖((s.erase w).map (fun v => 1-(u:ℂ)*q v)).prod‖ ≤
    Real.exp (-(1-7/3*(9/50))*u*M-(1/2-(9/50)/(3*(1-9/50)))*u^2*W+u/(1-9/50)) at h
  change ‖((s.erase w).map (fun v => 1-(u:ℂ)/((a:ℂ)-v))).prod‖ ≤ _
  simp only [div_eq_mul_inv (u:ℂ)]
  apply h.trans (Real.exp_le_exp.mpr _)
  have hsqrt : Real.sqrt W ≤ (309/5000)*K := by
    nlinarith only [Real.sq_sqrt hW,Real.sqrt_nonneg W, hk, hK,
      mul_nonneg (show 0≤K by linarith) (show 0≤K-350 by linarith)]
  have hlin : (89/500)*Real.sqrt W ≤ (1-7/3*(9/50))*M-1/(1-9/50) := by
    linarith only [hDrift,hK,hsqrt]
  change _ ≤ -(89/500)*(Real.sqrt W*u)-(213/500)*(Real.sqrt W*u)^2
  rw [mul_pow,Real.sq_sqrt hW]
  norm_num at hlin ⊢
  nlinarith only [mul_le_mul_of_nonneg_right hlin hu,
    mul_nonneg (sq_nonneg u) hW]

/-- The signed second-order product estimate on any retained subinterval. -/
theorem exterior_phase_bound {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) {a u H : ℝ}
    (ha : 6 ≤ a) (hu : 0 ≤ u) (hu' : u ≤ H) (hH : H<1)
    (hmean : ∑ i, ‖z i‖ = n)
    (hsep : ∀ w, (rootPoly z).derivative.eval w=0 → 1 ≤ dist (a:ℂ) w)
    (hDrift : 0≤((rootPoly z).derivative.roots.map (fun v => (((a:ℂ)-v)⁻¹).re)).sum)
    (w : ℂ) (hw : w ∈ (rootPoly z).derivative.roots) :
    let s := (rootPoly z).derivative.roots
    let W := (s.map (fun v => ‖((a:ℂ)-v)⁻¹‖^2)).sum
    let M := (s.map (fun v => (((a:ℂ)-v)⁻¹).re)).sum
    ‖((s.erase w).map (fun v => 1-(u:ℂ)/((a:ℂ)-v))).prod‖ ≤
      Real.exp (-(1-7/3*H)*u*M-(1/2-H/(3*(1-H)))*u^2*W+u/(1-H)) := by
  classical
  let s := (rootPoly z).derivative.roots
  let q (v : ℂ) := ((a:ℂ)-v)⁻¹
  let W := (s.map (fun v => ‖q v‖^2)).sum
  let M := (s.map (fun v => (q v).re)).sum
  let J := (s.map (fun v => (q v).im^2)).sum
  have hap : 0 < a := by linarith
  change 0 ≤ M at hDrift
  have hW : 0 ≤ W := Multiset.sum_nonneg (by
    intro x hx; obtain ⟨v,_,rfl⟩ := Multiset.mem_map.mp hx; positivity)
  have hphase := (angular_trace_floor hn z hap hmean hsep).2
  change a*J ≤ 2*(1+a)*M at hphase
  have hang : J ≤ (7/3)*M := by
    apply (mul_le_mul_iff_right₀ hap).mp
    nlinarith only [hphase, mul_nonneg (by linarith : 0≤M) (show 0≤a-6 by linarith)]
  have hs (v : ℂ) (hv : v ∈ s) : ‖q v‖ ≤ 1 := by
    dsimp [q]; rw [norm_inv]; apply inv_le_one_of_one_le₀
    simpa only [dist_eq_norm] using hsep v (Polynomial.isRoot_of_mem_roots hv)
  have h := phase_omitted (s.map q) (q w) (Multiset.mem_map_of_mem _ hw) hu hu' hH (by
    intro d hd; obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp hd; exact hs v hv) (by
      simpa only [Multiset.map_map,Function.comp_def] using hang)
  rw [← Multiset.map_erase_of_mem q s hw] at h
  simp only [Multiset.map_map,Function.comp_def] at h
  change ‖((s.erase w).map (fun v => 1-(u:ℂ)*q v)).prod‖ ≤
    Real.exp (-(1-7/3*(H))*u*M-(1/2-(H)/(3*(1-H)))*u^2*W+u/(1-H)) at h
  simpa only [div_eq_mul_inv (u:ℂ)] using h

/-- At real reciprocal sum at least 100 the first radial interval has absolute exponential decay. -/
theorem exterior_initial_abs_drift {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) {a u : ℝ}
    (ha : 6 ≤ a) (hu : 0 ≤ u) (hu' : u ≤ 3/10)
    (hmean : ∑ i, ‖z i‖ = n)
    (hsep : ∀ w, (rootPoly z).derivative.eval w=0 → 1 ≤ dist (a:ℂ) w)
    (hDrift : 100 ≤ ((rootPoly z).derivative.roots.map (fun v => (((a:ℂ)-v)⁻¹).re)).sum)
    (w : ℂ) (hw : w ∈ (rootPoly z).derivative.roots) :
    ‖(((rootPoly z).derivative.roots.erase w).map (fun v => 1-(u:ℂ)/((a:ℂ)-v))).prod‖ ≤
      Real.exp (-28*u) := by
  classical
  let s := (rootPoly z).derivative.roots
  let q (v : ℂ) := ((a:ℂ)-v)⁻¹
  let W := (s.map (fun v => ‖q v‖^2)).sum
  let M := (s.map (fun v => (q v).re)).sum
  let J := (s.map (fun v => (q v).im^2)).sum
  have hap : 0 < a := by linarith
  change 100 ≤ M at hDrift
  have hW : 0 ≤ W := Multiset.sum_nonneg (by
    intro x hx; obtain ⟨v,_,rfl⟩ := Multiset.mem_map.mp hx; positivity)
  have hphase := (angular_trace_floor hn z hap hmean hsep).2
  change a*J ≤ 2*(1+a)*M at hphase
  have hang : J ≤ (7/3)*M := by
    apply (mul_le_mul_iff_right₀ hap).mp
    nlinarith only [hphase, mul_nonneg (by linarith : 0≤M) (show 0≤a-6 by linarith)]
  have hs (v : ℂ) (hv : v ∈ s) : ‖q v‖ ≤ 1 := by
    dsimp [q]; rw [norm_inv]; apply inv_le_one_of_one_le₀
    simpa only [dist_eq_norm] using hsep v (Polynomial.isRoot_of_mem_roots hv)
  have h := phase_omitted (s.map q) (q w) (Multiset.mem_map_of_mem _ hw) hu hu' (by norm_num) (by
    intro d hd; obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp hd; exact hs v hv) (by
      simpa only [Multiset.map_map,Function.comp_def] using hang)
  rw [← Multiset.map_erase_of_mem q s hw] at h
  simp only [Multiset.map_map,Function.comp_def] at h
  change ‖((s.erase w).map (fun v => 1-(u:ℂ)*q v)).prod‖ ≤
    Real.exp (-(1-7/3*(3/10))*u*M-(1/2-(3/10)/(3*(1-3/10)))*u^2*W+u/(1-3/10)) at h
  change ‖((s.erase w).map (fun v => 1-(u:ℂ)/((a:ℂ)-v))).prod‖ ≤ _
  simp only [div_eq_mul_inv (u:ℂ)]
  apply h.trans (Real.exp_le_exp.mpr _)
  norm_num
  nlinarith only [mul_le_mul_of_nonneg_right hDrift hu,mul_nonneg (sq_nonneg u) hW,hu]

/-- Signed second-order envelope with the actual imaginary moment and the
exact omission divisor, as used by the archived drift integral. -/
theorem exterior_phase_omitted_sharp {n : ℕ} (z : Fin n → ℂ) {a u : ℝ}
    (hu : 0≤u) (hu1 : u<1)
    (hsep : ∀ w, (rootPoly z).derivative.eval w=0 → 1≤dist (a:ℂ) w)
    (w : ℂ) (hw : w∈(rootPoly z).derivative.roots) :
    let s := (rootPoly z).derivative.roots
    let q := fun v : ℂ => ((a:ℂ)-v)⁻¹
    let W := (s.map (fun v => ‖q v‖^2)).sum
    let M := (s.map (fun v => (q v).re)).sum
    let J := (s.map (fun v => (q v).im^2)).sum
    ‖((s.erase w).map (fun v => 1-(u:ℂ)/((a:ℂ)-v))).prod‖ ≤
      Real.exp (-u*M+u^2*J-(u^2/2-u^3/(3*(1-u)))*W)/(1-u) := by
  intro s q W M J
  let Q := s.map q
  have hq (v : ℂ) (hv : v∈s) : ‖q v‖≤1 := by
    dsimp only [q]; rw [norm_inv]; apply inv_le_one_of_one_le₀
    simpa only [dist_eq_norm] using hsep v (Polynomial.isRoot_of_mem_roots hv)
  obtain ⟨e,he,hE⟩ := gaussian_product_exponent Q hu le_rfl hu1 (by
    intro x hx; obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp hx; exact hq v hv)
  have hfull : ‖(Q.map (fun x => 1-(u:ℂ)*x)).prod‖ ≤
      Real.exp (-u*M+u^2*J-(u^2/2-u^3/(3*(1-u)))*W) := by
    rw [he,Complex.norm_exp,Complex.add_re,phase_real]
    apply Real.exp_le_exp.mpr
    dsimp only [Q,M,W,J] at *
    simp only [Multiset.map_map,Function.comp_def] at *
    nlinarith only [Complex.re_le_norm e,hE]
  have heq := congrArg (fun c : Multiset ℂ => ‖(c.map (fun v => 1-(u:ℂ)*q v)).prod‖) (Multiset.cons_erase hw)
  simp only [Multiset.map_cons,Multiset.prod_cons,norm_mul] at heq
  have ht := norm_sub_norm_le (1:ℂ) ((u:ℂ)*q w)
  simp only [norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg hu] at ht
  have hl : 1-u≤‖1-(u:ℂ)*q w‖ := by linarith only [ht,mul_le_of_le_one_right hu (hq w hw)]
  change ‖((s.erase w).map (fun v => 1-(u:ℂ)*q v)).prod‖≤_
  rw [le_div_iff₀ (sub_pos.mpr hu1),mul_comm]
  apply (mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans
  dsimp only [Q] at hfull
  simp only [Multiset.map_map,Function.comp_def] at hfull
  exact heq.le.trans hfull

end Borcea
