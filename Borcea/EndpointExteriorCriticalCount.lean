import Borcea.EndpointExteriorCollisionResummation

namespace Borcea

private theorem principal_coeff_bound (H p j : ℕ) (u : ℂ) :
    ‖(betaRadialCoeff H p 0 j:ℂ)*(-u)^j‖ ≤ ((p:ℝ)*‖u‖/((H:ℝ)+2))^j := by
  have hc : p.choose j*j.factorial=p.descFactorial j := by
    rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.mul_comm]
  have hcp : (p.descFactorial j:ℝ)≤(p:ℝ)^j := by exact_mod_cast p.descFactorial_le_pow j
  have hd : ((H:ℝ)+2)^j ≤ ((H+2).ascFactorial j:ℝ) := by exact_mod_cast Nat.pow_succ_le_ascFactorial (H+2) j
  rw [betaRadialCoeff_rising _ _ _ _ (Nat.zero_le H),norm_mul,norm_pow,norm_neg]
  simp only [Nat.zero_add,Nat.one_ascFactorial,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,
    norm_div,norm_mul,Complex.norm_natCast]
  rw [←Nat.cast_mul,hc,div_pow,mul_pow,div_mul_eq_mul_div]
  apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hcp (by positivity)) (by positivity) hd

private theorem geometric_rectangle (H p : ℕ) {x r : ℝ} (hx : 0≤x) (hr : 0≤r) (h : x+r<1) :
    ∑ l ∈ Finset.range (H+1), ∑ j ∈ Finset.range (p+1),x^l*r^j*((l+j).choose j:ℝ)
      ≤ 1/(1-x-r) := by
  have hx1 : x<1 := by linarith
  have hxP : 0<1-x := by linarith
  have hq : r/(1-x)<1 := (div_lt_one hxP).mpr (by linarith)
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ j ∈ Finset.range (p+1),r^j*(1/(1-x)^(j+1)) := by
      apply Finset.sum_le_sum
      intro j _
      have hseries := hasSum_choose_mul_geometric_of_norm_lt_one j (by simpa [Real.norm_eq_abs,abs_of_nonneg hx] using hx1 : ‖x‖<1)
      calc
        _ = r^j*(∑ l ∈ Finset.range (H+1),((l+j).choose j:ℝ)*x^l) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l _; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hseries.tsum_eq ▸ hseries.summable.sum_le_tsum _ (fun _ _ => by positivity)) (pow_nonneg hr j)
    _ = (1/(1-x))*(∑ j ∈ Finset.range (p+1),(r/(1-x))^j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ,div_pow]; field_simp
    _ ≤ (1/(1-x))*(1-r/(1-x))⁻¹ := by
      have hseries := hasSum_geometric_of_lt_one (div_nonneg hr hxP.le) hq
      exact mul_le_mul_of_nonneg_left (hseries.tsum_eq ▸ hseries.summable.sum_le_tsum _ (fun _ _ => by positivity)) (by positivity)
    _ = _ := by field_simp

/-- An explicit collision remainder from the absolute binomial envelope of
the complex beta rows. This bound retains the first-order displacement. -/
theorem endpointBeta_collision_geometric {H p : ℕ} (hH : 0<H) (b : Fin H → ℂ) (u : ℂ)
    {A : ℝ} (hA : 0≤A) (hb : ∀ i, ‖b i‖≤A) :
    let x := (∑ i,‖b i‖)/(H:ℝ)
    let v := (∑ i,b i)/(H:ℂ)
    let r := (p:ℝ)*‖u‖/((H:ℝ)+2)
    x+r<1 → ‖(∑ l ∈ Finset.range (H+1),
      betaSymmetric b l/(H.choose l:ℂ)*endpointBetaRow H p l u) -
      endpointBetaRow H p 0 (u/(1-v))/(1-v)‖ ≤ (x*(x+A)/H)*(1/(1-r-x)^3) := by
  intro x v r h
  have hx : 0≤x := by dsimp [x]; positivity
  have hr : 0≤r := by dsimp [r]; positivity
  have hr1 : r<1 := by linarith
  have hrP : 0<1-r := by linarith
  have hrow (l : ℕ) : ‖collisionRow H p l u‖ ≤ 1/(1-r)^(l+1) := by
    let f (j : ℕ) := ((j+l).choose l:ℝ)*r^j
    have hs : HasSum f (1/(1-r)^(l+1)) := hasSum_choose_mul_geometric_of_norm_lt_one l
      (by simpa [Real.norm_eq_abs,abs_of_nonneg hr] using hr1)
    apply (norm_sum_le _ _).trans
    apply le_trans _ (hs.tsum_eq ▸ hs.summable.sum_le_tsum (Finset.range (p+1)) (fun j _ => by dsimp [f]; positivity))
    apply Finset.sum_le_sum
    intro j _
    rw [norm_mul,Complex.norm_natCast]
    have he : (l+j).choose j = (j+l).choose l := by rw [Nat.add_comm l j,Nat.choose_symm_add]
    rw [he]
    exact (mul_le_mul_of_nonneg_right (principal_coeff_bound H p j u) (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)
  let q := x/(1-r)
  have hq : 0≤q := div_nonneg hx hrP.le
  have hq1 : q<1 := (div_lt_one hrP).mpr (by linarith)
  let g (k : ℕ) := (1/(1-r)^3)*(((k+2).choose 2:ℝ)*q^k)
  have hs := (hasSum_choose_mul_geometric_of_norm_lt_one 2
    (by simpa [Real.norm_eq_abs,abs_of_nonneg hq] using hq1 : ‖q‖<1)).mul_left (1/(1-r)^3)
  have hg : HasSum g (1/(1-r-x)^3) := by
    have he : (1/(1-r)^3)*(1/(1-q)^3)=1/(1-r-x)^3 := by
      dsimp [q]; field_simp
    exact he ▸ hs
  apply endpointBeta_collision_resummation hH b u hA hb (by change x<1; linarith) hg
  intro k
  change ((k:ℝ)+1)*((k:ℝ)+2)/2*x^k*_ ≤ _
  apply (mul_le_mul_of_nonneg_left (hrow (k+2)) (by positivity)).trans_eq
  have hc : ((k+2).choose 2:ℝ)*2=((k:ℝ)+1)*((k:ℝ)+2) := by
    simpa [mul_comm,add_assoc] using congrArg (fun t : ℕ => (t:ℝ)) (Nat.add_one_mul_choose_eq (k+1) 1).symm
  rw [←hc]
  change _ = (1/(1-r)^3)*(((k+2).choose 2:ℝ)*(x/(1-r))^k)
  rw [div_pow x (1-r),show k+2+1=k+3 by omega,pow_add]
  simp only [div_eq_mul_inv,mul_inv_rev,one_mul]
  ring

/-- The finite beta primitive cannot approach zero when the sum of its mean
small-factor size and its scaled large-factor radius is well below one half. -/
theorem endpointBeta_absolute_geometric {H p : ℕ} (b : Fin H → ℂ) (u : ℂ) :
    let x := (∑ i,‖b i‖)/(H:ℝ)
    let r := (p:ℝ)*‖u‖/((H:ℝ)+2)
    x+r<1 → 1+‖(∑ l ∈ Finset.range (H+1),betaSymmetric b l/(H.choose l:ℂ)*endpointBetaRow H p l u)-1‖
      ≤ 1/(1-x-r) := by
  intro x r h
  let S := (Finset.range (H+1)) ×ˢ (Finset.range (p+1))
  let c j := (betaRadialCoeff H p 0 j:ℂ)*(-u)^j
  let f (w : ℕ × ℕ) := collisionMean b w.1*c w.2*((w.1+w.2).choose w.2:ℂ)
  let m (w : ℕ × ℕ) := x^w.1*r^w.2*((w.1+w.2).choose w.2:ℝ)
  have hx : 0≤x := by dsimp [x]; positivity
  have hr : 0≤r := by dsimp [r]; positivity
  have h0 : (0,0)∈S := by simp [S]
  have hf0 : f (0,0)=1 := by simp [f,collisionMean,betaSymmetric,c,betaRadialCoeff_rising _ _ _ _ (Nat.zero_le H)]
  have hm0 : m (0,0)=1 := by simp [m]
  have hI : (∑ l ∈ Finset.range (H+1),betaSymmetric b l/(H.choose l:ℂ)*endpointBetaRow H p l u) = ∑ w ∈ S,f w := by
    dsimp only [S]; rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro l hl
    rw [←collisionRow_eq (by simpa using hl),collisionRow,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [f,c,collisionMean]
    ring
  have hbound (w : ℕ × ℕ) (hw : w∈S) : ‖f w‖≤m w := by
    have hl : w.1≤H := by simpa using (Finset.mem_product.mp hw).1
    have hC : ‖collisionMean b w.1‖ ≤ x^w.1 := by
      rw [collisionMean,norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast Nat.choose_pos hl),mul_comm]
      exact beta_coefficient_abs b w.1
    simpa only [f,m,c,r,norm_mul,Complex.norm_natCast] using
      mul_le_mul_of_nonneg_right (mul_le_mul hC (principal_coeff_bound H p w.2 u) (norm_nonneg _) (pow_nonneg hx _))
        (Nat.cast_nonneg (α:=ℝ) ((w.1+w.2).choose w.2))
  have hf := Finset.add_sum_erase S f h0
  have hm := Finset.add_sum_erase S m h0
  rw [hf0] at hf
  rw [hm0] at hm
  rw [hI,←hf,add_sub_cancel_left]
  calc
    _ ≤ 1+∑ w ∈ S.erase (0,0),m w := by
      gcongr
      apply (norm_sum_le _ _).trans
      exact Finset.sum_le_sum (fun w hw => hbound w (Finset.mem_of_mem_erase hw))
    _ = ∑ w ∈ S,m w := hm
    _ ≤ _ := by dsimp [S,m]; rw [Finset.sum_product]; exact geometric_rectangle H p hx hr h

/-- Exterior lower bound on the number of actual critical roots inside any
cutoff disk. The count is effective for T > 200/99 and retains the degree and
marked-radius dependence needed for a finite beta comparison. -/
theorem EndpointViolation.exterior_critical_count {n : ℕ} (hn : 2≤n)
    {z : Fin n → ℂ} {i : Fin n} {a T : ℝ} (V : EndpointViolation z i a)
    (ha : 6≤a) (hT : 1≤T) :
    (99*T-200)*((n:ℝ)-1) < (299*T+200*a*(T-1))*
      (((rootPoly z).derivative.roots.filter fun w => dist (z i) w < T).card:ℝ) := by
  have hT0 : 0<T := by linarith
  obtain ⟨H,p,b,u,hp,hc,hu,hbudget,habs,_⟩ := V.betaWitnessCounted hn hT0
  have heq : p=((rootPoly z).derivative.roots.filter fun w => dist (z i) w < T).card := by
    rw [hp]
    apply congrArg Multiset.card
    apply Multiset.filter_congr
    intro w hw
    have hfar := V.outside w (Polynomial.isRoot_of_mem_roots hw)
    rw [V.mark_eq,dist_eq_norm] at hfar ⊢
    rw [norm_inv,not_le,←one_div,one_div_lt_one_div hT0 (by linarith only [hfar])]
  rw [←heq]
  by_contra! hcount
  have hN : (2:ℝ)≤n := by exact_mod_cast hn
  have hcR : (H:ℝ)+p+1=n := by exact_mod_cast hc
  have hp0 := Nat.cast_nonneg (α:=ℝ) p
  have hH : 0<(H:ℝ) := by
    by_contra! hh
    have hz : (H:ℝ)=0 := le_antisymm hh (Nat.cast_nonneg _)
    have he : (n:ℝ)-1=p := by linarith only [hcR,hz]
    rw [he] at hcount
    have hpP : 0<(p:ℝ) := by linarith only [hN,he]
    have hbig : 0≤a*(T-1) := by apply mul_nonneg <;> linarith
    nlinarith only [(mul_le_mul_iff_left₀ hpP).mp hcount,hbig,hT]
  let x := (∑ j,‖b j‖)/(H:ℝ)
  let r := (p:ℝ)*‖u‖/((H:ℝ)+2)
  have hsmall : x+r≤99/200 := by
    have hdiv : r ≤ (p:ℝ)*‖u‖/(H:ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hH (by linarith)
    apply (add_le_add le_rfl hdiv).trans
    dsimp only [x]; rw [←add_div,div_le_iff₀ hH]
    apply (mul_le_mul_iff_left₀ hT0).mp
    have hpu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hp0) hT0.le
    nlinarith only [hbudget,hcount,congrArg (fun t : ℝ => T*t) hcR,hpu,hcR]
  let I := ∑ l ∈ Finset.range (H+1),betaSymmetric b l/(H.choose l:ℂ)*endpointBetaRow H p l u
  have h := endpointBeta_absolute_geometric b (p:=p) u (by change x+r<1; linarith only [hsmall])
  change 1+‖I-1‖ ≤ 1/(1-x-r) at h
  have hdist : 1+‖I-1‖ ≤ 200/101 := h.trans (by
    rw [div_le_div_iff₀ (by linarith only [hsmall]) (by norm_num)]; linarith only [hsmall])
  have hI : ‖I‖≤1/100 := by
    apply habs.trans
    rw [show 1-a=-(a-1) by ring,Real.exp_neg,inv_eq_one_div]
    have h5 := Real.sum_le_exp_of_nonneg (x:=(5:ℝ)) (by norm_num) 8
    norm_num [Finset.sum_range_succ,Nat.factorial] at h5
    exact one_div_le_one_div_of_le (by norm_num) ((by linarith only [h5] : (100:ℝ)≤Real.exp 5).trans
      (Real.exp_le_exp.mpr (by linarith only [ha])))
  have hh := norm_sub_le I (I-1)
  rw [sub_sub_cancel,norm_one] at hh
  linarith only [hh,hdist,hI]

/-- In degree at least 300, a violating exterior mark forces more than
7n/(25a) critical points within distance five, counted with multiplicity. -/
theorem EndpointViolation.exterior_critical_count_five {n : ℕ} (hn : 300≤n)
    {z : Fin n → ℂ} {i : Fin n} {a : ℝ} (V : EndpointViolation z i a) (ha : 6≤a) :
    (7:ℝ)*n < 25*a*(((rootPoly z).derivative.roots.filter fun w => dist (z i) w < 5).card:ℝ) := by
  let p := ((rootPoly z).derivative.roots.filter fun w => dist (z i) w < 5).card
  have h := V.exterior_critical_count (by omega) ha (show (1:ℝ)≤5 by norm_num)
  change (99*5-200)*((n:ℝ)-1) < (299*5+200*a*(5-1))*(p:ℝ) at h
  change (7:ℝ)*n < 25*a*p
  by_contra! hpa
  have hN : (300:ℝ)≤n := by exact_mod_cast hn
  have hpR : 150*(p:ℝ)≤7*n := by nlinarith only [hpa,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) p)]
  nlinarith only [hN,hpa,hpR,h]

end Borcea
