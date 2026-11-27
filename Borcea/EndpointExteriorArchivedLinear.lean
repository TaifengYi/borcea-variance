import Borcea.EndpointExteriorLinearCollision

namespace Borcea

/-- The absolute constant/linear test in the archived collision checker.
X and r are arbitrary upper bounds furnished by a rectangle. -/
theorem endpointBeta_archived_linear {H p : ℕ} (hp : p≤1) (b : Fin H → ℂ) (u : ℂ)
    {X r : ℝ} (hx : (∑ j,‖b j‖)/(H:ℝ)≤X) (hX : X<1)
    (hr : (p:ℝ)*‖u‖/((H:ℝ)+2)≤r) :
    (1-r)*(1-X/(1-X))-r*X/(1-X)^2 ≤
      ‖∑ l∈Finset.range (H+1), betaSymmetric b l/(H.choose l:ℂ)*endpointBetaRow H p l u‖ := by
  let F := endpointBetaRow H p 0 u
  let Z := (p:ℂ)*u/((H:ℂ)+2)
  have hX0 : 0≤X := le_trans (by positivity) hx
  have hX1 : 0<1-X := by linarith
  have hZ : ‖Z‖≤r := by
    simpa only [Z,norm_mul,norm_div,Complex.norm_natCast,show ‖(H:ℂ)+2‖=(H:ℝ)+2 by
      simpa using Complex.norm_natCast (H+2)] using hr
  have hF : F=1-Z := by
    rcases (show p=0 ∨ p=1 by omega) with rfl|rfl
    · norm_num [F,Z,endpointBetaRow,Finset.sum_range_succ,betaRadialCoeff_rising]
    · norm_num [F,Z,endpointBetaRow,Finset.sum_range_succ,betaRadialCoeff_rising,Nat.ascFactorial]
      ring
  have hrow (j : ℕ) (hj : j≤H) : endpointBetaRow H p j u=F-(j:ℂ)*Z := by
    rw [hF]
    rcases (show p=0 ∨ p=1 by omega) with rfl|rfl
    · norm_num [Z,endpointBetaRow,Finset.sum_range_succ,betaRadialCoeff_rising _ _ _ _ hj]
    · norm_num [Z,endpointBetaRow,Finset.sum_range_succ,betaRadialCoeff_rising _ _ _ _ hj,Nat.ascFactorial]
      ring
  have hLead : 1-r≤‖F‖ := by
    have h := norm_add_le (1-Z) Z
    rw [sub_add_cancel,norm_one,←hF] at h; linarith
  have hTail : ‖∑ j∈Finset.range H, betaSymmetric b (j+1)/(H.choose (j+1):ℂ)*endpointBetaRow H p (j+1) u‖
      ≤ ‖F‖*(X/(1-X))+r*X/(1-X)^2 := by
    let g (j : ℕ) := X^(j+1)*(‖F‖+((j:ℝ)+1)*r)
    have hr0 : 0≤r := le_trans (norm_nonneg _) hZ
    have hg : HasSum g (‖F‖*(X/(1-X))+r*X/(1-X)^2) := by
      have hg1 := (hasSum_geometric_of_lt_one hX0 hX).mul_left (‖F‖*X)
      have hg2 := (hasSum_choose_mul_geometric_of_norm_lt_one 1
        (by simpa [Real.norm_eq_abs,abs_of_nonneg hX0] using hX : ‖X‖<1)).mul_left (r*X)
      have hh := hg1.add hg2
      rw [show ‖F‖*X*(1-X)⁻¹+r*X*(1/(1-X)^(1+1)) =
        ‖F‖*(X/(1-X))+r*X/(1-X)^2 by ring] at hh
      apply hh.congr; intro j; dsimp only [g]
      simp only [Nat.choose_one_right,Nat.cast_add,Nat.cast_one,pow_succ]; ring
    apply (norm_sum_le _ _).trans
    apply le_trans _ (hg.tsum_eq ▸ hg.summable.sum_le_tsum (Finset.range H) (fun j _ => by dsimp [g]; positivity))
    apply Finset.sum_le_sum
    intro j hj
    have hjH : j+1≤H := by simpa using hj
    have hsym : ‖betaSymmetric b (j+1)/(H.choose (j+1):ℂ)‖ ≤ X^(j+1) := by
      apply le_trans _ (pow_le_pow_left₀ (by positivity) hx (j+1))
      rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast Nat.choose_pos hjH),mul_comm]
      exact beta_coefficient_abs b (j+1)
    rw [norm_mul,hrow _ hjH]
    apply mul_le_mul hsym _ (norm_nonneg _) (pow_nonneg hX0 _)
    apply (norm_sub_le _ _).trans
    rw [norm_mul,Complex.norm_natCast,Nat.cast_add,Nat.cast_one]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hZ (by positivity)) _
  rw [Finset.sum_range_succ',show betaSymmetric b 0/(H.choose 0:ℂ)=1 by simp [betaSymmetric],one_mul]
  let T := ∑ j∈Finset.range H, betaSymmetric b (j+1)/(H.choose (j+1):ℂ)*endpointBetaRow H p (j+1) u
  change _ ≤ ‖T+F‖
  have h := norm_sub_le (T+F) T
  rw [add_sub_cancel_left] at h
  change ‖T‖≤_ at hTail
  by_cases hc : 0≤1-X/(1-X)
  · nlinarith only [h,hTail,mul_le_mul_of_nonneg_right hLead hc]
  · by_cases hr1 : r≤1
    · have h0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr1) (le_of_not_ge hc)
      nlinarith only [h0,div_nonneg (mul_nonneg (le_trans (norm_nonneg _) hZ) hX0) (sq_nonneg (1-X)),norm_nonneg (T+F)]
    · have hxr : 0≤X/(1-X) := div_nonneg hX0 hX1.le
      have hs : X/(1-X) ≤ X/(1-X)^2 := by
        rw [div_le_div_iff₀ hX1 (sq_pos_of_pos hX1)]
        nlinarith only [mul_nonneg (sq_nonneg X) hX1.le]
      have h1 := mul_le_mul_of_nonneg_left hs (le_trans (norm_nonneg _) hZ)
      rw [←mul_div_assoc r X ((1-X)^2)] at h1
      nlinarith only [h1,hxr,hr1,norm_nonneg (T+F)]

/-- In the complete low-ratio region of the 300-degree enclosure, the first
two counts are impossible at every inverse cutoff at most two fifths. -/
theorem endpointBeta_linear_exclusion_low_ratio {n H p : ℕ} (hn : 300≤n) (hp : p≤1)
    {b : Fin H → ℂ} {u : ℂ} {a T : ℝ} (ha : 6≤a) (hK : (22/5)*a≤n)
    (hT : 5/2≤T) (hTa : T≤a) (hc : H+p+1=n) (hu : ‖u‖≤a)
    (hbudget : (p:ℝ)*(a-T)+T*(∑ j,‖b j‖) ≤ (n:ℝ)-1)
    (habs : ‖∑ l∈Finset.range (H+1),betaSymmetric b l/(H.choose l:ℂ)*endpointBetaRow H p l u‖
       ≤Real.exp (1-a)) : False := by
  let x := (∑ j,‖b j‖)/(H:ℝ)
  let r := (p:ℝ)*‖u‖/((H:ℝ)+2)
  have hN : (300:ℝ)≤n := by exact_mod_cast hn
  have hH2 : (n:ℝ)≤H+2 := by exact_mod_cast (show n≤H+2 by omega)
  have hH : 0<(H:ℝ) := by linarith
  have hB : 0<(H:ℝ)+2 := by positivity
  have hsum := Finset.sum_nonneg (s:=Finset.univ) (fun (j : Fin H) _ => norm_nonneg (b j))
  have hbase : x≤81/200 := (div_le_iff₀ hH).mpr (by
    linarith only [mul_le_mul_of_nonneg_right hT hsum,hbudget,hH2,hN,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) p) (sub_nonneg.mpr hTa)])
  have hI := habs.trans (show Real.exp (1-a)≤1/100 by
    rw [show 1-a=-(a-1) by ring,Real.exp_neg,inv_eq_one_div]
    have h5 := Real.sum_le_exp_of_nonneg (x:=(5:ℝ)) (by norm_num) 8
    norm_num [Finset.sum_range_succ,Nat.factorial] at h5
    exact one_div_le_one_div_of_le (by norm_num) ((by linarith : (100:ℝ)≤Real.exp 5).trans
      (Real.exp_le_exp.mpr (by linarith))))
  by_cases hr : r≤1/8
  · have h := (endpointBeta_archived_linear hp b u hbase (by norm_num) hr).trans hI
    norm_num at h
  have hp1 : p=1 := by
    rcases (show p=0 ∨ p=1 by omega) with h|h
    · exfalso; apply hr; simp [r,h]
    · exact h
  have hur : (H:ℝ)+2<8*a := by
    have h := (lt_div_iff₀ hB).mp (lt_of_not_ge hr)
    simp only [hp1,Nat.cast_one,one_mul] at h
    linarith only [h,hu]
  have hxs : x≤9/25 := (div_le_iff₀ hH).mpr (by
    simp only [hp1,Nat.cast_one,one_mul] at hbudget
    by_cases hs : 1≤ ∑ j,‖b j‖
    · have ht := mul_le_mul_of_nonneg_right hT (sub_nonneg.mpr hs)
      nlinarith only [ht,hbudget,hur,hH2,hN]
    · linarith only [hs,hH2,hN])
  have hr5 : r≤5/22 := (div_le_iff₀ hB).mpr (by
    simp only [hp1,Nat.cast_one,one_mul]; linarith only [hu,hK,hH2])
  have h := (endpointBeta_archived_linear hp b u hxs (by norm_num) hr5).trans hI
  norm_num at h

end Borcea
