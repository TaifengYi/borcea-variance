import Borcea.EndpointExteriorLowRatioReserve

namespace Borcea

/-- In all degrees from 300 the original radius is below two sevenths of the degree.
This removes the low-ratio end of the archived radius-thirteen collision rectangles. -/
theorem EndpointViolation.exterior_ratio_gt_seven_halves_300 {n : ℕ} (hn : 300≤n)
    {z : Fin n → ℂ} {i : Fin n} {a : ℝ} (V : EndpointViolation z i a) :
    7/2 < (n:ℝ)/a := by
  by_contra! hk
  have hN : (300:ℝ)≤n := by exact_mod_cast hn
  have ha := (div_le_iff₀ V.radius_pos).mp hk
  obtain ⟨H,p,b,u,hcard,hu,hbudget,habs⟩ := V.betaWitness (by omega) (T:=8) (by norm_num)
  have hbc := Finset.sum_nonneg (s:=Finset.univ) (fun (j: Fin H) _ => norm_nonneg (b j))
  have hcR : (H:ℝ)+p+1=n := by exact_mod_cast hcard
  have hp : p≤3 := by
    by_contra! hp
    have h4 : (4:ℝ)≤p := by exact_mod_cast (show 4≤p by omega)
    have hh := mul_le_mul_of_nonneg_right h4 (show 0≤a-8 by linarith only [ha,hN])
    linarith only [hbudget,hbc,ha,hN,hh]
  have hpR : (p:ℝ)≤3 := by exact_mod_cast hp
  have hp0 := Nat.cast_nonneg (α:=ℝ) p
  have hH : 0<(H:ℝ) := by linarith only [hcR,hpR,hN]
  have hmax := (V.radius_lt_three_sevenths (by omega)).1
  have hhalf : ‖u‖≤((H:ℝ)+2)/2 := by linarith only [hu,hmax,hcR,hpR,hN]
  let y := (∑ j, ‖b j‖)/(H:ℝ)
  have hy : 0≤y := by dsimp [y]; positivity
  have hHy : (H:ℝ)*y=∑ j, ‖b j‖ := by dsimp [y]; field_simp
  have hreserve : 7*(218/200)*((H:ℝ)+2) ≤ 8*H := by linarith only [hcR,hpR,hN]
  have hkeep : (p:ℝ)*a+7*(218/200)*((H:ℝ)+2)*y < ((H:ℝ)+2)*(218/200) := by
    have hh := mul_le_mul_of_nonneg_right hreserve hy
    rw [mul_assoc (8:ℝ),hHy] at hh
    nlinarith only [hbudget,hh,hcR,hpR,hN]
  have hex : Real.exp (1-a) ≤ 1/1000 := by
    rw [show 1-a=-(a-1) by ring,Real.exp_neg,inv_eq_one_div]
    have hx := Real.sum_le_exp_of_nonneg (x:=(10:ℝ)) (by norm_num) 6
    norm_num [Finset.sum_range_succ,Nat.factorial] at hx
    exact one_div_le_one_div_of_le (by norm_num) ((by linarith only [hx] : (1000:ℝ)≤Real.exp 10).trans
      (Real.exp_le_exp.mpr (by linarith only [ha,hN])))
  exact LowRatioDisk.endpointBeta_reserve_impossible_seven (by omega) (Or.inl (by omega)) hp
    V.radius_pos hu hhalf hkeep (habs.trans hex)

end Borcea
