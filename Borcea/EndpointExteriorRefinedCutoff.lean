import Borcea.EndpointExteriorFineScaled
import Borcea.EndpointExteriorDriftBands300
import Borcea.EndpointExteriorVariationReserve
import Borcea.EndpointGaussianComplete
import Borcea.LargeRadialClosurePacket

namespace Borcea

/-- The verified drift caps imply the exterior ratio from degree 5,350. -/
theorem EndpointViolation.exterior_ratio_350_from_5350
    {n : ℕ} (hn : 5350≤n) {z : Fin n → ℂ} {i : Fin n} {a : ℝ} (V : EndpointViolation z i a) :
    350 ≤ ((n:ℝ)-1)/a := by
  by_contra! hbad
  have hN : (5350:ℝ) ≤ n := by exact_mod_cast hn
  have ha := (div_lt_iff₀ V.radius_pos).mp hbad
  have ha15 : 15≤a := by linarith only [ha,hN]
  let T : ℝ := 51/10
  have hT : 0 < T := by norm_num [T]
  obtain ⟨H,p,b,u,hcard,hu,hbudget,habs,hsig⟩ := V.betaWitnessSigned (by omega) (T:=T) hT
  have hbc := Finset.sum_nonneg (s:=Finset.univ) (fun (j: Fin H) _ => norm_nonneg (b j))
  have hbcT := mul_nonneg hT.le hbc
  have hcR : (H:ℝ)+p+1=n := by exact_mod_cast hcard
  have hTa : 0<a-T := by dsimp [T]; linarith only [ha15]
  have hpc : p ≤ 550 := by
    by_contra! hg
    have h551 : 551 ≤ (p:ℝ) := by exact_mod_cast (show 551 ≤ p by omega)
    have h := mul_le_mul_of_nonneg_right h551 hTa.le
    dsimp only [T] at h hbudget hbcT
    linarith only [hbudget,hbcT,hN,ha,h]
  have hpR : (p:ℝ) ≤ 550 := by exact_mod_cast hpc
  have hH : 0 < (H:ℝ) := by linarith only [hcR,hpR,hN]
  have hmax := (V.radius_lt_three_sevenths (by omega)).1
  have hhalf : ‖u‖ ≤ ((H:ℝ)+2)/2 := by linarith only [hu,hmax,hcR,hpR,hN]
  let B := (H:ℝ)+2
  let y := (∑ j, ‖b j‖)/(H:ℝ)
  have hy : 0≤y := by dsimp [y]; positivity
  have hHy : (H:ℝ)*y = ∑ j, ‖b j‖ := by dsimp [y]; field_simp
  have hreserve : 5*(1017/1000)*B ≤ T*H := by
    dsimp [B,T]; linarith only [hN,hcR,hpR]
  have hex : Real.exp (1-a) ≤ 1/1000 := by
    rw [show 1-a=-(a-1) by ring,Real.exp_neg,inv_eq_one_div]
    have hx := Real.sum_le_exp_of_nonneg (x:=(10:ℝ)) (by norm_num) 6
    norm_num [Finset.sum_range_succ,Nat.factorial] at hx
    exact one_div_le_one_div_of_le (by norm_num) ((by linarith only [hx] : (1000:ℝ)≤Real.exp 10).trans
      (Real.exp_le_exp.mpr (by linarith only [ha15])))
  by_cases hK : 12 ≤ ((n:ℝ)-1)/a
  · have hbudget' := hsig (by norm_num [T]) (by linarith only [hTa])
    let M := ((rootPoly z).derivative.roots.map (fun v => (((a:ℂ)-v)⁻¹).re)).sum
    let C : ℝ := 83
    let R : ℝ := 1017/1000
    have hbands := V.exterior_drift_lt_certified_bands (by omega) (by linarith only [ha15])
      (Or.inr ⟨by linarith only [ha15],by linarith only [hK]⟩) hbad.le
    change ((_ ≤ 21 → M<13) ∧ (21≤_ → _≤60 → M<15) ∧
      (60≤_ → _≤150 → M<12) ∧ (150≤_ → M<10)) at hbands
    have hC200 : C≤200 := by norm_num [C]
    change T*(a-1)*(∑ j, ‖b j‖) ≤ (a-T)*((H:ℝ)-(p:ℝ)*a)+a*T*M at hbudget'
    have hDr : a*T*M ≤ (a-T)*C := by
      by_cases hk150 : 150≤((n:ℝ)-1)/a
      · have hh := mul_le_mul_of_nonneg_left (hbands.2.2.2 hk150).le (mul_nonneg V.radius_pos.le hT.le)
        dsimp [T,C] at hh ⊢
        linarith only [hh,ha15]
      · by_cases hk60 : 60≤((n:ℝ)-1)/a
        · have ha35 := (div_lt_iff₀ V.radius_pos).mp (lt_of_not_ge hk150)
          have hh := mul_le_mul_of_nonneg_left (hbands.2.2.1 hk60 (le_of_not_ge hk150)).le (mul_nonneg V.radius_pos.le hT.le)
          dsimp [T,C] at hh ⊢
          linarith only [hh,ha35,hN]
        · have ha89 := (div_lt_iff₀ V.radius_pos).mp (lt_of_not_ge hk60)
          have hM15 : M≤15 := by
            by_cases hk21 : ((n:ℝ)-1)/a≤21
            · linarith only [hbands.1 hk21]
            · exact (hbands.2.1 (le_of_not_ge hk21) (le_of_not_ge hk60)).le
          have hh := mul_le_mul_of_nonneg_left hM15 (mul_nonneg V.radius_pos.le hT.le)
          dsimp [T,C] at hh ⊢
          linarith only [hh,ha89,hN]
    have hp : p≤349 := by
      have hpos := mul_nonneg (mul_nonneg hT.le (show 0≤a-1 by linarith)) hbc
      have hpa : (p:ℝ)*a ≤ H+200 := (mul_le_mul_iff_right₀ hTa).mp (by nlinarith only [hbudget',hDr,hpos,mul_le_mul_of_nonneg_left hC200 hTa.le])
      by_contra! hp
      have hpc' : (350:ℝ)≤p := by exact_mod_cast (show 350≤p by omega)
      have hHo : (H:ℝ) ≤ n := by exact_mod_cast (show H≤n by omega)
      linarith only [hpa,ha,hcR,hpc',mul_le_mul_of_nonneg_right hpc' V.radius_pos.le]
    have hpre : (a-T)*(5*R*B) ≤ T*(a-1)*H := by
      have hh : 5*R*B≤T*H := hreserve
      have h1 := mul_le_mul_of_nonneg_left hh hTa.le
      have h2 := mul_le_mul_of_nonneg_right (show a-T≤a-1 by dsimp [T]; linarith) (show 0≤T*H by positivity)
      nlinarith only [h1,h2]
    have hkeep : (p:ℝ)*a+5*R*B*y < B*R := by
      apply (mul_lt_mul_iff_right₀ hTa).mp
      have hC : (H:ℝ)+C < B*R := by
        have hu : (p:ℝ)≤349 := by exact_mod_cast hp
        dsimp [B,R,C]; linarith only [hcR,hu,hN]
      have he : T*(a-1)*(H:ℝ)*y=T*(a-1)*(∑ j, ‖b j‖) := by rw [mul_assoc,hHy]
      have hs := mul_le_mul_of_nonneg_right hpre hy
      rw [he] at hs
      calc
        _ = (a-T)*((p:ℝ)*a)+((a-T)*(5*R*B))*y := by ring
        _ ≤ (a-T)*((p:ℝ)*a)+T*(a-1)*(∑ j, ‖b j‖) := add_le_add le_rfl hs
        _ ≤ (a-T)*((p:ℝ)*a)+((a-T)*((H:ℝ)-(p:ℝ)*a)+a*T*M) := add_le_add le_rfl hbudget'
        _ ≤ _ := add_le_add le_rfl (add_le_add le_rfl hDr)
        _ = (a-T)*((H:ℝ)+C) := by ring
        _ < _ := mul_lt_mul_of_pos_left hC hTa
    exact ExteriorVariationDisk.reserve_impossible (by omega) hp V.radius_pos hu hhalf hkeep (habs.trans hex)
  · have ha12 := (div_lt_iff₀ V.radius_pos).mp (lt_of_not_ge hK)
    have hp : p≤12 := by
      by_contra! hp
      have hpc' : (13:ℝ)≤p := by exact_mod_cast (show 13≤p by omega)
      have h := mul_le_mul_of_nonneg_right hpc' hTa.le
      dsimp only [T] at h hbudget hbcT
      linarith only [hbudget,hbcT,h,hN,ha12]
    have hp12 : (p:ℝ)≤12 := by exact_mod_cast hp
    have hkeep : (p:ℝ)*a+5*(1017/1000)*B*y < B*(1017/1000) := by
      have hh := mul_le_mul_of_nonneg_right hreserve hy
      have hty : T*(H:ℝ)*y=T*∑ j, ‖b j‖ := by rw [mul_assoc,hHy]
      rw [hty] at hh
      dsimp [B,T] at *
      nlinarith only [hbudget,hh,hcR,hp12,hN]
    exact ExteriorVariationDisk.reserve_impossible (by omega) (by omega) V.radius_pos hu hhalf hkeep (habs.trans hex)

theorem EndpointViolation.exterior_ratio_350_from_8850
    {n : ℕ} (hn : 8850≤n) {z : Fin n → ℂ} {i : Fin n} {a : ℝ} (V : EndpointViolation z i a) :
    350≤((n:ℝ)-1)/a := V.exterior_ratio_350_from_5350 (by omega)

theorem EndpointViolation.exterior_ratio_350_from_9451_of_grid
    (_grid : ∀ i b : ℕ, i<33 → b<24 → ExteriorFineGrid.good i b = true)
    {n : ℕ} (hn : 9451≤n) {z : Fin n → ℂ} {i : Fin n} {a : ℝ} (V : EndpointViolation z i a) :
    350 ≤ ((n:ℝ)-1)/a := V.exterior_ratio_350_from_8850 (by omega)

theorem EndpointViolation.exterior_ratio_350_from_9501_of_grid
    (grid : ∀ i b : ℕ, i<33 → b<24 → ExteriorFineGrid.good i b = true)
    {n : ℕ} (hn : 9501≤n) {z : Fin n → ℂ} {i : Fin n} {a : ℝ} (V : EndpointViolation z i a) :
    350 ≤ ((n:ℝ)-1)/a := V.exterior_ratio_350_from_9451_of_grid grid (by omega)

end Borcea
