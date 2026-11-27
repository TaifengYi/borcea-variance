import Borcea.EndpointExteriorSublinear
import Borcea.EndpointExteriorLowRatioDisk

namespace Borcea.LowRatioDisk

private theorem third_tail {H p : ℕ} (b : Fin H → ℂ) {u : ℂ} {C : ℝ} (hC : 0≤C)
    (hrow : ∀ j, j+1≤H → ‖endpointBetaRow H p (j+1) u‖ ≤ C*((p:ℝ)+1)^j)
    (hx : (∑ j, ‖b j‖)/(H:ℝ)*((p:ℝ)+1) ≤ 1/3) :
    ‖∑ j ∈ Finset.range H, betaSymmetric b (j+1)/(H.choose (j+1):ℂ)*endpointBetaRow H p (j+1) u‖ ≤
      (3/2)*C*((∑ j, ‖b j‖)/(H:ℝ)) := by
  let y := (∑ j, ‖b j‖)/(H:ℝ)
  let x := y*((p:ℝ)+1)
  let D := C*y
  have hy : 0≤y := by dsimp [y]; positivity
  have hD : 0≤D := by dsimp [D]; positivity
  have hx' : x ≤ 1/3 := hx
  have hx0 : 0≤x := by dsimp [x]; positivity
  have hgeom (k : ℕ) : ∑ j ∈ Finset.range k,x^j ≤ 3/2 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ']
      simp only [pow_succ,← Finset.sum_mul,pow_zero]
      nlinarith only [mul_le_mul_of_nonneg_right ih hx0,hx']
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ Finset.range H, D*x^j := by
      apply Finset.sum_le_sum
      intro j hj
      have hjH : j+1 ≤ H := by simpa using hj
      have hsym : ‖betaSymmetric b (j+1)/(H.choose (j+1):ℂ)‖ ≤ y^(j+1) := by
        rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast Nat.choose_pos hjH),mul_comm]
        exact beta_coefficient_abs b (j+1)
      rw [norm_mul]
      apply (mul_le_mul hsym (hrow j hjH) (norm_nonneg _) (pow_nonneg hy _)).trans
      dsimp only [D,x]
      rw [pow_succ,mul_pow]
      exact le_of_eq (by ring)
    _ ≤ _ := by rw [← Finset.mul_sum]; have := mul_le_mul_of_nonneg_left (hgeom H) hD; dsimp [D,y] at this; linarith only [this]


/-- The finite-beta obstruction once the signed or unsigned physical budget leaves
enough room between the collapsed argument and the certified collision disk. -/
theorem endpointBeta_reserve_impossible_seven {H p : ℕ} (hH0 : 295≤H) (hsize : p≤370 ∨ 50000≤H) (hp : p≤3)
    {b : Fin H → ℂ} {u : ℂ} {a : ℝ} (ha : 0<a) (hu : ‖u‖≤a)
    (hhalf : ‖u‖≤((H:ℝ)+2)/2)
    (hkeep : (p:ℝ)*a+7*(218/200)*((H:ℝ)+2)*((∑ j, ‖b j‖)/(H:ℝ)) < ((H:ℝ)+2)*(218/200))
    (habs : ‖∑ l ∈ Finset.range (H+1), betaSymmetric b l/(H.choose l:ℂ)*endpointBetaRow H p l u‖ ≤ 1/1000) : False := by
  let B := (H:ℝ)+2
  let y := (∑ j, ‖b j‖)/(H:ℝ)
  let δ := 1-(p:ℝ)*a/(B*(218/200))
  let L := ‖endpointBetaRow H p 0 u‖
  have hL : 0 ≤ L := norm_nonneg _
  have hB : 0 < B := by dsimp [B]; positivity
  have hBR : 0 < B*(218/200) := by positivity
  have hy : 0≤y := by dsimp [y]; positivity
  have hp0 := Nat.cast_nonneg (α:=ℝ) p
  change (p:ℝ)*a+7*(218/200)*B*y < B*(218/200) at hkeep
  have hyδ : 7*y < δ := by
    have h := (div_lt_iff₀ hBR).mpr (show (p:ℝ)*a < (1-7*y)*(B*(218/200)) by nlinarith only [hkeep])
    dsimp [δ]; linarith only [h]
  have hδ : 0<δ := by linarith only [hy,hyδ]
  have hδ1 : δ≤1 := by dsimp [δ]; linarith only [div_nonneg (mul_nonneg hp0 ha.le) hBR.le]
  have hy8 : y≤1/7 := by linarith only [hyδ,hδ1]
  have hcontrol : (1/20 ≤ L) ∧
      (‖∑ j ∈ Finset.range H, betaSymmetric b (j+1)/(H.choose (j+1):ℂ)*endpointBetaRow H p (j+1) u‖ ≤ (7/8)*L) := by
    by_cases hp2 : 2≤p
    · have hp' : 0 < (p:ℝ) := by exact_mod_cast (show 0<p by omega)
      have hS : 0 < B/(p:ℝ)*(218/200) := by positivity
      have hrad : ‖u‖/(B/(p:ℝ)*(218/200))+δ ≤ 1 := by
        have he : ‖u‖/(B/(p:ℝ)*(218/200))=(p:ℝ)*‖u‖/(B*(218/200)) := by field_simp
        rw [he]; dsimp [δ]
        linarith only [div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu hp0) hBR.le]
      have hh := endpointBeta_disk_packet400_refined (H:=H) (p:=p) hH0 hsize hp2 (by omega) u
        ((div_le_one hS).mp (by linarith only [hrad,hδ]))
      exact ⟨hh.1,endpointBeta_relative_seven_tail b u hδ (by change y≤δ/7; linarith only [hyδ]) (hh.2.2 δ hδ hrad)⟩
    · have hsmall : 1/2 ≤ L := endpointBeta_small_leading (by omega) u hhalf
      have hr (j : ℕ) (hj : j+1≤H) : ‖endpointBetaRow H p (j+1) u‖ ≤ 2*((p:ℝ)+1)^j := by
        rcases (show p=0 ∨ p=1 by omega) with rfl|rfl
        · norm_num [endpointBetaRow,Finset.sum_range_succ,betaRadialCoeff_rising _ _ _ _ hj]
        · have he : endpointBetaRow H 1 (j+1) u = 1-((j:ℂ)+2)*u/((H:ℂ)+2) := by
            norm_num [endpointBetaRow,Finset.sum_range_succ,betaRadialCoeff_rising _ _ _ _ hj,Nat.ascFactorial]; ring
          rw [he]
          have h := norm_sub_le (1:ℂ) (((j:ℂ)+2)*u/((H:ℂ)+2))
          rw [norm_one,norm_div,norm_mul,show ‖(H:ℂ)+2‖=(H:ℝ)+2 by simpa using Complex.norm_natCast (H+2),
            show ‖(j:ℂ)+2‖=(j:ℝ)+2 by simpa using Complex.norm_natCast (j+2),mul_div_assoc] at h
          have hratio : ‖u‖/((H:ℝ)+2) ≤ 1/2 := (div_le_iff₀ hB).mpr (by linarith only [hhalf])
          have hlin (k : ℕ) : (k:ℝ)+2 ≤ 2*(2:ℝ)^k := by
            induction k with
            | zero => norm_num
            | succ k ih => rw [pow_succ]; push_cast; linarith [one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=k)]
          norm_num
          simp only [mul_div_assoc] at h ⊢
          nlinarith only [h,hlin j,mul_le_mul_of_nonneg_left hratio (show (0:ℝ)≤j+2 by positivity),
            one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=j)]
      have hx : y*((p:ℝ)+1) ≤ 1/3 := by
        have hp1 : (p:ℝ)≤1 := by exact_mod_cast (show p≤1 by omega)
        linarith only [hy8,mul_le_mul_of_nonneg_right hp1 hy]
      have ht := third_tail b (by norm_num : (0:ℝ)≤2) hr hx
      change _ ≤ (3/2)*2*y at ht
      exact ⟨(by norm_num : (1:ℝ)/20≤1/2).trans hsmall,ht.trans (by linarith only [hy8,hsmall])⟩
  rw [Finset.sum_range_succ',show betaSymmetric b 0/(H.choose 0:ℂ)=1 by simp [betaSymmetric],one_mul] at habs
  let tail := ∑ j ∈ Finset.range H,
    betaSymmetric b (j+1)/(H.choose (j+1):ℂ)*endpointBetaRow H p (j+1) u
  change ‖tail+endpointBetaRow H p 0 u‖≤_ at habs
  have htail : ‖tail‖ ≤ (7/8)*L := hcontrol.2
  have hdiff := norm_sub_le (tail+endpointBetaRow H p 0 u) tail
  rw [add_sub_cancel_left] at hdiff
  have hh : L ≤ 1/1000+(7/8)*L := hdiff.trans (add_le_add habs htail)
  linarith only [hh,hcontrol.1]


end Borcea.LowRatioDisk