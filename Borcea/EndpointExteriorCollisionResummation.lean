import Borcea.EndpointExteriorCollisionDiscrepancy
import Mathlib.Analysis.SpecificLimits.Normed

namespace Borcea

/-- Binomial shifts of the principal beta row, including orders above the number
of small critical points. These extra shifts enter the power series at the mean. -/
noncomputable def collisionRow (H p l : ℕ) (u : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (p+1),
    (betaRadialCoeff H p 0 j:ℂ)*(-u)^j*((l+j).choose j:ℂ)

theorem collisionRow_eq {H p l : ℕ} (hl : l≤H) (u : ℂ) :
    collisionRow H p l u = endpointBetaRow H p l u := by
  apply Finset.sum_congr rfl
  intro j _
  rw [betaRadialCoeff_rising _ _ _ _ (Nat.zero_le H),betaRadialCoeff_rising _ _ _ _ hl]
  simp [Nat.ascFactorial_eq_factorial_mul_choose]
  ring

/-- The with-replacement beta series is evaluation of the principal row at a
fractionally shifted argument, with a single geometric prefactor. -/
theorem collisionRow_hasSum (H p : ℕ) (u v : ℂ) (hv : ‖v‖<1) :
    HasSum (fun l : ℕ => v^l*collisionRow H p l u)
      (endpointBetaRow H p 0 (u/(1-v))/(1-v)) := by
  let c (j : ℕ) := (betaRadialCoeff H p 0 j:ℂ)*(-u)^j
  have hs (j : ℕ) := (hasSum_choose_mul_geometric_of_norm_lt_one j hv).mul_left (c j)
  have h := hasSum_sum (s:=Finset.range (p+1)) (fun j _ => hs j)
  convert! h using 1
  · funext l
    rw [collisionRow,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [c]
    ring
  · unfold endpointBetaRow
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [c]
    rw [←neg_div,div_pow,pow_succ]
    simp only [div_eq_mul_inv,mul_inv_rev,one_mul]
    ring

private theorem collisionMean_zero_of_lt {H : ℕ} (b : Fin H → ℂ) {l : ℕ} (hl : H<l) :
    collisionMean b l=0 := by simp [collisionMean,Nat.choose_eq_zero_of_lt hl]

/-- A uniform discrepancy bound at every order, including the tail past H
where the finite elementary symmetric means vanish. -/
theorem collision_power_bound_all {H : ℕ} (hH : 0<H) (b : Fin H → ℂ) (k : ℕ)
    {A : ℝ} (hA : 0≤A) (hb : ∀ i, ‖b i‖≤A) :
    let v := (∑ i,b i)/(H:ℂ)
    let x := (∑ i,‖b i‖)/(H:ℝ)
    ‖collisionMean b (k+2)-v^(k+2)‖ ≤
      (x*(x+A)/(H:ℝ))*(((k:ℝ)+1)*((k:ℝ)+2)/2)*x^k := by
  let v := (∑ i,b i)/(H:ℂ)
  let x := (∑ i,‖b i‖)/(H:ℝ)
  change ‖collisionMean b (k+2)-v^(k+2)‖ ≤ _
  change ‖collisionMean b (k+2)-v^(k+2)‖ ≤ x*(x+A)/H*(((k:ℝ)+1)*((k:ℝ)+2)/2)*x^k
  by_cases hk : k+2≤H
  · have h := collision_power_bound b (k+1) hk hA hb
    change _ ≤ ((k+1:ℕ):ℝ)*(((k+1:ℕ):ℝ)+1)/2*(x+A)/H*x^(k+1) at h
    apply h.trans_eq
    push_cast
    ring
  have hHr : 0<(H:ℝ) := by exact_mod_cast hH
  have hx : 0≤x := by dsimp [x]; positivity
  have hv : ‖v‖≤x := by
    dsimp [v,x]; rw [norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_sum_le _ _) hHr.le
  have hkH : (H:ℝ)≤(k:ℝ)+1 := by exact_mod_cast (show H≤k+1 by omega)
  have hpair : (H:ℝ) ≤ ((k:ℝ)+1)*((k:ℝ)+2)/2 := by
    nlinarith only [hkH,sq_nonneg (k:ℝ),Nat.cast_nonneg (α:=ℝ) k]
  rw [collisionMean_zero_of_lt b (by omega),zero_sub,norm_neg,norm_pow]
  apply (pow_le_pow_left₀ (norm_nonneg _) hv _).trans
  have hpair' : 1≤(((k:ℝ)+1)*((k:ℝ)+2)/2)/(H:ℝ) := (one_le_div hHr).mpr hpair
  calc
    x^(k+2) = x*x*x^k := by ring
    _ ≤ x*(x+A)*x^k := by gcongr; linarith
    _ ≤ (x*(x+A)*x^k)*((((k:ℝ)+1)*((k:ℝ)+2)/2)/(H:ℝ)) :=
      le_mul_of_one_le_right (by positivity) hpair'
    _ = _ := by ring

/-- Collision resummation for the physical beta primitive. Any summable
majorant for the twice-differentiated row series gives an error bound against
the explicitly resummed principal row. -/
theorem endpointBeta_collision_resummation {H p : ℕ} (hH : 0<H) (b : Fin H → ℂ)
    (u : ℂ) {A : ℝ} (hA : 0≤A) (hb : ∀ i, ‖b i‖≤A) :
    let v := (∑ i,b i)/(H:ℂ)
    let x := (∑ i,‖b i‖)/(H:ℝ)
    ∀ {g : ℕ → ℝ} {E : ℝ}, x<1 → HasSum g E →
      (∀ k : ℕ, ((k:ℝ)+1)*((k:ℝ)+2)/2*x^k*‖collisionRow H p (k+2) u‖ ≤ g k) →
      ‖(∑ l ∈ Finset.range (H+1), betaSymmetric b l/(H.choose l:ℂ)*endpointBetaRow H p l u) -
        endpointBetaRow H p 0 (u/(1-v))/(1-v)‖ ≤ x*(x+A)/H*E := by
  intro v x g E hx1 hg hmajor
  have hx : 0≤x := by dsimp [x]; positivity
  have hv : ‖v‖≤x := by
    dsimp [v,x]; rw [norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)
  let R (l : ℕ) := collisionRow H p l u
  let d := collisionMean b
  let I := ∑ l ∈ Finset.range (H+1), betaSymmetric b l/(H.choose l:ℂ)*endpointBetaRow H p l u
  let F := endpointBetaRow H p 0 (u/(1-v))/(1-v)
  have hI : HasSum (fun l => d l*R l) I := by
    have he : I = ∑ l ∈ Finset.range (H+1),d l*R l := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [show R l=endpointBetaRow H p l u from collisionRow_eq (by simpa using hl) u]
      rfl
    rw [he]
    apply hasSum_sum_of_ne_finset_zero
    intro l hl
    rw [show d l=0 from collisionMean_zero_of_lt b (by simpa using hl),zero_mul]
  have hF : HasSum (fun l => v^l*R l) F := collisionRow_hasSum H p u v (hv.trans_lt hx1)
  have h0 : d 0=1 := by simp [d,collisionMean,betaSymmetric]
  have h1 : d 1=v := by simp [d,collisionMean,betaSymmetric,v,Finset.powersetCard_one]
  have hdiff : HasSum (fun k : ℕ => d (k+2)*R (k+2)-v^(k+2)*R (k+2)) (I-F) := by
    simpa [Finset.sum_range_succ,h0,h1] using ((hasSum_nat_add_iff' 2).mpr (hI.sub hF))
  have hscale : 0≤x*(x+A)/(H:ℝ) := by positivity
  apply hdiff.norm_le_of_bounded (hg.mul_left (x*(x+A)/(H:ℝ)))
  intro k
  rw [←sub_mul,norm_mul]
  apply (mul_le_mul_of_nonneg_right (collision_power_bound_all hH b k hA hb) (norm_nonneg (R (k+2)))).trans
  dsimp only [R]
  change x*(x+A)/H*(((k:ℝ)+1)*((k:ℝ)+2)/2)*x^k*_ ≤ _
  calc
    _ = (x*(x+A)/H)*(((k:ℝ)+1)*((k:ℝ)+2)/2*x^k*‖collisionRow H p (k+2) u‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hmajor k) hscale

end Borcea
