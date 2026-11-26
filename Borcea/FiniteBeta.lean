import Borcea.BetaCoefficients
import Borcea.BetaWeights
import Borcea.DiskPolarization

/-! Exact finite-beta rows in the signed radial comparison. Here the small
displacements are b, the large reciprocal variables have been replaced by
one number u, and the primitive is normalized by H+1, as in low_order_beta.tex. -/

namespace Borcea

open Polynomial

noncomputable def betaSymmetric {H : ℕ} (b : Fin H → ℂ) (l : ℕ) : ℂ :=
  ∑ s ∈ Finset.univ.powersetCard l, ∏ j ∈ s, b j

def betaRadialCoeff (H p l j : ℕ) : ℚ :=
  ((H:ℚ)+1)*(p.choose j:ℚ)*(H.choose l:ℚ)/
    (((H+j+1:ℕ):ℚ)*((H+j).choose (l+j):ℚ))

set_option backward.isDefEq.respectTransparency false in
private theorem small_beta_expansion {H : ℕ} (b : Fin H → ℂ) (t : ℂ) :
    ∏ j, (1-t+t*b j) =
      ∑ l ∈ Finset.range (H+1), betaSymmetric b l * t^l*(1-t)^(H-l) := by
  classical
  simp_rw [add_comm (1-t) (_*_)]
  rw [Finset.prod_add,Finset.powerset_card_disjiUnion,Finset.sum_disjiUnion]
  simp only [Finset.card_univ,Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro l hl
  simp only [betaSymmetric,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  have hc := Finset.mem_powersetCard.mp hs
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_const,
    Finset.card_sdiff_of_subset (Finset.subset_univ s),Finset.card_univ,Fintype.card_fin,hc.2]
  ring

private theorem signed_beta_weight (H l j : ℕ) (hl : l ≤ H) :
    (∫ t : ℝ in 0..1, (t:ℂ)^(l+j)*(1-(t:ℂ))^(H-l)) =
      1/(((H+j+1:ℕ):ℂ)*((H+j).choose (l+j):ℂ)) := by
  have hw := primitive_beta_weights (l+j) (H-l) (0:ℂ)
  simp only [mul_zero,add_zero,show l+j+(H-l)=H+j by omega] at hw
  have hzero :
      (∑ k ∈ Finset.range (H-l+1), (((l+j+k).choose k:ℕ):ℂ)*(0:ℂ)^k) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [hzero] at hw
  have hd : (((H+j+1:ℕ):ℂ)*((H+j).choose (l+j):ℂ)) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero (H+j))
      (by exact_mod_cast (Nat.choose_pos (show l+j ≤ H+j by omega)).ne')
  apply (eq_div_iff hd).mpr
  rw [mul_comm]; exact hw

/-- The normalized beta polynomial, before any enclosure or truncation. Each
coefficient of the unknown small-factor tuple is its symmetric mean. -/
theorem finite_beta_expansion {H p : ℕ} (b : Fin H → ℂ) (u : ℂ) :
    ((H:ℂ)+1)*(∫ t : ℝ in 0..1,
      (∏ i, (1-(t:ℂ)+(t:ℂ)*b i))*(1-(t:ℂ)*u)^p) =
      ∑ l ∈ Finset.range (H+1), (betaSymmetric b l/(H.choose l:ℂ))*
        ∑ j ∈ Finset.range (p+1), (betaRadialCoeff H p l j : ℂ)*(-u)^j := by
  let A (l j : ℕ) := betaSymmetric b l*((p.choose j:ℂ)*(-u)^j)
  let M (l j : ℕ) (t : ℝ) := (t:ℂ)^(l+j)*(1-(t:ℂ))^(H-l)
  have hlarge (t : ℂ) : (1-t*u)^p =
      ∑ j ∈ Finset.range (p+1), ((p.choose j:ℂ)*(-u)^j)*t^j := by
    rw [show 1-t*u=t*(-u)+1 by ring,add_pow]
    apply Finset.sum_congr rfl
    intro j _
    simp only [one_pow,mul_one,mul_pow]
    ring
  have hi (t : ℝ) : (∏ j, (1-(t:ℂ)+(t:ℂ)*b j))*(1-(t:ℂ)*u)^p =
      ∑ l ∈ Finset.range (H+1), ∑ j ∈ Finset.range (p+1), A l j*M l j t := by
    rw [small_beta_expansion,hlarge,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [A,M,pow_add]
    ring
  have hcont (l j : ℕ) : Continuous (fun t : ℝ => A l j*M l j t) := by dsimp only [M]; fun_prop
  simp_rw [hi]
  rw [intervalIntegral.integral_finsetSum (fun l _ =>
    (continuous_finsetSum _ (fun j _ => hcont l j)).intervalIntegrable _ _),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have hl' : l ≤ H := by simpa using hl
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hcont l j).intervalIntegrable _ _),
    Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_const_mul]
  simp only [M,signed_beta_weight H l j hl',A,betaRadialCoeff]
  push_cast
  have hchoose : (H.choose l:ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hl').ne'
  field_simp

/-- Combine disk polarization with the beta expansion without replacing any
physical small factors by independent coefficients at this stage. -/
theorem finite_beta_collapse {H p : ℕ} (b : Fin H → ℂ) (v : Fin p → ℂ)
    {R : ℝ} (hR : 0 ≤ R) (hv : ∀ j, ‖v j‖ ≤ R) :
    ∃ u : ℂ, ‖u‖ ≤ R ∧
      ((H:ℂ)+1)*(∫ t : ℝ in 0..1, (∏ i, (1-(t:ℂ)+(t:ℂ)*b i))*
        ∏ j, (1-(t:ℂ)*v j)) =
      ∑ l ∈ Finset.range (H+1), (betaSymmetric b l/(H.choose l:ℂ))*
        ∑ j ∈ Finset.range (p+1), (betaRadialCoeff H p l j:ℂ)*(-u)^j := by
  let W : ℂ[X] := ∏ i, (1-X+X*C (b i))
  obtain ⟨u,hu,h⟩ := disk_integral_product_coincidence W v hR hv
  simp only [W,eval_prod,eval_add,eval_sub,eval_one,eval_X,eval_mul,eval_C] at h
  exact ⟨u,hu,by rw [← h]; exact finite_beta_expansion b u⟩

end Borcea
