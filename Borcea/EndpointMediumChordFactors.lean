import Borcea.EndpointMarkedChordDeleted

namespace Borcea
open BorceaVariance

private theorem medium_deleted_gaussian {m : ℕ} (q : Fin m → ℂ) (k : Fin m) (u : ℝ) :
    ‖∏ j ∈ Finset.univ.erase k, (1-(u:ℂ)*q j)‖ ≤
      (33/20)*Real.exp (-u*(∑ j,(q j).re)+u^2*(∑ j,‖q j‖^2)/2) := by
  let e (j : Fin m) := -u*(q j).re+(u^2/2)*‖q j‖^2
  have square (j : Fin m) : ‖1-(u:ℂ)*q j‖^2 = 1+2*e j := by
    simp only [e,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
      Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im]
    ring
  have factor (j : Fin m) : ‖1-(u:ℂ)*q j‖ ≤ Real.exp (e j) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
    rw [square,←Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    simpa only [add_comm] using Real.add_one_le_exp (2*e j)
  have lower : -(1/2)≤e k := by linarith only [square k,sq_nonneg ‖1-(u:ℂ)*q k‖]
  have total : (∑ j,e j) = -u*(∑ j,(q j).re)+u^2*(∑ j,‖q j‖^2)/2 := by
    simp only [e,Finset.sum_add_distrib,←Finset.mul_sum]; ring
  have erase := Finset.sum_erase_add Finset.univ e (Finset.mem_univ k)
  have upper : (∑ j ∈ Finset.univ.erase k,e j) ≤
      -u*(∑ j,(q j).re)+u^2*(∑ j,‖q j‖^2)/2+1/2 := by linarith only [erase,total,lower]
  have half : Real.exp (1/2:ℝ) ≤ 33/20 := by
    apply (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).mp
    rw [←Real.exp_nat_mul]
    norm_num
    linarith only [Real.exp_one_lt_d9]
  rw [norm_prod]
  apply (Finset.prod_le_prod (fun j _ => norm_nonneg _) (fun j _ => factor j)).trans
  rw [←Real.exp_sum]
  apply (Real.exp_le_exp.mpr upper).trans
  rw [Real.exp_add, mul_comm (33/20:ℝ)]
  exact mul_le_mul_of_nonneg_left half (Real.exp_pos _).le

/-- Two independent upper bounds on the weighted sum of deleted products.
The second keeps the full deficit obtained by interpolating to the endpoint. -/
theorem medium_chord_factors {m : ℕ} (q : Fin m → ℂ) (hq : ∀ j, ‖q j‖ ≤ 1)
    {a t ρ : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hρ : 0 ≤ ρ)
    (endBudget : (∑ j, ‖1-(a:ℂ)*q j‖) ≤ m)
    (ratio : (∑ j,(q j).re) = ρ*a*(∑ j,‖q j‖^2)) :
    let u := a*t
    let W := ∑ j, ‖q j‖^2
    let R := ∑ j, (q j).re
    directMajorant q u 1 ≤ W*((33/20)*Real.exp (-u*R+u^2*W/2)) ∧
    directMajorant q u 1 ≤ W*((9/2)*Real.exp (-(1/2-ρ)*u^2*W/(1+u)-u*R*(1-t)/(1+u)^2)) := by
  intro u W R
  have hu : 0≤u := mul_nonneg ha ht
  have h1 : 0<1+u := by linarith only [hu]
  let δ := u*(1-t)*R/(1+u)
  have budget := marked_chord_factor_budget q hq ha ht ht1 endBudget
  change u*(1-t)*R ≤ (1+u)*((m:ℝ)-∑ j,‖1-(u:ℂ)*q j‖) at budget
  have hh := (div_le_iff₀ h1).mpr (budget.trans_eq (mul_comm _ _))
  change δ≤(m:ℝ)-∑ j,‖1-(u:ℂ)*q j‖ at hh
  let E := -(1/2-ρ)*u^2*W/(1+u)-u*R*(1-t)/(1+u)^2
  have exponent : -(u^2*W-2*u*R)/(2*(1+u))-(1+2/(2*(1+u)))*δ = E := by
    change R=ρ*a*W at ratio
    dsimp only [E,δ]
    rw [ratio]
    field_simp [h1.ne']
    dsimp only [u]
    ring
  have e45 : Real.exp (3/2:ℝ) ≤ 9/2 := by
    apply (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).mp
    rw [←Real.exp_nat_mul]
    norm_num
    have e := pow_le_pow_left₀ (Real.exp_pos 1).le
      (by linarith only [Real.exp_one_lt_d9] : Real.exp 1≤68/25) 3
    rw [←Real.exp_nat_mul] at e
    norm_num at e; linarith only [e]
  have chord (k : Fin m) : ‖∏ j ∈ Finset.univ.erase k,(1-(u:ℂ)*q j)‖ ≤ (9/2)*Real.exp E := by
    have edge := erased_segment_deficit_sharp q k hq hu (δ:=δ) (by linarith only [hh])
    change _ ≤ Real.exp ((-(u^2*W-2*u*R)/(2*(1+u))-(1+2/(2*(1+u)))*δ)+3/2) at edge
    rw [exponent,Real.exp_add] at edge
    exact edge.trans ((mul_le_mul_of_nonneg_left e45 (Real.exp_pos E).le).trans_eq (mul_comm _ _))
  have sum {C : ℝ} (bound : ∀ k : Fin m, ‖∏ j ∈ Finset.univ.erase k,(1-(u:ℂ)*q j)‖ ≤ C) :
      directMajorant q u 1 ≤ W*C := by
    unfold directMajorant
    simp only [Complex.ofReal_one,mul_one]
    have hs := Finset.sum_le_sum (s:=Finset.univ) fun k _ =>
      mul_le_mul_of_nonneg_left (bound k) (sq_nonneg ‖q k‖)
    rw [←Finset.sum_mul] at hs
    simpa only [norm_prod,W] using hs
  exact ⟨sum (fun k => medium_deleted_gaussian q k u),sum chord⟩

end Borcea

#print axioms Borcea.medium_chord_factors
