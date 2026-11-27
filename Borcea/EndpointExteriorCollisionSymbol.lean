import Borcea.EndpointExteriorCaratheodory
import Borcea.EndpointExteriorCollisionMajorant
import Borcea.EndpointExteriorCollisionResummation

namespace Borcea
open Metric Set PowerSeries

noncomputable def collisionSymbol (H p : ℕ) (u γ α t : ℂ) : ℂ :=
  γ*(1-α*t)*(endpointBetaRow H p 0 (u/(1-t))/(1-t))

private theorem symbol_differentiable {H p : ℕ} (u γ α : ℂ) {U : ℝ} (hU : U<1) :
    DifferentiableOn ℂ (collisionSymbol H p u γ α) (closedBall 0 U) := by
  have hd (z : ℂ) (hz : z∈closedBall (0:ℂ) U) : 1-z ≠ 0 := by
    intro h; rw [←sub_eq_zero.mp h] at hz
    have hh : (1:ℝ)≤U := by simpa using hz
    linarith
  have hF : Differentiable ℂ (endpointBetaRow H p 0) := by unfold endpointBetaRow; fun_prop
  have hArg : DifferentiableOn ℂ (fun z : ℂ => u/(1-z)) (closedBall 0 U) :=
    (differentiableOn_const u).div (by fun_prop) hd
  exact (show DifferentiableOn ℂ (fun t : ℂ => γ*(1-α*t)) _ by fun_prop).mul
    ((hF.comp_differentiableOn hArg).div (by fun_prop) hd)

private def diffCoeff (R : ℕ → ℂ) (α : ℂ) : ℕ → ℂ
  | 0 => R 0
  | k+1 => R (k+1)-α*R k

private theorem symbol_series (H p : ℕ) (u γ α t : ℂ) (ht : ‖t‖<1) :
    HasSum (fun k => t^k*(γ*diffCoeff (fun j => collisionRow H p j u) α k))
      (collisionSymbol H p u γ α t) := by
  let R (k : ℕ) := collisionRow H p k u
  let F := endpointBetaRow H p 0 (u/(1-t))/(1-t)
  have h : HasSum (fun k : ℕ => t^k*R k) F := collisionRow_hasSum H p u t ht
  have hh : HasSum (fun k : ℕ => t^(k+1)*R (k+1)) (F-R 0) := by
    simpa only [Finset.sum_range_one,pow_zero,one_mul] using (hasSum_nat_add_iff' 1).mpr h
  have hh' := ((hh.sub (h.mul_left (α*t))).mul_left γ)
  apply (hasSum_nat_add_iff' 1).mp
  convert! hh' using 1
  · funext k
    simp only [diffCoeff,R,pow_succ]; ring
  · simp only [Finset.sum_range_one,diffCoeff,pow_zero,one_mul,collisionSymbol,F,R]; ring

/-- The sharp shifted-row envelope obtained from a positive-real symbol after
removing one linear factor. The parameter B bounds the reciprocal distance
to that factor's pole. -/
theorem collision_symbol_rows {H p : ℕ} {u γ α : ℂ} {U B : ℝ}
    (hU : 0<U) (hU1 : U<1) (hγ : γ≠0) (hB : ‖α‖≤B)
    (hpos : ∀ t∈closedBall (0:ℂ) U, 0≤(collisionSymbol H p u γ α t).re) :
    ∀ k : ℕ, ‖collisionRow H p k u‖ ≤
      ‖endpointBetaRow H p 0 u‖ * coeff k (CollisionMajorant.major (1/U) B) := by
  let R (k : ℕ) := collisionRow H p k u
  have hR0 : R 0=endpointBetaRow H p 0 u := collisionRow_eq (Nat.zero_le H) u
  have hJ0 : collisionSymbol H p u γ α 0 = γ*R 0 := by simp [collisionSymbol,hR0]
  have hγpos : 0<‖γ‖ := norm_pos_iff.mpr hγ
  have hB0 : 0≤B := (norm_nonneg _).trans hB
  have hcoeff (k : ℕ) : ‖R (k+1)-α*R k‖ ≤ 2*(1/U)^(k+1)*‖R 0‖ := by
    have hh := positive_real_series_coeff hU (symbol_differentiable u γ α hU1)
      (fun t ht => hpos t (sphere_subset_closedBall ht)) (fun j => γ*diffCoeff R α j)
      (fun t ht => symbol_series H p u γ α t (ht.trans hU1)) (k:=k+1) (by omega)
    have h0 := Complex.re_le_norm (collisionSymbol H p u γ α 0)
    rw [hJ0,norm_mul] at h0
    change U^(k+1)*‖γ*(R (k+1)-α*R k)‖ ≤ _ at hh
    rw [norm_mul,hJ0] at hh
    have hpow : 0<U^(k+1) := pow_pos hU _
    have hlow : U^(k+1)*‖R (k+1)-α*R k‖ ≤ 2*‖R 0‖ := by
      apply (mul_le_mul_iff_right₀ hγpos).mp
      nlinarith only [hh,h0]
    rw [one_div,inv_pow]
    calc
      _ ≤ (2*‖R 0‖)/U^(k+1) := (le_div_iff₀ hpow).mpr (by linarith only [hlow])
      _ = _ := by ring
  intro k
  change ‖R k‖ ≤ _
  induction k with
  | zero => rw [CollisionMajorant.coeff_zero,mul_one,hR0]
  | succ k ih =>
    have hh := norm_sub_le (R (k+1)-α*R k) (-(α*R k))
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg,norm_mul] at hh
    have hp := mul_le_mul hB ih (norm_nonneg (R k)) hB0
    rw [CollisionMajorant.coeff_succ]
    rw [hR0] at hcoeff
    nlinarith only [hh,hp,hcoeff k]

/-- The archive's absolute and collision lower bounds for the same physical
finite beta primitive. Here a and b are the inverse radii U⁻¹ and V⁻¹. -/
theorem collision_symbol_lower {H p : ℕ} (hH : 0<H) (d : Fin H → ℂ)
    {u γ α : ℂ} {U B A : ℝ} (hU : 0<U) (hU1 : U<1) (hγ : γ≠0) (hB : ‖α‖≤B)
    (hJ0 : 0<(collisionSymbol H p u γ α 0).re)
    (hpos : ∀ t∈closedBall (0:ℂ) U, 0≤(collisionSymbol H p u γ α t).re)
    (hA : 0≤A) (hd : ∀ i, ‖d i‖≤A) :
    let x := (∑ i,‖d i‖)/(H:ℝ)
    let a := 1/U
    let b := B
    let e := a*x
    let g := b*x
    let L := ‖endpointBetaRow H p 0 u‖
    let G := (2/(1-e)-1)/(1-g)
    let Q := 2*a^2/((1-e)^3*(1-g)) + 2*a*b/((1-e)^2*(1-g)^2) +
      (2/(1-e)-1)*b^2/(1-g)^3
    let I := ∑ l ∈ Finset.range (H+1), betaSymmetric d l/(H.choose l:ℂ)*endpointBetaRow H p l u
    x<U → g<1 →
      L*(2-G) ≤ ‖I‖ ∧ L*((1-e)/((1+e)*(1+g))-(x*(x+A)/H)*Q) ≤ ‖I‖ := by
  intro x a b e g L G Q I hxU hg1
  let v := (∑ i,d i)/(H:ℂ)
  let F := endpointBetaRow H p 0 (u/(1-v))/(1-v)
  let R k := collisionRow H p k u
  let M (k : ℕ) := coeff k (CollisionMajorant.major a b)
  have hx : 0≤x := by dsimp [x]; positivity
  have hB0 : 0≤b := (norm_nonneg _).trans hB
  have ha0 : 0≤a := by dsimp [a]; positivity
  have he0 : 0≤e := mul_nonneg ha0 hx
  have hg0 : 0≤g := mul_nonneg hB0 hx
  have heq : e=x/U := by dsimp [e,a]; ring
  have he1 : e<1 := heq ▸ (div_lt_one hU).mpr hxU
  have hL : 0≤L := norm_nonneg _
  have hM (k : ℕ) : 0≤M k := by
    induction k with
    | zero => simp [M]
    | succ k ih =>
      change 0≤coeff (k+1) _
      rw [CollisionMajorant.coeff_succ]
      exact add_nonneg (mul_nonneg hB0 ih) (by positivity)
  have hrow (k : ℕ) : ‖R k‖≤L*M k := collision_symbol_rows hU hU1 hγ hB hpos k
  obtain ⟨hG,hQ⟩ := CollisionMajorant.sums he0 hg0 he1 hg1
  change HasSum (fun k => M k*x^k) G at hG
  change HasSum (fun k : ℕ => ((k:ℝ)+1)*((k:ℝ)+2)/2*x^k*M (k+2)) Q at hQ
  have hI (k : ℕ) (hk : k≤H) : ‖betaSymmetric d k/(H.choose k:ℂ)‖ ≤ x^k := by
    rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast Nat.choose_pos hk),mul_comm]
    exact beta_coefficient_abs d k
  have hdiff : ‖I-endpointBetaRow H p 0 u‖ ≤ L*(G-1) := by
    have hi : I-endpointBetaRow H p 0 u = ∑ j∈Finset.range H,
        (betaSymmetric d (j+1)/(H.choose (j+1):ℂ))*R (j+1) := by
      dsimp only [I]; rw [Finset.sum_range_succ']
      rw [show betaSymmetric d 0/(H.choose 0:ℂ)=1 by simp [betaSymmetric],one_mul,add_sub_cancel_right]
      apply Finset.sum_congr rfl; intro j hj
      rw [show R (j+1)=endpointBetaRow H p (j+1) u from collisionRow_eq (by simpa using hj) u]
    rw [hi]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ j∈Finset.range H,L*(M (j+1)*x^(j+1)) := by
        apply Finset.sum_le_sum; intro j hj
        rw [norm_mul]
        apply (mul_le_mul (hI (j+1) (by simpa using hj)) (hrow (j+1)) (norm_nonneg _) (pow_nonneg hx _)).trans_eq
        ring
      _ ≤ _ := by
        rw [←Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ hL
        have hh := hG.tsum_eq ▸ hG.summable.sum_le_tsum (Finset.range (H+1)) (fun j _ => mul_nonneg (hM j) (pow_nonneg hx j))
        rw [Finset.sum_range_succ',show M 0=1 from CollisionMajorant.coeff_zero _ _,pow_zero,one_mul] at hh
        linarith only [hh]
  have hv : ‖v‖≤x := by
    dsimp [v,x]; rw [norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)
  constructor
  · have hh := norm_sub_le I (I-endpointBetaRow H p 0 u)
    rw [sub_sub_cancel] at hh
    change L≤_ at hh
    nlinarith only [hh,hdiff]
  have herror := endpointBeta_collision_resummation hH d u hA hd (hxU.trans hU1)
    (hQ.mul_left L) (fun k => by
      change ((k:ℝ)+1)*((k:ℝ)+2)/2*x^k*‖R (k+2)‖ ≤ _
      apply (mul_le_mul_of_nonneg_left (hrow (k+2)) (by positivity)).trans_eq
      ring)
  change ‖I-F‖≤x*(x+A)/H*(L*Q) at herror
  have hj := positive_real_disk_lower hU ((symbol_differentiable u γ α hU1).mono ball_subset_closedBall)
    hJ0 (fun t ht => hpos t (ball_subset_closedBall ht)) hv hxU
  have hN : ‖1-α*v‖ ≤ 1+g := by
    have hh := norm_sub_le (1:ℂ) (α*v)
    rw [norm_one,norm_mul] at hh
    exact hh.trans (add_le_add le_rfl (mul_le_mul hB hv (norm_nonneg _) hB0))
  simp only [collisionSymbol,mul_zero,sub_zero,div_one,mul_one,norm_mul] at hj
  change (1-x/U)*(‖γ‖*L) ≤ (1+x/U)*(‖γ‖*‖1-α*v‖*‖F‖) at hj
  have hretain : L*((1-e)/((1+e)*(1+g))) ≤ ‖F‖ := by
    rw [mul_div_assoc',div_le_iff₀ (mul_pos (by linarith) (by linarith))]
    apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hγ)).mp
    rw [←heq] at hj
    have hh := mul_le_mul_of_nonneg_right hN (show 0≤(1+e)*‖γ‖*‖F‖ by positivity)
    nlinarith only [hj,hh]
  have hh := norm_sub_le I (I-F)
  rw [sub_sub_cancel] at hh
  nlinarith only [hh,hretain,herror]

end Borcea
