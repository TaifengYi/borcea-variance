import Borcea.NearCircleSmallDegree

/-! The near-uniform estimate of Teng Zhang, with numerical constants for m ≤ 22.
The split into the quadratic term and the higher-order tail follows the pinned
NearGeometry, NearQuadratic and NearTail modules. -/
namespace Borcea.LowDegreeCover.Near23
open Borcea BorceaVariance Polynomial MeasureTheory
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

theorem near_radial_distance_23 {m : ℕ} (hm : 0 < m) (hm12 : m ≤ 22)
    (a : ℝ) (ζ : Fin m → ℂ) (hcenter : ∑ j, ζ j = 0)
    (hfar : ∀ j, 1 < ‖(a:ℂ)-ζ j‖)
    (hr : (99999:ℝ)/100000 ≤ ‖mean (reciprocalFamily a ζ)‖) :
    ‖(a:ℂ)-mean (reciprocalFamily a ζ)‖ ≤
      (21:ℝ)/10*(1-‖mean (reciprocalFamily a ζ)‖) := by
  let q := reciprocalFamily a ζ
  let δ := 1-‖mean q‖
  have hb := near_mean_variance_bounds hm q (secondMoment_reciprocal_lt_one hm a ζ hfar) hr
  have hδ : 0 < δ := hb.1
  have hδmax : δ ≤ 1/100000 := hb.2.1
  have hΔ0 : 0 ≤ 1-secondMoment q := hb.2.2.1
  have hΔ : 1-secondMoment q ≤ 2*δ := hb.2.2.2.1
  have hmR : (m:ℝ) ≤ 22 := by exact_mod_cast hm12
  have hmult : (m:ℝ)*(1-secondMoment q) ≤ 44*δ := by nlinarith only [hmR,hΔ0,hΔ]
  have hsmall : (m:ℝ)*(1-secondMoment q) < 1 := by linarith only [hmult,hδmax]
  have hrad := finite_radial_mean_bound hm a ζ hcenter hfar hsmall
  change ‖(a:ℂ)-mean q‖^2 ≤ (1-secondMoment q)^2/(1-(m:ℝ)*(1-secondMoment q)) at hrad
  have hden : 0 < 1-(m:ℝ)*(1-secondMoment q) := by linarith only [hsmall]
  have hden99 : (99:ℝ)/100 ≤ 1-(m:ℝ)*(1-secondMoment q) := by
    linarith only [hmult,hδmax]
  have hsq := (le_div_iff₀ hden).mp hrad
  have hscale := mul_le_mul_of_nonneg_left hden99 (sq_nonneg ‖(a:ℂ)-mean q‖)
  have hΔsq : (1-secondMoment q)^2 ≤ (2*δ)^2 := pow_le_pow_left₀ hΔ0 hΔ 2
  have hgoal : ‖(a:ℂ)-mean q‖^2 ≤ ((21:ℝ)/10*δ)^2 := by
    nlinarith only [hsq,hscale,hΔsq,sq_nonneg δ]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hgoal

theorem near_kernel_one_bounds_23 {m : ℕ} (hm : 3 ≤ m) (hm12 : m ≤ 22) :
    (1:ℝ)/231 ≤ 2/((m:ℝ)*((m:ℝ)-1)) ∧
      2/((m:ℝ)*((m:ℝ)-1)) ≤ 1/3 := by
  have hmR : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hm12R : (m:ℝ) ≤ 22 := by exact_mod_cast hm12
  have hm1 : 0 < (m:ℝ)-1 := by linarith
  have hd : 0 < (m:ℝ)*((m:ℝ)-1) := by positivity
  constructor
  · apply (le_div_iff₀ hd).mpr
    nlinarith
  · apply (div_le_iff₀ hd).mpr
    nlinarith

theorem near_kernel_phase_bound_23 {m : ℕ} (hm : 3 ≤ m) (hm12 : m ≤ 22)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/1000000) {u z : ℂ}
    (hu : ‖u‖ = 1) (hphase : ‖u-1‖ ≤ 5*δ) (hz : ‖(1:ℂ)-z‖ ≤ 12*δ) :
    ‖u^2*quadraticKernel m z-((2/((m:ℝ)*((m:ℝ)-1)):ℝ):ℂ)‖ ≤ 1480*δ := by
  have hmR : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hm12R : (m:ℝ) ≤ 22 := by exact_mod_cast hm12
  have hK := quadraticKernel_near_one m hz (show 12*δ ≤ 1 by linarith)
  have hc : ((m:ℝ)+1)*(12*δ)*(1/3+((m-2:ℕ):ℝ)/4) ≤ 1472*δ := by
    have h1 : (m:ℝ)+1 ≤ 23 := by linarith
    have h2 : 1/3+((m-2:ℕ):ℝ)/4 ≤ (16:ℝ)/3 := by
      rw [Nat.cast_sub (by omega : 2 ≤ m),Nat.cast_ofNat]
      linarith
    have h0 : 0 ≤ 1/3+((m-2:ℕ):ℝ)/4 := by positivity
    have hmul := mul_le_mul h1 h2 h0 (by norm_num : (0:ℝ) ≤ 23)
    have hh := mul_le_mul_of_nonneg_right hmul hδ
    nlinarith only [hh]
  have hKK : ‖quadraticKernel m z-quadraticKernel m 1‖ ≤ 1472*δ := hK.trans hc
  have hK1 := near_kernel_one_bounds_23 hm hm12
  have hm1 : 0 < (m:ℝ)-1 := by linarith
  have hK0 : 0 ≤ 2/((m:ℝ)*((m:ℝ)-1)) := by positivity
  have hnormK1 : ‖quadraticKernel m 1‖ ≤ (1:ℝ)/3 := by
    rw [quadraticKernel_one (by omega),Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hK0]
    exact hK1.2
  have hpow : ‖u^2-1‖ ≤ 10*δ := by
    have h := complex_pow_difference_bound u 1 hu.le (by simp) 2
    norm_num at h
    linarith only [h,hphase]
  have hprod := mul_le_mul hpow hnormK1 (norm_nonneg _) (by positivity : 0 ≤ 10*δ)
  have htri := norm_add_le (u^2*(quadraticKernel m z-quadraticKernel m 1))
    ((u^2-1)*quadraticKernel m 1)
  have he : u^2*(quadraticKernel m z-quadraticKernel m 1)+(u^2-1)*quadraticKernel m 1 =
      u^2*quadraticKernel m z-quadraticKernel m 1 := by ring
  rw [he,norm_mul,norm_mul,norm_pow,hu,one_pow,one_mul] at htri
  rw [← quadraticKernel_one (by omega : 2 ≤ m)]
  nlinarith only [htri,hprod,hKK,hδ]

theorem near_quadratic_lower_23 {m : ℕ} (hm : 3 ≤ m) (hm12 : m ≤ 22)
    (q : Fin m → ℂ) (hμ : mean q ≠ 0) (hunit : ∀ j, ‖q j‖ ≤ 1)
    {a δ : ℝ} (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/1000000)
    (hδeq : δ = 1-‖mean q‖)
    (hphase : ‖meanPhase q-1‖ ≤ 5*δ)
    (hz : ‖(1:ℂ)-(a:ℂ)*mean q‖ ≤ 12*δ) :
    -2*δ^2 ≤ (elementarySymmetric (fun j => q j-mean q) 2 *
      quadraticKernel m ((a:ℂ)*mean q)).re := by
  let e := elementarySymmetric (fun j => rotateToMean q j-(‖mean q‖:ℂ)) 2
  let K : ℝ := 2/((m:ℝ)*((m:ℝ)-1))
  let W := realCoordinateVariance (rotateToMean q) ‖mean q‖
  let v := centeredVariance q
  have hm0 : 0 < m := by omega
  have hmR : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : 0 < (m:ℝ)-1 := by linarith
  have hKbounds := near_kernel_one_bounds_23 hm hm12
  have hKpos : 0 < K := by dsimp [K]; positivity
  have hKid : K*(m:ℝ)*((m:ℝ)-1) = 2 := by
    dsimp [K]
    field_simp
  have hnear := near_kernel_phase_bound_23 hm hm12 hδ hδmax (meanPhase_norm q hμ) hphase hz
  have hpert := real_product_perturbation_lower e
    ((meanPhase q)^2*quadraticKernel m ((a:ℂ)*mean q)) hnear
  have hre : e.re = (m:ℝ)/2*v-(m:ℝ)*W := rotated_quadratic_real hm0 q hμ
  have henorm : ‖e‖ ≤ (m:ℝ)/2*v := rotated_quadratic_norm hm0 q hμ
  have hW : W ≤ ((m:ℝ)-1)*δ^2 := by
    have h := (rotated_real_variance_bound hm0 q hμ hunit (fun j => sq_nonneg ‖q j‖)).2
    rw [← hδeq] at h
    exact h.trans (min_le_left _ _)
  have hWscaled := mul_le_mul_of_nonneg_left hW
    (show 0 ≤ K*(m:ℝ) by positivity)
  have hWfinal : K*(m:ℝ)*W ≤ 2*δ^2 := by
    calc
      _ ≤ K*(m:ℝ)*(((m:ℝ)-1)*δ^2) := hWscaled
      _ = 2*δ^2 := by rw [← mul_assoc,hKid]
  have herr := mul_le_mul_of_nonneg_right henorm (show 0 ≤ 1480*δ by positivity)
  have hcoef : 0 ≤ K-1480*δ := by
    change (1:ℝ)/231 ≤ K ∧ K ≤ 1/3 at hKbounds
    linarith only [hKbounds.1,hδmax]
  have hv : 0 ≤ v := centeredVariance_nonneg hm0 q
  have hpos := mul_nonneg hcoef (show 0 ≤ (m:ℝ)/2*v by positivity)
  change K*e.re-‖e‖*(1480*δ) ≤ _ at hpert
  rw [hre] at hpert
  have he : e*((meanPhase q)^2*quadraticKernel m ((a:ℂ)*mean q)) =
      elementarySymmetric (fun j => q j-mean q) 2*quadraticKernel m ((a:ℂ)*mean q) := by
    rw [elementarySymmetric_meanPhase q hμ]
    dsimp [e]
    ring
  rw [he] at hpert
  nlinarith only [hpert,hWfinal,herr,hpos]

private theorem power_sum {m k : ℕ} (hm : 3 ≤ m) (hm22 : m ≤ 22)
    (hk : 3 ≤ k) (hkm : k ≤ m) {δ : ℝ} (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/100000) :
    integralPowerSum k (m-k) (12*δ) < 2 := by
  have hmono := integralPowerSum_mono k (m-k) (by positivity : 0 ≤ 12*δ)
    (show 12*δ ≤ (3:ℝ)/25000 by linarith)
  have all : ∀ i j : Fin 23, (∑ h ∈ Finset.range (i.val-j.val+1),
      (((j.val+h).choose j.val:ℕ):ℚ)*((3:ℚ)/25000)^h)<2 := by decide +kernel
  have checked : (∑ h ∈ Finset.range (m-k+1),
      (((k+h).choose k:ℕ):ℚ)*((3:ℚ)/25000)^h)<2 :=
    all ⟨m,by omega⟩ ⟨k,by omega⟩
  apply hmono.trans_lt
  unfold integralPowerSum
  have realBound := (Rat.cast_lt (K:=ℝ)).mpr checked
  push_cast at realBound
  exact realBound

theorem near_geometric_tail_23 {m : ℕ} (hm : 3 ≤ m) (hm12 : m ≤ 22)
    {τ : ℝ} (hτ : 0 ≤ τ) (hτmax : τ ≤ 1/100) :
    4*(∑ k ∈ Finset.Ico 3 (m+1), τ^k) ≤ 5*τ^3 := by
  have hτ1 : τ ≤ 1 := by linarith
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 3 < m+1)]
  have hsum : (∑ k ∈ Finset.Ico 4 (m+1), τ^k) ≤ 19*τ^4 := by
    calc
      _ ≤ ∑ _k ∈ Finset.Ico 4 (m+1), τ^4 := by
        apply Finset.sum_le_sum
        intro k hk
        exact pow_le_pow_of_le_one hτ hτ1 (Finset.mem_Ico.mp hk).1
      _ ≤ 19*τ^4 := by
        simp only [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul]
        have hc : ((m+1-4:ℕ):ℝ) ≤ 19 := by exact_mod_cast (by omega : m+1-4 ≤ 19)
        exact mul_le_mul_of_nonneg_right hc (pow_nonneg hτ 4)
  have hpos := mul_nonneg (pow_nonneg hτ 3) (show 0 ≤ 1-76*τ by linarith)
  nlinarith only [hsum,hpos]

theorem near_coefficient_sum_23 {m : ℕ} (hm : 3 ≤ m) (hm12 : m ≤ 22)
    {a r v δ : ℝ} (ha : 0 ≤ a) (har : a*r ≤ 2) (har0 : 0 ≤ a*r)
    (ha2 : a^2 ≤ 2) (hv : 0 ≤ v) (hvδ : v ≤ 2*δ)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/100000) :
    a*r*(∑ k ∈ Finset.Ico 3 (m+1),
      (a^2*v*((k:ℝ)-1)/((m:ℝ)-1))^((k:ℝ)/2)*
        integralPowerSum k (m-k) (12*δ)) ≤ 40*δ*Real.sqrt δ := by
  let τ := a*Real.sqrt v
  have hτ := near_tau_bounds ha ha2 hv hvδ hδ hδmax
  have hmR : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hden : 0 < (m:ℝ)-1 := by linarith
  have hτsq : τ^2 = a^2*v := by dsimp [τ]; rw [mul_pow,Real.sq_sqrt hv]
  have hsum : (∑ k ∈ Finset.Ico 3 (m+1),
      (a^2*v*((k:ℝ)-1)/((m:ℝ)-1))^((k:ℝ)/2)*
        integralPowerSum k (m-k) (12*δ)) ≤
      2*(∑ k ∈ Finset.Ico 3 (m+1), τ^k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hk3 : 3 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkm : k ≤ m := by have h := (Finset.mem_Ico.mp hk).2; omega
    have hkR : (3:ℝ) ≤ k := by exact_mod_cast hk3
    have hkmR : (k:ℝ) ≤ m := by exact_mod_cast hkm
    have hk1 : 0 ≤ (k:ℝ)-1 := by linarith
    have hb : 0 ≤ a^2*v*((k:ℝ)-1)/((m:ℝ)-1) := by positivity
    have hbτ : a^2*v*((k:ℝ)-1)/((m:ℝ)-1) ≤ τ^2 := by
      rw [hτsq]
      apply (div_le_iff₀ hden).mpr
      have h := mul_nonneg (mul_nonneg (sq_nonneg a) hv) (show 0 ≤ (m:ℝ)-(k:ℝ) by linarith)
      nlinarith only [h]
    have hp := rpow_half_le_of_sq hb hτ.1 hbτ k
    have hS := power_sum hm hm12 hk3 hkm hδ hδmax
    have hS0 := integralPowerSum_nonneg k (m-k) (show 0 ≤ 12*δ by positivity)
    have h := mul_le_mul hp hS.le hS0 (pow_nonneg hτ.1 k)
    nlinarith only [h]
  have hsum0 : 0 ≤ ∑ k ∈ Finset.Ico 3 (m+1), τ^k :=
    Finset.sum_nonneg fun k _ => pow_nonneg hτ.1 k
  have hs := mul_le_mul_of_nonneg_left hsum har0
  have hmul := mul_le_mul_of_nonneg_right har (show 0 ≤ 2*(∑ k ∈ Finset.Ico 3 (m+1), τ^k) by positivity)
  have hgeom := near_geometric_tail_23 hm hm12 hτ.1 hτ.2.1
  have hcube := hτ.2.2
  change τ^3 ≤ _ at hcube
  nlinarith only [hs,hmul,hgeom,hcube]

theorem near_tail_integral_23 {m : ℕ} (hm : 3 ≤ m) (hm12 : m ≤ 22)
    (q : Fin m → ℂ) {a δ : ℝ} (ha : 0 ≤ a) (ha2 : a^2 ≤ 2)
    (har : a*‖mean q‖ ≤ 2) (hvδ : centeredVariance q ≤ 2*δ)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/100000)
    (hd : ‖(1:ℂ)-(a:ℂ)*mean q‖ ≤ 12*δ) :
    ((m:ℝ)+1)*a*‖mean q‖*‖∫ t in (0:ℝ)..1, centeredTail q a 3 t‖ ≤
      40*δ*Real.sqrt δ := by
  have hv := centeredVariance_nonneg (by omega : 0 < m) q
  have hraw := coefficient_tail_integral_bound (by omega : 0 < m) (by norm_num : 2 ≤ 3) q ha hd
  have h := mul_le_mul_of_nonneg_left hraw (mul_nonneg ha (norm_nonneg (mean q)))
  have hsum := near_coefficient_sum_23 hm hm12 ha har (mul_nonneg ha (norm_nonneg (mean q)))
    ha2 hv hvδ hδ hδmax
  nlinarith only [h,hsum]

theorem small_degree_near_uniform_impossible_23 {m : ℕ} (hm : 3 ≤ m) (hm12 : m ≤ 22)
    (z : Fin (m+1) → ℂ) (i : Fin (m+1)) {a : ℝ} (ha : 0 ≤ a) (hi : z i = (a:ℂ))
    (hd : (rootPoly z).derivative.eval (z i) ≠ 0) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    (hcenter : ∑ j, ζ j = 0) (hfar : ∀ j, 1 < ‖(a:ℂ)-ζ j‖)
    (hM : ∏ j, ‖z j‖ ≤ 1) (hr : (999999:ℝ)/1000000 ≤ ‖mean (reciprocalFamily a ζ)‖) : False := by
  let q := reciprocalFamily a ζ
  let δ := 1-‖mean q‖
  have hunit (j) : ‖q j‖ ≤ 1 := (reciprocal_norm_lt_one a ζ hfar j).le
  have hs : secondMoment q < 1 := secondMoment_reciprocal_lt_one (by omega) _ _ hfar
  have hrOld : (99999:ℝ)/100000 ≤ ‖mean q‖ := by dsimp [q]; linarith only [hr]
  have hb := near_mean_variance_bounds (by omega : 0 < m) q hs hrOld
  have hδ : 0 < δ := hb.1
  have hδmax : δ ≤ 1/1000000 := by dsimp [δ,q]; linarith only [hr]
  have hδold : δ ≤ 1/100000 := hb.2.1
  have hr1 : ‖mean q‖ < 1 := by change 0 < 1-‖mean q‖ at hδ; linarith
  have hrad := near_radial_distance_23 (by omega : 0 < m) hm12 a ζ hcenter hfar hrOld
  have hc := near_complex_controls ha hrOld hr1 hrad
  have ha2 : a^2 ≤ 2 := hc.2.1.le
  have hau : a ≤ 1+2*δ := hc.1.2
  have har : a*‖mean q‖ ≤ 2 := by
    have hh := mul_le_mul_of_nonneg_left hr1.le ha
    linarith only [hh,hau,hδmax]
  have hμ : mean q ≠ 0 := by apply norm_ne_zero_iff.mp; change (999999:ℝ)/1000000 ≤ ‖mean q‖ at hr; linarith
  have hphase : ‖meanPhase q-1‖ ≤ 5*δ := hc.2.2.1
  have hdμ : ‖(1:ℂ)-(a:ℂ)*mean q‖ ≤ 12*δ := hc.2.2.2
  have hQ := near_quadratic_lower_23 hm hm12 q hμ hunit hδ.le hδmax rfl hphase hdμ
  have hT := near_tail_integral_23 hm hm12 q ha ha2 har hb.2.2.2.2 hδ.le hδold hdμ
  let u (k : Fin m) := z (i.succAbove k)
  have hC : ‖(a:ℂ)*mean q*jointProduct u q‖ ≤ ‖mean q‖ := by
    have hprod := Finset.prod_le_one (fun j (_ : j ∈ Finset.univ) => norm_nonneg (q j)) (fun j _ => hunit j)
    have hz := Fin.prod_univ_succAbove (fun j => ‖z j‖) i
    rw [hi] at hz
    calc
      _ = (∏ j, ‖z j‖)*‖mean q‖*(∏ j, ‖q j‖) := by simp only [jointProduct,norm_mul,norm_prod,hz,u]; ring
      _ ≤ 1*‖mean q‖*1 := mul_le_mul (mul_le_mul_of_nonneg_right hM (norm_nonneg _)) hprod
        (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
      _ = _ := by ring
  have htest := signed_integral_norm_test (by omega : 2 ≤ m) q ha (jointProduct u q)
    (physical_origin_identity z i hi hd ζ hζ) hC hdμ hQ
  have hp : (12*δ)^(m+1) ≤ (12*δ)^4 := pow_le_pow_of_le_one (by positivity) (by linarith) (by omega)
  have hquad := mul_le_mul_of_nonneg_right ha2 (sq_nonneg δ)
  have htail128 : 40*δ*Real.sqrt δ ≤ 128*δ*Real.sqrt δ := by
    nlinarith only [mul_nonneg hδ.le (Real.sqrt_nonneg δ)]
  apply near_final_impossible hδ hδold
  have hδeq : δ = 1-‖mean q‖ := rfl
  nlinarith only [htest,hp,hquad,hT,htail128,hδeq]


end Borcea.LowDegreeCover.Near23
