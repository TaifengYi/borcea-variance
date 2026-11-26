import Borcea.CentroidSignedScore

namespace Borcea.FiniteExclusions
open BorceaVariance

/-- The deleted-factor linear estimate retains the reciprocal second moment in its numerator. -/
theorem degree_band_weighted_primitive {L m H : ℕ} (hL : 2 ≤ L) (hLm : L≤m) (hmH : m≤H)
    (z : Fin (m+1) → ℂ) (i : Fin (m+1)) {a A R S : ℝ}
    (ha : 0≤a) (hA : a≤A) (hi : z i=(a:ℂ))
    (hd : (rootPoly z).derivative.eval (z i) ≠ 0) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {K M : ℝ} (hK : 0≤K) (hK1 : K<1) (hk : factorMean (reciprocalFamily a ζ) a 1 ≤ K)
    (hM : ∏ j, ‖z j‖ ≤ M) (hs : secondMoment (reciprocalFamily a ζ) ≤ 1)
    (hR : ‖mean (reciprocalFamily a ζ)‖ ≤ R) (hS : secondMoment (reciprocalFamily a ζ) ≤ S)
    (hg : 0 < 1-K-K/((L:ℝ)-1)) :
    1 ≤ K^L+((H:ℝ)/((H:ℝ)+1))*M*R*S^(L/2)+A^2*S/((1-K-K/((L:ℝ)-1))^2*((L:ℝ)+1)) := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  have hs0 : 0≤s := QuadraticTangZhang.secondMoment_nonneg q
  have hLR : 1<(L:ℝ) := by exact_mod_cast (show 1<L by omega)
  have lm : (L:ℝ)≤m := by exact_mod_cast hLm
  have gamma : 1-K-K/((L:ℝ)-1) ≤ 1-K-K/((m:ℝ)-1) :=
    sub_le_sub_left (div_le_div_of_nonneg_left hK (by linarith) (by linarith)) _
  have phys := direct_linear_physical_test (by omega : 2≤m) z i hi hd ζ hζ hk (hg.trans_le gamma) hM
  have sPow : (Real.sqrt s)^m ≤ S^(L/2) := by
    apply le_trans _ (pow_le_pow_left₀ hs0 hS (L/2))
    conv_rhs => rw [← Real.sq_sqrt hs0,← pow_mul]
    exact pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hs) (by omega)
  have rat : (m:ℝ)/((m:ℝ)+1)≤(H:ℝ)/((H:ℝ)+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [show (m:ℝ)≤H by exact_mod_cast hmH]
  have hm0 := (Finset.prod_nonneg (fun _ _ => norm_nonneg _)).trans hM
  have r0 := (norm_nonneg _).trans hR
  have mid := mul_le_mul rat
    (mul_le_mul (mul_le_mul_of_nonneg_left hR hm0) sPow (pow_nonneg (Real.sqrt_nonneg _) _)
      (mul_nonneg hm0 r0))
    (mul_nonneg (mul_nonneg hm0 (norm_nonneg _)) (pow_nonneg (Real.sqrt_nonneg _) _)) (by positivity)
  have d0 := mul_pos (sq_pos_of_pos hg) (by positivity : 0<(L:ℝ)+1)
  have den := mul_le_mul (pow_le_pow_left₀ hg.le gamma 2) (show (L:ℝ)+1≤(m:ℝ)+1 by linarith)
    (by positivity) (sq_nonneg _)
  have num := mul_le_mul (pow_le_pow_left₀ ha hA 2) hS hs0 (sq_nonneg A)
  have rem := div_le_div₀ (mul_nonneg (sq_nonneg _) (hs0.trans hS)) num d0 den
  have ks := pow_le_pow_of_le_one hK hK1.le hLm
  change 1 ≤ K^m+_*(M*‖mean q‖*(Real.sqrt s)^m)+_ at phys
  linarith only [phys,ks,mid,rem]

end Borcea.FiniteExclusions
