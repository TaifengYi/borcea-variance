import Borcea.DirectBeta
import Borcea.SeventeenWeightedPrimitive

namespace Borcea.FiniteExclusions
open BorceaVariance MeasureTheory

/-- The same quadratic integral bounds the direct primitive throughout a
degree band. Its exponent is integral for both parities. -/
theorem band_quadratic_remainder {L m : ℕ} (hm : 0<m) (hLm : L≤m) (q : Fin m→ℂ)
    (hq : ∀ j, ‖q j‖≤1) (a : ℝ) (A H : ℚ) (hA : 0≤A) (hH : 0≤H)
    (hh : (H:ℝ)≤2*a*(mean q).re-a^2*secondMoment q)
    (aa : (A:ℝ)≤a^2*secondMoment q) :
    (∫ t in (0:ℝ)..1,t*directMajorant q a t) ≤
      (m:ℝ)*Real.sqrt (secondMoment q)*(weightedBetaIntegral A (-H-A) ((L-1)/2):ℝ) := by
  let p (t : ℝ) := 1+(((-H-A):ℚ):ℝ)*t+(A:ℝ)*t^2
  let k := (L-1)/2
  let s := secondMoment q
  have A0 : 0≤(A:ℝ) := by exact_mod_cast hA
  have H0 : 0≤(H:ℝ) := by exact_mod_cast hH
  have p1 (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) : p t ≤ 1 := by
    dsimp [p]; push_cast
    nlinarith only [mul_nonneg A0 (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)),mul_nonneg H0 ht.1]
  have major (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) : beta a (mean q) s t≤p t := by
    dsimp [p,s,beta]; push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hh ht.1,
      mul_le_mul_of_nonneg_right aa (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))]
  have point (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) :
      directMajorant q a t≤(m:ℝ)*Real.sqrt s*(p t)^k := by
    have hs0 := QuadraticTangZhang.secondMoment_nonneg q
    have h := direct_majorant_square hm q hq a t
    have b0 := beta_nonneg hm q a t
    have pp := b0.trans (major t ht)
    have pow := (pow_le_pow_left₀ b0 (major t ht) (m-1)).trans
      (pow_le_pow_of_le_one pp (p1 t ht) (show 2*k≤m-1 by dsimp [k]; omega))
    rw [Nat.mul_comm 2 k,pow_mul] at pow
    have upper := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pow (Nat.cast_nonneg m))
      (mul_nonneg (Nat.cast_nonneg m : (0:ℝ)≤m) hs0)
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt hs0]
    nlinarith only [h,upper]
  have inte : (∫ t in (0:ℝ)..1,t*directMajorant q a t) ≤
      ∫ t in (0:ℝ)..1, ((m:ℝ)*Real.sqrt s)*(t*(p t)^k) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact (by unfold directMajorant; fun_prop : Continuous _).intervalIntegrable _ _
    · exact (by dsimp [p]; fun_prop : Continuous _).intervalIntegrable _ _
    · intro t ht
      exact (mul_le_mul_of_nonneg_left (point t ht) ht.1).trans_eq (by ring)
  rw [intervalIntegral.integral_const_mul] at inte
  exact inte.trans_eq (congrArg _ (weightedBetaIntegral_eq A (-H-A) k))

theorem band_quadratic_test {L m N : ℕ} (hm : 0<m) (hLm : L≤m) (hmN : m≤N)
    (z : Fin (m+1)→ℂ) (i : Fin (m+1)) {a X R S C K M : ℝ}
    (ha : 0≤a) (hX : a≤X) (hi : z i=(a:ℂ)) (hd : (rootPoly z).derivative.eval (z i)≠0)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hf : ∀ j, 1≤‖(a:ℂ)-ζ j‖) (hM : ∏j,‖z j‖≤M)
    (hK : 0≤K) (hK1 : K≤1) (hk : factorMean (reciprocalFamily a ζ) a 1≤K)
    (hR : ‖mean (reciprocalFamily a ζ)‖≤R) (hS : secondMoment (reciprocalFamily a ζ)≤S)
    (h1 : secondMoment (reciprocalFamily a ζ)≤1)
    (hC : Real.sqrt (secondMoment (reciprocalFamily a ζ))≤C)
    (A H : ℚ) (hA : 0≤A) (hH : 0≤H)
    (hh : (H:ℝ)≤2*a*(mean (reciprocalFamily a ζ)).re-a^2*secondMoment (reciprocalFamily a ζ))
    (aa : (A:ℝ)≤a^2*secondMoment (reciprocalFamily a ζ)) (hI : 0≤weightedBetaIntegral A (-H-A) ((L-1)/2)) :
    1 ≤ K^L+((N:ℝ)/((N:ℝ)+1))*M*R*S^(L/2)+
      (N:ℝ)*X^2*C*(weightedBetaIntegral A (-H-A) ((L-1)/2):ℝ) := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  have q1 (j : Fin m) : ‖q j‖≤1 := by
    change ‖((a:ℂ)-ζ j)⁻¹‖≤1
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (hf j)
  have hs0 := QuadraticTangZhang.secondMoment_nonneg q
  have P0 := (Finset.prod_nonneg fun j _ => norm_nonneg (z j)).trans hM
  have p := direct_physical_integral_bound hm z i hi hd ζ hζ hk hM
  have b := band_quadratic_remainder hm hLm q q1 a A H hA hH hh aa
  have kpow := pow_le_pow_of_le_one hK hK1 hLm
  have spow : (Real.sqrt s)^m ≤ S^(L/2) := by
    apply le_trans _ (pow_le_pow_left₀ hs0 hS _)
    conv_rhs => rw [←Real.sq_sqrt hs0,←pow_mul]
    exact pow_le_pow_of_le_one (Real.sqrt_nonneg s) (Real.sqrt_le_one.mpr h1) (by omega)
  have frac : (m:ℝ)/((m:ℝ)+1)≤(N:ℝ)/((N:ℝ)+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [show (m:ℝ)≤N by exact_mod_cast hmN]
  have mid := mul_le_mul frac (mul_le_mul (mul_le_mul_of_nonneg_left hR P0)
    spow (pow_nonneg (Real.sqrt_nonneg s) _) (mul_nonneg P0 ((norm_nonneg _).trans hR)))
    (mul_nonneg (mul_nonneg P0 (norm_nonneg _)) (pow_nonneg (Real.sqrt_nonneg s) _)) (by positivity)
  have i0 : 0≤(weightedBetaIntegral A (-H-A) ((L-1)/2):ℝ) := by exact_mod_cast hI
  have mN : (m:ℝ)≤N := by exact_mod_cast hmN
  have stretch := mul_le_mul (mul_le_mul (pow_le_pow_left₀ ha hX 2) mN (Nat.cast_nonneg _) (sq_nonneg X))
    hC (Real.sqrt_nonneg _) (mul_nonneg (sq_nonneg X) (Nat.cast_nonneg _))
  have rem := (mul_le_mul_of_nonneg_left b (sq_nonneg a)).trans
    ((show a^2*((m:ℝ)*Real.sqrt s*(weightedBetaIntegral A (-H-A) ((L-1)/2):ℝ)) =
      (a^2*m*Real.sqrt s)*(weightedBetaIntegral A (-H-A) ((L-1)/2):ℝ) by ring).trans_le
      (mul_le_mul_of_nonneg_right stretch i0))
  change 1 ≤ K^m+((m:ℝ)/((m:ℝ)+1))*(M*‖mean q‖*(Real.sqrt s)^m)+
    a^2*(∫t in (0:ℝ)..1,t*directMajorant q a t) at p
  linarith only [p,rem,mid,kpow]

end Borcea.FiniteExclusions
