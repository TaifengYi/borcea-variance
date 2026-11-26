import Borcea.CentroidDegreeMonotone
import Borcea.SignedCentroid

namespace Borcea.FiniteExclusions
open BorceaVariance
open scoped ComplexConjugate

/-- Convert a certified finite upper bound on the logarithm of the critical
product to a lower bound on the real part of its reciprocal mean. -/
theorem signed_factor_log {m L H : ℕ} (hL : 0<L) (hLm : L≤m) (hmH : m≤H)
    (z : Fin (m+1) → ℂ) (i : Fin (m+1)) {a A S : ℝ} (ha : 0≤a) (hA : a≤A)
    (hi : z i=(a:ℂ)) (hz : ∑ j,z j=0) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hf : ∀ j, 1≤‖(a:ℂ)-ζ j‖) (hs : secondMoment (reciprocalFamily a ζ)≤S)
    {t B : ℝ} (ht : Real.log ‖(rootPoly z).derivative.eval (z i)‖-
      Real.log ((m:ℝ)+1) ≤ t)
    (hpos : 0<1-t/64) (hB : 1≤B*(1-t/64)^64) (hB0 : 0<B) :
    (factorMean (reciprocalFamily a ζ) a 1)^2 ≤
      1-a^2*(2-S)+2*A*((B-B⁻¹)/(L:ℝ)) := by
  let D := ∏ j, ‖(a:ℂ)-ζ j‖
  let q := reciprocalFamily a ζ
  have hD : 1≤D := Finset.one_le_prod (fun j _ => hf j)
  have hDp : 0<D := zero_lt_one.trans_le hD
  have hm0 : 0 < m := hL.trans_le hLm
  have hLp : (0:ℝ)<L := by exact_mod_cast hL
  have hmR : (L:ℝ)≤m := by exact_mod_cast hLm
  have hd := norm_derivative_eq_critical_product z (z i)
  rw [← hζ] at hd
  simp only [Multiset.map_coe,Multiset.prod_coe,List.map_ofFn,List.prod_ofFn,Function.comp_def,
    hi,dist_eq_norm,Nat.cast_add,Nat.cast_one] at hd
  rw [hi] at ht
  change ‖(rootPoly z).derivative.eval (a:ℂ)‖ = ((m:ℝ)+1)*D at hd
  rw [hd,Real.log_mul (by positivity) hDp.ne'] at ht
  have logb : Real.log D ≤ t := by linarith
  have hcalc := pow_le_pow_left₀ hpos.le
    (show 1-t/64 ≤ Real.exp (-t/64) by linarith [Real.add_one_le_exp (-t/64)]) 64
  rw [← Real.exp_nat_mul,show ((64:ℕ):ℝ)*(-t/64) = -t by ring,Real.exp_neg] at hcalc
  have DB : D ≤ B := by
    have hp := hB.trans (mul_le_mul_of_nonneg_left hcalc hB0.le)
    rw [← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),one_mul] at hp
    exact ((Real.log_le_iff_le_exp hDp).mp logb).trans hp
  have he := signed_centroid_defect hm0 z ζ hζ a hf
  simp only [hz,zero_div,sub_zero] at he
  change (m:ℝ)*‖(a:ℂ)-conj (mean q)‖ ≤ D-D⁻¹ at he
  have hb := sub_le_sub DB (inv_anti₀ hDp DB)
  have hes : a-(mean q).re ≤ (B-B⁻¹)/(L:ℝ) := by
    apply (le_div_iff₀ hLp).mpr
    have h := Complex.re_le_norm ((a:ℂ)-conj (mean q))
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.conj_re] at h
    have le1 := mul_le_mul_of_nonneg_right hmR (norm_nonneg ((a:ℂ)-conj (mean q)))
    nlinarith only [he.trans hb,le1,mul_le_mul_of_nonneg_left h hLp.le]
  have hδ : 0≤(B-B⁻¹)/(L:ℝ) := by
    apply div_nonneg _ hLp.le
    exact sub_nonneg.mpr ((inv_le_one_of_one_le₀ (hD.trans DB)).trans (hD.trans DB))
  have hq := factorMean_sq_le_beta hm0 q a 1
  simp only [beta,one_pow,mul_one] at hq
  change _ ≤ 1-2*a*(mean q).re+a^2*secondMoment q at hq
  change _ ≤ 1-a^2*(2-S)+2*A*((B-B⁻¹)/(L:ℝ))
  nlinarith only [hq,mul_le_mul_of_nonneg_left hs (sq_nonneg a),
    mul_le_mul_of_nonneg_left hes (show 0 ≤ 2*a by positivity),
    mul_le_mul_of_nonneg_right hA hδ]

/-- Use the exact primitive at a fixed lower degree throughout a whole band. -/
theorem degree_monotone_primitive {L m H : ℕ} (hm : 0<m) (hLm : L≤m) (hmH : m≤H)
    (z : Fin (m+1) → ℂ) (i : Fin (m+1)) {a A : ℝ} (ha : 0≤a) (hA : a≤A) (hi : z i=(a:ℂ))
    (hd : (rootPoly z).derivative.eval (z i) ≠ 0) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hf : ∀ j, 1≤‖(a:ℂ)-ζ j‖) {K M : ℝ} (hK : 0≤K) (hK1 : K<1)
    (hk : factorMean (reciprocalFamily a ζ) a 1 ≤ K) (hM : ∏ j, ‖z j‖ ≤ M)
    (hs : secondMoment (reciprocalFamily a ζ) ≤ 1)
    (hcrit : (3-(L:ℝ)*(1-K))*A^2 ≤ 6*(1-K)) :
    let q := reciprocalFamily a ζ
    1 ≤ unitScore L A (1-K)+((H:ℝ)/((H:ℝ)+1))*M*‖mean q‖*(secondMoment q)^(L/2) := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  have hs0 : 0 ≤ s := QuadraticTangZhang.secondMoment_nonneg q
  have g := sub_pos.mpr hK1
  have phys := unit_primitive_test hm z i hi hd ζ hζ hf hM g (by simpa only [sub_sub_cancel] using hk)
  rw [sub_sub_cancel] at phys
  have x := (unitScore_mono hLm A (1-K) g (by linarith) hcrit)
  have pos : 0 ≤ 1-(1+(m:ℝ)*(1-K))*K^m := by
    have hh := pow_le_pow_left₀ hK
      (show K ≤ Real.exp (-(1-K)) by linarith [Real.add_one_le_exp (-(1-K))]) m
    rw [← Real.exp_nat_mul,mul_neg,Real.exp_neg] at hh
    have he := mul_le_mul (by linarith [Real.add_one_le_exp ((m:ℝ)*(1-K))] :
      1+(m:ℝ)*(1-K) ≤ Real.exp ((m:ℝ)*(1-K))) hh (pow_nonneg hK m) (Real.exp_pos _).le
    rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at he
    linarith
  have rem := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hA 2) pos)
    (show 0≤((m:ℝ)+1)*(1-K)^2 by positivity)
  have sPow : (Real.sqrt s)^m ≤ s^(L/2) := by
    conv_rhs => rw [← Real.sq_sqrt hs0,← pow_mul]
    exact pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hs) (by omega)
  have ratio : (m:ℝ)/((m:ℝ)+1) ≤ (H:ℝ)/((H:ℝ)+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [show (m:ℝ)≤H by exact_mod_cast hmH]
  have hM0 : 0 ≤ M := (Finset.prod_nonneg (fun _ _ => norm_nonneg _)).trans hM
  have mid := mul_le_mul_of_nonneg_right
    (mul_le_mul ratio sPow (pow_nonneg (Real.sqrt_nonneg _) _) (by positivity))
    (mul_nonneg hM0 (norm_nonneg (mean q)))
  change 1 ≤ K^m+_*(M*‖mean q‖*(Real.sqrt s)^m)+_ at phys
  change 1 ≤ unitScore L A (1-K)+_*M*‖mean q‖*s^(L/2)
  unfold unitScore at x ⊢
  simp only [sub_sub_cancel] at x ⊢
  linarith only [phys,rem,mid,x]

end Borcea.FiniteExclusions
