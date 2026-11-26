import Borcea.DirectBeta
import Borcea.FiniteCenteredTest
import BorceaVariance.Certificate.RetainedQuadrature

namespace Borcea.LowDegreeCover.ProjectedQuadrature
open BorceaVariance Certificate FiniteExclusions

def precision : ℕ := 2^40

def omissionBound (m : ℕ) : ℚ := upperHalfPower precision ((m:ℚ)/(m-1:ℕ)) (m-1)
def cb (m : ℕ) (s : ℚ) : ℚ := min (upperRoot s) (omissionBound m*s)



def cl (m : ℕ) (s : ℚ) : ℚ := min 1 (((m:ℚ)/(m-1:ℕ))^(m-1)*s)

theorem omissionBound_sound (m : ℕ) : omissionConstant m 1 ≤ (omissionBound m:ℝ) := by
  unfold omissionBound omissionConstant
  simpa only [Rat.cast_div,Rat.cast_natCast] using
    upperHalfPower_sound (by decide : 0<precision)
      (show 0≤(m:ℚ)/(m-1:ℕ) by positivity) (m-1)

theorem profiles {m : ℕ} (hm : 0<m) (q : Fin m → ℂ) (a : ℝ) {H A K : ℚ}
    (hA : (A:ℝ)≤a^2*secondMoment q) (hH : (H:ℝ)≤2*a*(mean q).re-a^2*secondMoment q)
    (hK : factorMean q a 1≤(K:ℝ)) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    beta a (mean q) (secondMoment q) t ≤ quadraticEnvelope H A t ∧
    factorMean q a t ≤ linearEnvelope K t := by
  refine ⟨?_,factorMean_linear_majorant hm q a hK ht.1 ht.2⟩
  unfold beta quadraticEnvelope
  nlinarith only [mul_le_mul_of_nonneg_right hH ht.1,
    mul_le_mul_of_nonneg_right hA (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))]

theorem direct_pointwise {m : ℕ} (hm : 2≤m) (q : Fin m → ℂ) (hq : ∀j, ‖q j‖≤1) (a t : ℝ)
    {s : ℚ} (hs : secondMoment q≤(s:ℝ)) {B L : ℝ}
    (hB : beta a (mean q) (secondMoment q) t≤B) (hL : factorMean q a t≤L) :
    directMajorant q a t ≤ ((m:ℝ)*(cb m s:ℝ))*B^(((m-1:ℕ):ℝ)/2) ∧
    directMajorant q a t ≤ ((m:ℝ)*(cl m s:ℝ))*L^(m-1) := by
  have hm0 : 0<m := by omega
  have hmR : (0:ℝ)≤m := by positivity
  have hB0 := (beta_nonneg hm0 q a t).trans hB
  have hl0 := (factorMean_nonneg _ _ _).trans hL
  have hbpot := Real.rpow_nonneg hB0 (((m-1:ℕ):ℝ)/2)
  have bpot : (B^(((m-1:ℕ):ℝ)/2))^2 = B^(m-1) := by
    rw [← Real.rpow_natCast _ 2,← Real.rpow_mul hB0]
    push_cast; rw [show ((m-1:ℕ):ℝ)/2*2=((m-1:ℕ):ℝ) by ring, Real.rpow_natCast]
  have hsq := direct_majorant_square hm0 q hq a t
  have hs0 := QuadraticTangZhang.secondMoment_nonneg q
  have hroot : Real.sqrt (secondMoment q)≤(upperRoot s:ℝ) :=
    (Real.sqrt_le_left (by exact_mod_cast (upperRoot_spec s).1)).2
      (hs.trans (by exact_mod_cast (upperRoot_spec s).2))
  have hpow := pow_le_pow_left₀ (beta_nonneg hm0 q a t) hB (m-1)
  have hb1 : directMajorant q a t ≤ ((m:ℝ)*(upperRoot s:ℝ))*B^(((m-1:ℕ):ℝ)/2) := by
    apply (le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (mul_nonneg
      (mul_nonneg hmR ((Real.sqrt_nonneg _).trans hroot)) hbpot))
    rw [mul_pow,mul_pow,bpot]
    have hsu : secondMoment q ≤ (upperRoot s:ℝ)^2 := hs.trans (by exact_mod_cast (upperRoot_spec s).2)
    have hp := mul_le_mul hsu hpow (pow_nonneg (beta_nonneg hm0 q a t) _) (sq_nonneg _)
    nlinarith only [hsq,mul_le_mul_of_nonneg_left hp (sq_nonneg (m:ℝ))]
  have db := direct_bound hm q hq hB hL
  have db1 := db.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hmR)
  have db2 := db.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hmR)
  have hb2 : (min 1 (omissionConstant m 1*secondMoment q)) ≤ (omissionBound m:ℝ)*(s:ℝ) :=
    (min_le_right _ _).trans (mul_le_mul (omissionBound_sound m) hs hs0
      ((omissionConstant_nonneg _ _).trans (omissionBound_sound m)))
  have hl2 : min 1 ((omissionConstant m 1)^2*secondMoment q) ≤ (cl m s:ℝ) := by
    unfold cl
    push_cast
    rw [omissionConstant_sq]
    exact min_le_min le_rfl (mul_le_mul_of_nonneg_left hs (by positivity))
  constructor
  · have hb2' := db1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb2 hbpot) hmR)
    rw [cb,Rat.cast_min,Rat.cast_mul,mul_min_of_nonneg _ _ hmR,min_mul_of_nonneg _ _ hbpot]
    exact le_min hb1 (by simpa only [mul_assoc] using hb2')
  · simpa only [mul_assoc] using db2.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl2 (pow_nonneg hl0 _)) hmR)

end Borcea.LowDegreeCover.ProjectedQuadrature
