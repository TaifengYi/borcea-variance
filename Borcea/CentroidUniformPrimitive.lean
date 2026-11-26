import Borcea.SeventeenFiniteClosurePrimitive

namespace Borcea.FiniteExclusions
open BorceaVariance

/-- The unit primitive with a prescribed lower degree. The coefficient of the
joint product and the integral remainder both admit degree-independent bounds. -/
theorem uniform_unit_joint {m L : ℕ} (hm : 0 < m) (hL : L ≤ m)
    (z : Fin (m+1) → ℂ) (i : Fin (m+1)) {a : ℝ} (hi : z i=(a:ℂ))
    (hd : (rootPoly z).derivative.eval (z i) ≠ 0) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    (hf : ∀ j, 1 ≤ ‖(a:ℂ)-ζ j‖) {K J : ℝ} (hK : 0 ≤ K) (hK1 : K < 1)
    (hk : factorMean (reciprocalFamily a ζ) a 1 ≤ K)
    (hJ : let q := reciprocalFamily a ζ
          ‖(a:ℂ)*mean q*jointProduct (fun j => z (i.succAbove j)) q‖ ≤ J) :
    1 ≤ K^L + J + a^2/(((L:ℝ)+1)*(1-K)^2) := by
  have hLe : (L:ℝ) ≤ m := by exact_mod_cast hL
  have g := sub_pos.mpr hK1
  have h := unit_primitive_joint hm z i hi hd ζ hζ hf hJ g
    (by simpa only [sub_sub_cancel] using hk)
  rw [sub_sub_cancel] at h
  have h₁ := pow_le_pow_of_le_one hK hK1.le hL
  have h₂ : (m:ℝ)/((m:ℝ)+1)*J ≤ J := mul_le_of_le_one_left
    ((norm_nonneg _).trans hJ) ((div_le_one (by positivity)).mpr (by linarith))
  have h₃ : a^2*(1-(1+(m:ℝ)*(1-K))*K^m)/(((m:ℝ)+1)*(1-K)^2) ≤
      a^2/(((L:ℝ)+1)*(1-K)^2) := by
    apply le_trans (div_le_div_of_nonneg_right ?_ (by positivity))
    · exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
    · exact mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (by positivity))
  linarith only [h,h₁,h₂,h₃]

/-- Replacing m by a lower bound is also valid in the reciprocal product. -/
theorem uniform_unit_product {m L : ℕ} (hm : 0 < m) (hL : L ≤ m)
    (z : Fin (m+1) → ℂ) (i : Fin (m+1)) {a : ℝ} (hi : z i=(a:ℂ))
    (hd : (rootPoly z).derivative.eval (z i) ≠ 0) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    (hf : ∀ j, 1 ≤ ‖(a:ℂ)-ζ j‖) {K M : ℝ} (hK : 0 ≤ K) (hK1 : K < 1)
    (hk : factorMean (reciprocalFamily a ζ) a 1 ≤ K) (hM : ∏ j, ‖z j‖ ≤ M)
    (hs : secondMoment (reciprocalFamily a ζ) ≤ 1) :
    let q := reciprocalFamily a ζ
    1 ≤ K^L + M*‖mean q‖*(secondMoment q)^(L/2) + a^2/(((L:ℝ)+1)*(1-K)^2) := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  have hs0 : 0 ≤ s := QuadraticTangZhang.secondMoment_nonneg q
  have hsqrt : (Real.sqrt s)^m ≤ s^(L/2) := by
    have hp := pow_le_pow_of_le_one (Real.sqrt_nonneg s) (Real.sqrt_le_one.mpr hs)
      (show 2*(L/2) ≤ m by omega)
    rwa [pow_mul,Real.sq_sqrt hs0] at hp
  have hM0 : 0 ≤ M := (Finset.prod_nonneg (fun _ _ => norm_nonneg _)).trans hM
  apply uniform_unit_joint hm hL z i hi hd ζ hζ hf hK hK1 hk
  exact (physical_joint_product_bound hm z i hi q hM).trans
    (mul_le_mul_of_nonneg_left hsqrt (mul_nonneg hM0 (norm_nonneg _)))

end Borcea.FiniteExclusions
