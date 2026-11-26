import Borcea.DirectPrimitive
import Borcea.SharpCritical

/-! Direct primitive bound for rational boxes in the degree-148 register. -/

namespace Borcea.FiniteExclusions
open BorceaVariance
set_option maxRecDepth 8192

/-- Given upper endpoints for the mark, reciprocal mean, reciprocal second
moment and ordinary product, a rational comparison of sixth and nineteenth
powers suffices to apply the direct primitive. -/
theorem physical_direct148 (z : Fin 148 → ℂ) (i : Fin 148) (a : ℝ) (ha : 0 ≤ a)
    (hi : z i = (a:ℂ)) (c : ℂ) (hc : ∑ j, z j = 0)
    (hcost : ∑ j, ‖z j-c‖^(33/20:ℝ) ≤ 148)
    (hf : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (z i) w)
    (ζ : Fin 147 → ℂ) (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    (α r S M κ : ℝ) (hal : a ≤ α) (hr : ‖mean (reciprocalFamily a ζ)‖ ≤ r)
    (hs : secondMoment (reciprocalFamily a ζ) ≤ S) (hS : S ≤ 1)
    (hM : ∏ j, ‖z j‖ ≤ M) (hk0 : 0 ≤ κ) (hk : S^6 ≤ κ^19)
    (hg : 0 < 1-κ-κ/146) :
    1 ≤ κ^147 + M*r*S^73 + α^2*S/(148*(1-κ-κ/146)^2) := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  have hs0 : 0 ≤ s := QuadraticTangZhang.secondMoment_nonneg _
  have hS0 : 0 ≤ S := hs0.trans hs
  have hM0 : 0 ≤ M := (Finset.prod_nonneg (fun j _ => norm_nonneg (z j))).trans hM
  have hζfar (j) : 1 ≤ ‖(a:ℂ)-ζ j‖ := by
    have hw : ζ j ∈ (rootPoly z).derivative.roots :=
      hζ ▸ (Multiset.mem_coe.mpr ((List.mem_ofFn' ζ _).mpr ⟨j,rfl⟩))
    simpa [hi,dist_eq_norm] using hf _ (Polynomial.isRoot_of_mem_roots hw)
  have hκ := factor_mean_le_reciprocal_power (by decide : 2 ≤ 148) z c hc hcost a ζ hζ hζfar
  have hk' : s^(6/19:ℝ) ≤ κ := by
    apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hs0 _) hk0 (by decide : (19:ℕ)≠0)).mp
    rw [← Real.rpow_mul_natCast hs0,show (6/19:ℝ)*(19:ℕ)=6 by norm_num]
    exact (by exact_mod_cast (pow_le_pow_left₀ hs0 hs 6).trans hk)
  have hd : (rootPoly z).derivative.eval (z i) ≠ 0 := fun h => by
    have h' := hf (z i) h
    rw [dist_self] at h'
    linarith
  have ht := direct_linear_physical_test (m := 147) (by decide) z i hi hd ζ hζ
    (hκ.trans hk') (by norm_num at hg ⊢; exact hg) hM
  change 1 ≤ _ + _*(M*‖mean q‖*(Real.sqrt s)^147) + a^2*s/_ at ht
  norm_num only [Nat.cast_ofNat,show (147:ℝ)-1=146 by norm_num,show (147:ℝ)+1=148 by norm_num] at ht
  have hp : (Real.sqrt s)^147 ≤ S^73 := by
    calc
      _ ≤ (Real.sqrt s)^146 := pow_le_pow_of_le_one (Real.sqrt_nonneg _)
        ((Real.sqrt_le_left (by norm_num)).mpr (by linarith)) (by decide)
      _ = s^73 := by rw [show 146=2*73 by decide,pow_mul,Real.sq_sqrt hs0]
      _ ≤ _ := pow_le_pow_left₀ hs0 hs _
  have hm : M*‖mean q‖*(Real.sqrt s)^147 ≤ M*r*S^73 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hr hM0) hp (by positivity)
      (mul_nonneg hM0 ((norm_nonneg _).trans hr))
  have hm' := (mul_le_of_le_one_left (show 0 ≤ M*‖mean q‖*(Real.sqrt s)^147 by positivity)
    (by norm_num : (147/148:ℝ) ≤ 1)).trans hm
  have hnum := mul_le_mul (pow_le_pow_left₀ ha hal 2) hs hs0 (sq_nonneg α)
  refine ht.trans (add_le_add (add_le_add_right hm' _) ?_)
  rw [mul_comm (148:ℝ)]
  exact div_le_div_of_nonneg_right hnum (by positivity)

end Borcea.FiniteExclusions
