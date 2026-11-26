import BorceaVariance.SmallDegree.SymmetricProduct
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

namespace Borcea.FiniteExclusions

open BorceaVariance

/-- Fifth-order exponential remainder coefficient at the lower endpoint. -/
noncomputable def hermiteCoeff (s : ℝ) : ℝ := 1/2+s/6+s^2/24+s^3/120

private theorem hermite_mono {s x : ℝ} (h : s≤x) : hermiteCoeff s≤hermiteCoeff x := by
  have hq : 0≤20+5*(s+x)+s^2+s*x+x^2 := by
    nlinarith only [sq_nonneg (s-x),sq_nonneg (s+x+10/3)]
  unfold hermiteCoeff
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) hq]

private theorem taylor5_lower (x : ℝ) :
    1+x+x^2/2+x^3/6+x^4/24+x^5/120 ≤ Real.exp x := by
  by_cases hx : 0≤x
  · have h := Real.sum_le_exp_of_nonneg hx 6
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith only [h]
  let P (t : ℝ) := 1+t+t^2/2+t^3/6+t^4/24+t^5/120
  let F (t : ℝ) := Real.exp (-t)*P t
  have dF (t : ℝ) : HasDerivAt F (-Real.exp (-t)*t^5/120) t := by
    have di := hasDerivAt_id t
    have d2 := ((hasDerivAt_const t (1:ℝ)).add di).add ((di.pow 2).div_const 2)
    have d4 := (d2.add ((di.pow 3).div_const 6)).add ((di.pow 4).div_const 24)
    have dp := d4.add ((di.pow 5).div_const 120)
    convert! ((di.neg.exp).mul dp) using 1 <;> dsimp [F,P] <;> ring
  have mono : MonotoneOn F (Set.Iic 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic _) (fun y _ => (dF y).continuousAt.continuousWithinAt)
      (fun y _ => (dF y).differentiableAt.differentiableWithinAt)
    intro y hy
    have hy0 : y≤0 := Set.mem_Iic.mp (interior_subset hy : y∈Set.Iic (0:ℝ))
    rw [(dF y).deriv]
    have h5 : y^5≤0 := by
      rw [show (5:ℕ)=4+1 by decide,pow_succ]
      exact mul_nonpos_of_nonneg_of_nonpos (show 0≤y^4 by positivity) hy0
    exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Real.exp_pos _).le) h5) (by norm_num)
  have h := mono (show x∈Set.Iic (0:ℝ) from le_of_not_ge hx)
    (by simp : (0:ℝ)∈Set.Iic (0:ℝ)) (le_of_not_ge hx)
  change Real.exp (-x)*P x≤Real.exp (-(0:ℝ))*P 0 at h
  norm_num [P,Real.exp_neg] at h
  simpa only [← div_eq_inv_mul,div_le_one (Real.exp_pos _)] using h

/-- Uniform positive-root form of the improved AM–GM estimate used by the
ordinary first reciprocal trace. -/
theorem symmetric_inverse_product_hermite {m : ℕ} (ξ : Fin m → ℝ)
    (hpos : ∀j,0<ξ j) (hsum : ∑j,ξ j=(m:ℝ)) {s δ : ℝ} (hs : -1≤s)
    (hfloor : ∀j,s≤ξ j-1) (hδ : (m:ℝ)*(1+δ)≤∑j,(ξ j)⁻¹) :
    (∏j,ξ j)*(1+(m:ℝ)*hermiteCoeff s*δ)≤1 := by
  classical
  let D (j : Fin m) := (ξ j-1)^2/ξ j
  have hD j : 0≤D j := div_nonneg (sq_nonneg _) (hpos j).le
  have hH : 0≤hermiteCoeff s :=
    (show 0≤hermiteCoeff (-1) by norm_num [hermiteCoeff]).trans (hermite_mono hs)
  have point (j) : 1+hermiteCoeff s*D j ≤ Real.exp (ξ j-1)/ξ j := by
    apply (le_div_iff₀ (hpos j)).mpr
    have id : (1+hermiteCoeff s*D j)*ξ j=ξ j+hermiteCoeff s*(ξ j-1)^2 := by
      dsimp [D]; field_simp [(hpos j).ne'] <;> ring
    rw [id]
    have lin := mul_le_mul_of_nonneg_right (hermite_mono (hfloor j)) (sq_nonneg (ξ j-1))
    dsimp only [hermiteCoeff] at lin ⊢
    linarith only [lin,taylor5_lower (ξ j-1)]
  have expand (S : Finset (Fin m)) : 1+∑j∈S,hermiteCoeff s*D j ≤ ∏j∈S,(1+hermiteCoeff s*D j) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih =>
      rw [Finset.sum_insert hj,Finset.prod_insert hj]
      have hx := mul_nonneg hH (hD j)
      have sum0 := Finset.sum_nonneg (s:=S) (fun k _ => mul_nonneg hH (hD k))
      have ih' := mul_le_mul_of_nonneg_left ih (show 0≤1+hermiteCoeff s*D j by linarith)
      nlinarith only [ih',mul_nonneg hx sum0]
  have upper := (expand Finset.univ).trans (Finset.prod_le_prod
    (fun j _ => add_nonneg zero_le_one (mul_nonneg hH (hD j))) (fun j _=> point j))
  rw [Finset.prod_div_distrib,← Real.exp_sum,Finset.sum_sub_distrib,hsum] at upper
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,sub_self,
    Real.exp_zero,← Finset.mul_sum] at upper
  have Dsum : (∑j,D j) = (∑j,(ξ j)⁻¹)-(m:ℝ) := by
    have atom (j) : D j=ξ j-2+(ξ j)⁻¹ := by dsimp [D]; field_simp [(hpos j).ne']; ring
    simp only [atom,Finset.sum_add_distrib,Finset.sum_sub_distrib,hsum,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [Dsum] at upper
  have low : (m:ℝ)*δ≤(∑j,(ξ j)⁻¹)-(m:ℝ) := by linarith only [hδ]
  have out := (le_div_iff₀ (Finset.prod_pos fun j _ => hpos j)).mp upper
  calc
    _ = (1+hermiteCoeff s*((m:ℝ)*δ))*(∏j,ξ j) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left low hH))
      (Finset.prod_nonneg fun j _ => (hpos j).le)).trans out

end Borcea.FiniteExclusions
