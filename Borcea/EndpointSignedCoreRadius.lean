import Borcea.EndpointRadialTail
import Borcea.DirectPrimitive

namespace Borcea
open BorceaVariance
open scoped ComplexConjugate

/-- The exact reciprocal determinant cancels the error in the signed
centroid identity, before applying any quadratic reciprocal-mass estimate. -/
theorem EndpointViolation.signed_core_radius {m : ℕ} (hm : 0<m) {z : Fin (m+1) → ℂ}
    {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots) :
    let q := reciprocalFamily a ζ
    ‖(a:ℂ)*mean q*jointProduct (fun k => z (i.succAbove k)) q‖ ≤
      a+1/(((m:ℝ)+1)*a)+1/(m:ℝ) := by
  let q := reciprocalFamily a ζ
  let D := ∏ j,‖(a:ℂ)-ζ j‖
  let M := ∏ j,‖z j‖
  let c := (∑ j,z j)/((m:ℂ)+1)
  let n := (m:ℝ)+1
  let ω := (∑ j,|‖z j‖-1|)/n
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have ha := v.radius_pos
  have hn : 0<n := by dsimp [n]; positivity
  have hω : 0 ≤ ω := div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hn.le
  have hf j : 1 ≤ ‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using (v.outside _ (Polynomial.isRoot_of_mem_roots hj)).le
  have hD : 1 ≤ D := Finset.one_le_prod fun j _ => hf j
  have hDp := zero_lt_one.trans_le hD
  have hM0 : 0 ≤ M := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hb : ‖c‖ ≤ ω := by
    dsimp only [c,ω,n]
    rw [norm_div,show ‖(m:ℂ)+1‖=(m:ℝ)+1 by simpa using Complex.norm_natCast (m+1)]
    exact div_le_div_of_nonneg_right (norm_sum_le_radial_deviation z v.median) hn.le
  have hσ := signed_centroid_defect hm z ζ hζ a hf
  change (m:ℝ)*‖(a:ℂ)-c-conj (mean q)‖ ≤ D-D⁻¹ at hσ
  have hbq := norm_sub_norm_le (conj (mean q)) ((a:ℂ)-c)
  rw [Complex.norm_conj,norm_sub_rev (conj (mean q)) ((a:ℂ)-c)] at hbq
  have hcc := norm_sub_le (a:ℂ) c
  rw [Complex.norm_real,Real.norm_of_nonneg ha.le] at hcc
  have hμ : ‖mean q‖/D ≤ a+ω+1/(m:ℝ) := by
    rw [div_le_iff₀ hDp]
    have hq : ‖mean q‖ ≤ a+ω+D/(m:ℝ) := by
      rw [←sub_le_iff_le_add',le_div_iff₀ hmR]
      nlinarith only [hσ,mul_le_mul_of_nonneg_left hbq hmR.le,mul_le_mul_of_nonneg_left hcc hmR.le,
        mul_le_mul_of_nonneg_left hb hmR.le,inv_nonneg.mpr hDp.le]
    have hh := mul_le_mul_of_nonneg_left hD (add_nonneg ha.le hω)
    rw [add_mul,one_div,mul_comm (m:ℝ)⁻¹,←div_eq_mul_inv]
    linarith only [hq,hh]
  have he := radial_product_exponential (by omega : 0<m+1) (fun j => ‖z j‖) (fun j => norm_nonneg _) v.total
  push_cast at he
  change M^2 ≤ Real.exp (-n*ω^2/2) at he
  have hmexp : M ≤ Real.exp (-(n*ω^2/4)) := by
    apply (sq_le_sq₀ hM0 (Real.exp_pos _).le).mp
    rw [←Real.exp_nat_mul]
    apply he.trans_eq
    congr 1
    push_cast
    ring
  rw [Real.exp_neg,←one_div,le_div_iff₀ (Real.exp_pos _)] at hmexp
  have hco := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (n*ω^2/4)) hM0
  have hlin : M*(1+n*ω^2/4) ≤ 1 := by linarith only [hmexp,hco]
  have hM1 : M ≤ 1 := by nlinarith only [hlin,mul_nonneg (mul_nonneg hM0 hn.le) (sq_nonneg ω)]
  have hcost : M*(a+ω) ≤ a+1/(n*a) := by
    have hs : ω*(n*a) ≤ 1+n*ω^2/4*(n*a)*a := by nlinarith only [sq_nonneg (n*a*ω/2-1)]
    have h0 := mul_le_mul_of_nonneg_left hlin (mul_nonneg (mul_nonneg hn.le ha.le) ha.le)
    have h1 := mul_le_mul_of_nonneg_left hs hM0
    rw [←sub_le_iff_le_add',le_div_iff₀ (mul_pos hn ha)]
    nlinarith only [h0,h1,hM1]
  have hinv : ∏ j,‖q j‖ = D⁻¹ := by simp [q,D,reciprocalFamily,Finset.prod_inv_distrib]
  have heq : ‖(a:ℂ)*mean q*jointProduct (fun k => z (i.succAbove k)) q‖ = M*(‖mean q‖/D) := by
    rw [div_eq_mul_inv,←hinv]
    dsimp only [M]
    rw [Fin.prod_univ_succAbove (fun j => ‖z j‖) i,v.mark_eq]
    simp only [jointProduct,norm_mul,norm_prod]; ring
  change ‖(a:ℂ)*mean q*jointProduct (fun k => z (i.succAbove k)) q‖ ≤ a+1/(n*a)+1/(m:ℝ)
  rw [heq]
  nlinarith only [mul_le_mul_of_nonneg_left hμ hM0,hcost,
    mul_le_of_le_one_left (one_div_nonneg.mpr hmR.le) hM1]

end Borcea
