import Borcea.EndpointBridgeRadialCauchy
import Borcea.EndpointRadialTail
import Borcea.DirectPrimitive

namespace Borcea
open BorceaVariance
open scoped ComplexConjugate

/-- The difference between the marked radius and the real reciprocal mean
forces radial deviation whenever the reciprocal determinant is small. -/
theorem EndpointViolation.signed_core_of_drift_gap {m : ℕ} (hm : 0<m) {z : Fin (m+1) → ℂ}
    {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots)
    {D₀ w C : ℝ} (hd0 : 0<D₀) (hw : 0≤w)
    (hgap : D₀≤(m:ℝ)*(a-(mean (reciprocalFamily a ζ)).re-w))
    (hslope : 2≤((m:ℝ)+1)*w*(a+w))
    (hlarge : (a+1/(((m:ℝ)+1)*a))/D₀+1/(m:ℝ)≤C)
    (hsmall : (a+w)*Real.exp (-((m:ℝ)+1)*w^2/4)+1/(m:ℝ)≤C) :
    ‖(a:ℂ)*mean (reciprocalFamily a ζ)*jointProduct (fun k => z (i.succAbove k)) (reciprocalFamily a ζ)‖ ≤ C := by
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
  have hq : ‖mean q‖ ≤ a+ω+D/(m:ℝ) := by
    rw [←sub_le_iff_le_add',le_div_iff₀ hmR]
    nlinarith only [hσ,mul_le_mul_of_nonneg_left hbq hmR.le,mul_le_mul_of_nonneg_left hcc hmR.le,
      mul_le_mul_of_nonneg_left hb hmR.le,inv_nonneg.mpr hDp.le]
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
  have hh : M*(‖mean q‖/D) ≤ M*(a+ω)/D+1/(m:ℝ) := by
    have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq hM0) hDp.le
    calc
      _ = M*‖mean q‖/D := by ring
      _ ≤ M*(a+ω+D/(m:ℝ))/D := h
      _ = M*(a+ω)/D+M/(m:ℝ) := by field_simp <;> ring
      _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_right hM1 hmR.le) _
  rw [heq]
  apply hh.trans
  by_cases high : D₀≤D
  · apply le_trans _ hlarge
    exact add_le_add_left (div_le_div₀ (by positivity) hcost hd0 high) _
  have ht := v.real_drift_radial_defect hm ζ hζ
  change (m:ℝ)*(a-(mean q).re-ω)≤D-D⁻¹ at ht
  have how : w≤ω := by
    by_contra! bad
    nlinarith only [ht,hgap,le_of_not_ge high,mul_lt_mul_of_pos_left bad hmR,inv_nonneg.mpr hDp.le]
  let L := n*(ω^2-w^2)/4
  have htan : a+ω≤(a+w)*Real.exp L := by
    have hu := Real.add_one_le_exp L
    have ha' := add_pos_of_pos_of_nonneg ha hw
    have h₂ := mul_le_mul_of_nonneg_right hslope (sub_nonneg.mpr how)
    have h₃ := mul_nonneg (mul_nonneg hn.le ha'.le) (sq_nonneg (ω-w))
    dsimp only [L] at hu
    change 2*(ω-w)≤n*w*(a+w)*(ω-w) at h₂
    nlinarith only [mul_le_mul_of_nonneg_left hu ha'.le,h₂,h₃]
  have hprod : M*(a+ω) ≤ (a+w)*Real.exp (-n*w^2/4) := by
    have hM := (le_div_iff₀ (Real.exp_pos (n*ω^2/4))).mpr hmexp
    rw [one_div,←Real.exp_neg] at hM
    calc
      _ ≤ Real.exp (-(n*ω^2/4))*((a+w)*Real.exp L) :=
        mul_le_mul hM htan (add_nonneg ha.le hω) (Real.exp_nonneg _)
      _ = (a+w)*Real.exp (-n*w^2/4) := by
        rw [mul_left_comm,←Real.exp_add];congr 2;dsimp [L];ring
  exact (add_le_add_left ((div_le_self (mul_nonneg hM0 (add_nonneg ha.le hω)) hD).trans hprod) _).trans hsmall

end Borcea
