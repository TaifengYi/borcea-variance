import Borcea.CentroidSmallClosure
import Borcea.SignedCentroid
import Borcea.SeventeenFiniteClosurePrimitive

namespace Borcea
open BorceaVariance
open scoped ComplexConjugate

/-- Centering the ordinary roots cancels the centroid in the reciprocal
identity. After multiplying by the joint product its error costs only 1/m. -/
theorem centroid_small_joint {m : ℕ} (hm : 0<m) (z : Fin (m+1) → ℂ) (i : Fin (m+1))
    {a : ℝ} (ha : 0≤a) (hi : z i=(a:ℂ)) (hc : ∑ j,z j=0)
    (ht : (∑ j,‖z j‖) ≤ (m:ℝ)+1) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hf : ∀ j, 1 ≤ ‖(a:ℂ)-ζ j‖) :
    let q := reciprocalFamily a ζ
    ‖(a:ℂ)*mean q*jointProduct (fun k => z (i.succAbove k)) q‖ ≤ 3*a*(a+1/(m:ℝ)) := by
  let q := reciprocalFamily a ζ
  let D := ∏ j, ‖(a:ℂ)-ζ j‖
  let M := ∏ j, ‖z j‖
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hD : 1 ≤ D := Finset.one_le_prod (fun j _ => hf j)
  have hDp := zero_lt_one.trans_le hD
  have hde := signed_centroid_defect hm z ζ hζ a hf
  simp only [hc,zero_div,sub_zero] at hde
  change (m:ℝ)*‖(a:ℂ)-conj (mean q)‖ ≤ D-D⁻¹ at hde
  have hn : ‖mean q‖ ≤ a+‖(a:ℂ)-conj (mean q)‖ := by
    have he := norm_sub_le (a:ℂ) ((a:ℂ)-conj (mean q))
    simpa only [sub_sub_cancel,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg ha] using he
  have hμ : ‖mean q‖ ≤ (a+1/(m:ℝ))*D := by
    apply (mul_le_mul_iff_right₀ hp).mp
    have he := mul_le_mul_of_nonneg_left hn hp.le
    have hh := mul_le_mul_of_nonneg_left hD (mul_nonneg hp.le ha)
    have hcancel : (m:ℝ)*((a+1/(m:ℝ))*D) = (m:ℝ)*a*D+D := by field_simp
    rw [hcancel]
    linarith only [he,hde,hh,inv_nonneg.mpr hDp.le]
  have hinv : (∏ j, ‖q j‖) = D⁻¹ := by simp [D,q,reciprocalFamily,Finset.prod_inv_distrib]
  have hprod : M ≤ 3*a := by
    simpa only [M,hi,Complex.norm_real,Real.norm_of_nonneg ha] using small_root_product hm z i ht
  have heq : ‖(a:ℂ)*mean q*jointProduct (fun k => z (i.succAbove k)) q‖ =
      M*(‖mean q‖/D) := by
    rw [div_eq_mul_inv,← hinv]
    dsimp [M]
    rw [Fin.prod_univ_succAbove (fun j => ‖z j‖) i,hi]
    simp only [jointProduct,norm_mul,norm_prod]
    ring
  change ‖(a:ℂ)*mean q*jointProduct (fun k => z (i.succAbove k)) q‖ ≤ _
  rw [heq]
  exact mul_le_mul hprod ((div_le_iff₀ hDp).mpr hμ) (by positivity) (by positivity)

end Borcea
