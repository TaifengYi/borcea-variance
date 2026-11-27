import Borcea.EndpointSmallMedianCentroid

namespace Borcea
open BorceaVariance ComplexConjugate

/-- The median dispersion controls the displacement of the reciprocal
centroid from the mark up to a quadratic error in the marked radius. -/
theorem EndpointViolation.small_reciprocal_centroid_quadratic {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a≤1/10) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    ‖(a:ℂ)-conj (mean (reciprocalFamily a ζ))‖ ≤
      (∑ j, |‖z j‖-1|)/((m:ℝ)+1)+2*a*(mean (reciprocalFamily a ζ)).re/(1-a) := by
  let q := reciprocalFamily a ζ
  let c := (∑ j,z j)/((m:ℂ)+1)
  let d j := ‖(a:ℂ)-ζ j‖
  have hmR : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0<m)
  have hnorm : ‖(m:ℂ)+1‖=(m:ℝ)+1 := by simpa using Complex.norm_natCast (m+1)
  have hc : ‖c‖ ≤ (∑ j, |‖z j‖-1|)/((m:ℝ)+1) := by
    dsimp only [c]; rw [norm_div,hnorm]
    exact div_le_div_of_nonneg_right (norm_sum_le_radial_deviation z v.median) (by positivity)
  have hfar j : 1 ≤ d j := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [← hζ]; simp
    simpa only [d,v.mark_eq,dist_eq_norm] using (v.outside _ (Polynomial.isRoot_of_mem_roots hj)).le
  have havg := critical_convex_average (by omega : 2 ≤ m+1) z
    (convexOn_norm (convex_univ : Convex ℝ (Set.univ : Set ℂ)))
    (fun _ => Set.mem_univ _) (Set.mem_univ _) norm_zero
  rw [v.total,div_self (by positivity),←hζ] at havg
  simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,Multiset.map_coe,Multiset.sum_coe,
    List.map_ofFn,List.sum_ofFn,Function.comp_def,div_le_one hmR] at havg
  have hp := v.radius_pos
  have hden : 0<1-a := by linarith
  have step (j : Fin m) : (1-a)*(d j-1)≤‖ζ j‖-1+a*(q j).re := by
    let u := (a:ℂ)-ζ j
    have hu : ‖u‖=d j := rfl
    have hd0 : 0<d j := zero_lt_one.trans_le (hfar j)
    have hu0 : u≠0 := norm_ne_zero_iff.mp (hu ▸ hd0.ne')
    have hq : q j=u⁻¹ := rfl
    have hpr := Complex.re_le_norm ((-(ζ j))*(conj u/(d j:ℂ)))
    have hn : ‖conj u/(d j:ℂ)‖=1 := by
      rw [norm_div,Complex.norm_conj,hu,Complex.norm_real,Real.norm_of_nonneg hd0.le,div_self hd0.ne']
    rw [norm_mul,hn,norm_neg,mul_one] at hpr
    have hident : (-ζ j)*(conj u/(d j:ℂ)) = (d j:ℂ)-(a:ℂ)*(conj u/(d j:ℂ)) := by
      have hsq : u*conj u = (d j:ℂ)^2 := by
        rw [Complex.mul_conj]; norm_cast; rw [←hu,Complex.sq_norm]
      rw [show -ζ j=u-(a:ℂ) by dsimp [u]; ring,sub_mul]
      congr 1
      rw [←mul_div_assoc,hsq]
      field_simp
    rw [hident] at hpr
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.div_ofReal_re,Complex.conj_re] at hpr
    have hr : (q j).re=u.re/(d j)^2 := by
      rw [hq,Complex.inv_re,←Complex.sq_norm,hu]
    have hub : |u.re|≤d j := hu ▸ Complex.abs_re_le_norm u
    have hratio : u.re/(d j) ≤ (q j).re+(d j-1) := by
      rw [hr]
      apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hd0)).mp
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right (abs_le.mp hub).2 (sub_nonneg.mpr (hfar j)),
        mul_nonneg (sub_nonneg.mpr (hfar j)) (by nlinarith only [hfar j,mul_nonneg hd0.le (sub_nonneg.mpr (hfar j))] : 0≤d j^2-d j)]
    linarith only [hpr,mul_le_mul_of_nonneg_left hratio hp.le]
  have hsteps := Finset.sum_le_sum (s:=Finset.univ) (fun j _=>step j)
  simp only [←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hsteps
  have hsumre : ∑j,(q j).re = (m:ℝ)*(mean q).re := by
    rw [←Complex.re_sum,sum_eq_card_mul_mean (by omega : 0<m),Complex.mul_re,Complex.natCast_re,
      Complex.natCast_im,zero_mul,sub_zero]
  have hpoint j : d j-(d j)⁻¹ ≤ 2*(d j-1) := by
    have hp : 0<d j := zero_lt_one.trans_le (hfar j)
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [mul_sub,mul_inv_cancel₀ hp.ne']
    nlinarith only [sq_nonneg (d j-1)]
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hpoint j)
  rw [← Finset.mul_sum,show (∑ j,(d j-1))=(∑ j,d j)-(∑ _ : Fin m,(1:ℝ)) by rw [Finset.sum_sub_distrib]] at hsum
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hsum
  have hdf := signed_centroid_sum_defect (by omega : 0<m) z ζ hζ a hfar
  change (m:ℝ)*‖(a:ℂ)-c-conj (mean q)‖ ≤ ∑j,(d j-(d j)⁻¹) at hdf
  have hdist : ‖(a:ℂ)-c-conj (mean q)‖ ≤ 2*a*(mean q).re/(1-a) := by
    apply (le_div_iff₀ hden).mpr
    apply (mul_le_mul_iff_left₀ hmR).mp
    nlinarith only [hsteps,havg,congrArg (fun t : ℝ=>a*t) hsumre,
      mul_le_mul_of_nonneg_left hdf hden.le,mul_le_mul_of_nonneg_left hsum hden.le]
  have hT := norm_add_le ((a:ℂ)-c-conj (mean q)) c
  rw [show (a:ℂ)-c-conj (mean q)+c=(a:ℂ)-conj (mean q) by ring] at hT
  exact hT.trans (by linarith)

end Borcea


