import Borcea.EndpointLowDrift
import Borcea.EndpointUniformMedian
import Borcea.SignedCentroid

namespace Borcea
open BorceaVariance ComplexConjugate

/-- When the product exceeds one, a small excess in the first moment
forces concentration of the factors near one. -/
private theorem dispersion_of_unit_product {ι : Type*} (s : Finset ι)
    (f : ι → ℝ) (hf : ∀ j ∈ s, 0≤f j) (hs : 0<s.card)
    (hp : 1 ≤ ∏ j ∈ s, f j) (havg : (∑ j ∈ s,f j) ≤ (1002/1000:ℝ)*s.card) :
    (∑ j ∈ s, |f j-1|) ≤ (1/10:ℝ)*s.card := by
  let t j := Real.sqrt (f j)
  have ht j (hj : j ∈ s) : (t j)^2=f j := Real.sq_sqrt (hf j hj)
  have hsn : 0 < (s.card:ℝ) := by exact_mod_cast hs
  have htavg := prod_le_mean_pow s t hs (fun j _ => Real.sqrt_nonneg _)
  have hpt : 1 ≤ ∏ j ∈ s,t j := by
    change 1 ≤ ∏ j ∈ s, Real.sqrt (f j)
    rw [←Real.sqrt_prod s hf]
    simpa using Real.sqrt_le_sqrt hp
  have htlo : (s.card:ℝ) ≤ ∑ j ∈ s,t j := by
    simpa only [one_mul] using (le_div_iff₀ hsn).mp ((one_le_pow_iff_of_nonneg
      (div_nonneg (Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)) hsn.le)
      hs.ne').mp (hpt.trans htavg))
  have hlo : (∑ j ∈ s, |t j-1|^2) ≤ (2/1000:ℝ)*s.card := by
    have hid j (hj : j∈s) : |t j-1|^2 = f j-2*t j+1 := by rw [sq_abs,←ht j hj]; ring
    rw [Finset.sum_congr rfl hid,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]; linarith only [havg,htlo]
  have hhi : (∑ j ∈ s,(t j+1)^2) ≤ (401/100:ℝ)*s.card := by
    have h := Finset.sum_le_sum (s:=s) (f:=fun j => (t j+1)^2) (g:=fun j => 2*f j+2)
      (fun j hj => by nlinarith only [ht j hj,sq_nonneg (t j-1)])
    rw [Finset.sum_add_distrib,← Finset.mul_sum] at h
    simp only [Finset.sum_const,nsmul_eq_mul] at h
    linarith only [h,havg,hsn]
  have hid j (hj : j∈s) : |t j-1| * (t j+1)=|f j-1| := by
    rw [← abs_of_nonneg (show 0≤t j+1 by dsimp [t]; positivity),←abs_mul,←ht j hj]
    congr 1; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun j => |t j-1|) (fun j => t j+1)
  rw [Finset.sum_congr rfl hid] at hcs
  apply (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
    (by decide : (2:ℕ)≠0)).mp
  nlinarith only [hcs,mul_le_mul hlo hhi (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity : 0≤(2/1000:ℝ)*s.card),sq_nonneg (s.card:ℝ)]

/-- Concentration of the ordinary distances at a mark near a median
bounds the ordinary centroid. -/
theorem EndpointViolation.small_mark_centroid_sum {m : ℕ} (hm : 2000000 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a ≤ 1/1000) : ‖∑ j,z j‖ ≤ (11/100:ℝ)*((m:ℝ)+1) := by
  classical
  let s := Finset.univ.erase i
  let f j := ‖(a:ℂ)-z j‖
  have ha0 := v.radius_pos.le
  have hmR : (2000000:ℝ) ≤ m := by exact_mod_cast hm
  have hcard : s.card=m := by simp [s]
  have hsum := Finset.sum_erase_add Finset.univ (fun j => ‖z j‖) (Finset.mem_univ i)
  rw [v.total,v.mark_eq,Complex.norm_real,Real.norm_of_nonneg ha0] at hsum
  push_cast at hsum
  have hcomp j : f j ≤ a+‖z j‖ := by simpa [f,Real.norm_of_nonneg ha0] using norm_sub_le (a:ℂ) (z j)
  have havg := Finset.sum_le_sum (s:=s) (fun j _ => hcomp j)
  rw [Finset.sum_add_distrib] at havg
  simp only [Finset.sum_const,hcard,nsmul_eq_mul] at havg
  have hprod : 1 ≤ ∏ j ∈ s, f j := by
    have hp : 1 ≤ ((rootPoly z).derivative.roots.map (dist (z i))).prod := by
      apply Multiset.one_le_prod
      intro x hx
      obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hx
      exact (v.outside _ (Polynomial.isRoot_of_mem_roots hw)).le
    have h : 1 ≤ ‖(rootPoly z).derivative.eval (z i)‖ := by
      rw [norm_derivative_eq_critical_product]
      exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast (by omega : 1 ≤ m+1)) hp
    rw [derivative_eval_mark,norm_prod] at h
    simpa [f,s,v.mark_eq] using h
  have hdisp := dispersion_of_unit_product s f (fun _ _ => norm_nonneg _)
    (by rw [hcard]; omega) hprod (by
      rw [hcard]
      change (∑ j ∈ s, ‖z j‖)+a = _ at hsum
      linarith only [hsum,havg,ha0,hmR,mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg m : (0:ℝ)≤m)])
  have hrad j : |‖z j‖-1| ≤ |f j-1|+a := by
    have hdiff := abs_norm_sub_norm_le (z j) (z j-(a:ℂ))
    rw [sub_sub_cancel,norm_sub_rev,Complex.norm_real,Real.norm_of_nonneg ha0] at hdiff
    change |‖z j‖-f j| ≤ a at hdiff
    linarith only [abs_sub_le (‖z j‖) (f j) 1,hdiff]
  have hrad' := Finset.sum_le_sum (s:=s) (fun j _ => hrad j)
  rw [Finset.sum_add_distrib] at hrad'
  simp only [Finset.sum_const,hcard,nsmul_eq_mul] at hrad'
  rw [hcard] at hdisp
  have he := Finset.sum_erase_add Finset.univ (fun j => |‖z j‖-1|) (Finset.mem_univ i)
  rw [v.mark_eq,Complex.norm_real,Real.norm_of_nonneg ha0,abs_of_nonpos (by linarith : a-1≤0)] at he
  change (∑ j ∈ s, |‖z j‖-1|)+_=_ at he
  apply (norm_sum_le_radial_deviation z v.median).trans
  linarith only [hdisp,hrad',he,ha0,hmR,mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg m : (0:ℝ)≤m)]

/-- The reciprocal mean is close to the reflected ordinary centroid at
a small mark. -/
theorem EndpointViolation.small_mark_reciprocal_sum {m : ℕ} (hm : 2000000 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a ≤ 1/1000) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    ‖∑ j, reciprocalFamily a ζ j‖ ≤ (12/100:ℝ)*m := by
  let q := reciprocalFamily a ζ
  let c := (∑ j,z j)/((m:ℂ)+1)
  let d j := ‖(a:ℂ)-ζ j‖
  have hmR : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0<m)
  have hnorm : ‖(m:ℂ)+1‖=(m:ℝ)+1 := by simpa using Complex.norm_natCast (m+1)
  have hc : ‖c‖ ≤ 11/100 := by
    dsimp only [c]; rw [norm_div,hnorm,div_le_iff₀ (by positivity)]
    exact v.small_mark_centroid_sum hm ha
  have hfar j : 1 ≤ d j := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [← hζ]; simp
    simpa only [d,v.mark_eq,dist_eq_norm] using (v.outside _ (Polynomial.isRoot_of_mem_roots hj)).le
  have havg := critical_convex_average (by omega : 2 ≤ m+1) z
    (convexOn_norm (convex_univ : Convex ℝ (Set.univ : Set ℂ)))
    (fun _ => Set.mem_univ _) (Set.mem_univ _) norm_zero
  rw [v.total,div_self (by positivity),←hζ] at havg
  simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,Multiset.map_coe,Multiset.sum_coe,
    List.map_ofFn,List.sum_ofFn,Function.comp_def,div_le_one hmR] at havg
  have hd j : d j ≤ a+‖ζ j‖ := by
    simpa [d,Real.norm_of_nonneg v.radius_pos.le] using norm_sub_le (a:ℂ) (ζ j)
  have hsumd := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hd j)
  rw [Finset.sum_add_distrib] at hsumd
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsumd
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
  have hdist : ‖(a:ℂ)-c-conj (mean q)‖ ≤ 2*a := by
    apply (mul_le_mul_iff_left₀ hmR).mp
    linarith only [hsumd,hsum,hdf,havg]
  have ht := norm_sub_le ((a:ℂ)-c) ((a:ℂ)-c-conj (mean q))
  rw [sub_sub_cancel,Complex.norm_conj] at ht
  have hb := norm_sub_le (a:ℂ) c
  rw [Complex.norm_real,Real.norm_of_nonneg v.radius_pos.le] at hb
  have hμ : ‖mean q‖ ≤ 12/100 := by linarith only [ht,hb,hdist,hc,ha]
  rw [sum_eq_card_mul_mean (by omega),norm_mul,Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left hμ hmR.le).trans_eq (mul_comm _ _)

end Borcea
