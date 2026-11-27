import Borcea.EndpointMedianShift
import Borcea.EndpointSmallMarkCentroid
import Borcea.EndpointReduction

namespace Borcea
open BorceaVariance ComplexConjugate

/-- The nonzero derivative at the marked root bounds the mean radial deviation
by six times the distance of the mark from the geometric median. -/
theorem EndpointViolation.median_small_deviation {m : ℕ} (hm : 148≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a≤1/10) : (∑ j, |‖z j‖-1|)/((m:ℝ)+1) ≤ 6*a := by
  let n := (m:ℝ)+1
  let D j := (Real.sqrt ‖z j‖-1)^2
  let ω := (∑ j, |‖z j‖-1|)/n
  have ha0 := v.radius_pos
  have hn0 : 0<n := by dsimp [n]; positivity
  have hr := radial_sqrt_deficit (by omega : 0<m+1) (fun j => ‖z j‖)
    (fun j => norm_nonneg _) v.total
  simp only [Nat.cast_add,Nat.cast_one] at hr
  change n*ω^2 ≤ 4*∑ j,D j at hr
  obtain ⟨x,hx,hxs,hpt⟩ := endpoint_median_shift_factors z v.median ha0.le ha
  let E j := ‖z j‖-1-a*x j+2*a^2-D j/4
  have hE : (∑ j,E j) = 2*n*a^2-(∑ j,D j)/4 := by
    dsimp only [E]
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_div,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,v.total,hxs,mul_zero,
      Nat.cast_add,Nat.cast_one,n]
    ring
  have hEi : -2 ≤ E i := by
    have hnorm : ‖z i‖=a := by rw [v.mark_eq,Complex.norm_real,Real.norm_of_nonneg ha0.le]
    have hs : Real.sqrt a ≤ 1 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
    have hs0 := Real.sqrt_nonneg a
    dsimp [E,D]; rw [hnorm]
    nlinarith only [mul_le_of_le_one_right ha0.le (abs_le.mp (hx i)).2,
      Real.sq_sqrt ha0.le,ha0.le,hs0,sq_nonneg a,ha]
  have he := Finset.sum_erase_add Finset.univ E (Finset.mem_univ i)
  rw [hE] at he
  have hP := Finset.prod_le_prod (s:=Finset.univ.erase i)
    (fun j _ => norm_nonneg ((a:ℂ)-z j)) (fun j _ => hpt j)
  change (∏ j ∈ Finset.univ.erase i, ‖(a:ℂ)-z j‖) ≤ ∏ j ∈ Finset.univ.erase i,Real.exp (E j) at hP
  rw [← Real.exp_sum] at hP
  have hp : 1 ≤ ((rootPoly z).derivative.roots.map (dist (z i))).prod := by
    apply Multiset.one_le_prod
    intro x hx
    obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hx
    exact (v.outside _ (Polynomial.isRoot_of_mem_roots hw)).le
  have hd : n ≤ ‖(rootPoly z).derivative.eval (z i)‖ := by
    rw [norm_derivative_eq_critical_product]
    simpa only [Nat.cast_add,Nat.cast_one,n] using
      (le_mul_of_one_le_right (by positivity : 0≤((m+1:ℕ):ℝ)) hp)
  rw [derivative_eval_mark,norm_prod,v.mark_eq] at hd
  have h2 : Real.exp (2:ℝ) ≤ n := by
    rw [show (2:ℝ)=(2:ℕ)*1 by norm_num,Real.exp_nat_mul]
    have h := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 2
    dsimp only [n]; have hh : (148:ℝ)≤m := by exact_mod_cast hm
    linarith
  have harg := Real.exp_le_exp.mp ((h2.trans hd).trans hP)
  have hv : ω^2 ≤ (6*a)^2 := by
    apply (mul_le_mul_iff_right₀ hn0).mp
    nlinarith only [harg,he,hEi,hr,mul_nonneg hn0.le (sq_nonneg a)]
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity : 0 ≤ 6*a) hv

/-- The reciprocal mean is controlled linearly by the marked radius. -/
theorem EndpointViolation.median_small_reciprocal {m : ℕ} (hm : 148 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a ≤ 1/10) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    ‖mean (reciprocalFamily a ζ)‖ ≤ 9*a := by
  let q := reciprocalFamily a ζ
  let c := (∑ j,z j)/((m:ℂ)+1)
  let d j := ‖(a:ℂ)-ζ j‖
  have hmR : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0<m)
  have hnorm : ‖(m:ℂ)+1‖=(m:ℝ)+1 := by simpa using Complex.norm_natCast (m+1)
  have hc : ‖c‖ ≤ 6*a := by
    dsimp only [c]; rw [norm_div,hnorm]
    exact (div_le_div_of_nonneg_right (norm_sum_le_radial_deviation z v.median)
      (by positivity : 0≤(m:ℝ)+1)).trans (v.median_small_deviation hm ha)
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
  linarith only [ht,hb,hdist,hc]

end Borcea
