import Borcea.EndpointMiddleDeleted300

namespace Borcea
open BorceaVariance MeasureTheory Set

/-- Polarization of the reciprocal marked-segment factor. The radius `w`
is measured in units of the marked radius, as in the shape checker. -/
theorem middle_shape_factor_identity (A : ℂ) {w v : ℝ} (hw : ‖1-A‖=w*‖A‖) :
    ‖1-(v:ℂ)*A‖^2 = 1-v+v*(w^2-1+v)*‖A‖^2 := by
  have he := congrArg (fun x : ℝ => x^2) hw
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,zero_sub,mul_pow] at he
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,add_zero,zero_sub]
  nlinarith only [congrArg (fun r : ℝ => v*r) he]

/-- Exact feasible interval for the size of a single normalized reciprocal
at the given ordinary radius. -/
theorem middle_shape_factor_radii (A : ℂ) {w : ℝ} (hw : ‖1-A‖=w*‖A‖) :
    1≤(1+w)*‖A‖ ∧ |1-w| * ‖A‖≤1 := by
  have h1 := norm_add_le (1-A) A
  rw [sub_add_cancel,norm_one,hw] at h1
  have h4 := norm_sub_le (1:ℂ) A
  rw [norm_one,hw] at h4
  have h5 := norm_sub_le (1:ℂ) (1-A)
  rw [sub_sub_cancel,norm_one,hw] at h5
  constructor
  · linarith only [h1]
  · rw [←abs_of_nonneg (norm_nonneg A),←abs_mul,abs_le]
    constructor <;> linarith only [h4,h5]

private theorem chord_max_quad {l t h d c : ℝ} (hl : l≤t) (hh : t≤h) (hd : 0≤d) :
    1-t+t*(c+t)*d ≤ max (1-l+l*(c+l)*d) (1-h+h*(c+h)*d) := by
  by_cases hs : d*(c+t+l)≤1
  · apply le_trans _ (le_max_left _ _)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hs)]
  · apply le_trans _ (le_max_right _ _)
    have hs' : 1≤d*(c+t+h) := by
      nlinarith only [le_of_not_ge hs,mul_nonneg hd (sub_nonneg.mpr (hl.trans hh))]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hs')]

/-- The `shape.cpp` single-factor cell. In a negative-coefficient cell
the lower reciprocal radius controls the factor. A positive coefficient
uses the two endpoints of the convex time quadratic. -/
theorem middle_shape_factor_cell (A : ℂ) {w wh l t h d : ℝ} (hw : 0≤w) (hwh : w≤wh)
    (hr : ‖1-A‖=w*‖A‖) (hl : 0≤l) (hlt : l≤t) (hth : t≤h) (hh : h≤1)
    (hd : ‖A‖^2≤d) :
    ‖1-(t:ℂ)*A‖^2 ≤ max ((1-l/(1+wh))^2)
      (max (1-l+l*(wh^2-1+l)*d) (1-h+h*(wh^2-1+h)*d)) := by
  let k := ‖A‖^2
  have hk : 0≤k := sq_nonneg _
  have ht := hl.trans hlt
  have hu := hth.trans hh
  have hpos : 0<1+wh := by linarith only [hw,hwh]
  have hbase := (middle_shape_factor_radii A hr).1
  have hfloor : 1/(1+wh)^2≤k := by
    rw [div_le_iff₀ (sq_pos_of_pos hpos)]
    have hp : 1≤(1+wh)*‖A‖ := by nlinarith only [hbase,mul_le_mul_of_nonneg_right hwh (norm_nonneg A)]
    dsimp only [k]; nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hp 2]
  have hsq := pow_le_pow_left₀ hw hwh 2
  rw [middle_shape_factor_identity A hr]
  change 1-t+t*(w^2-1+t)*k≤_
  have htop : 1-t+t*(w^2-1+t)*k≤1-t+t*(wh^2-1+t)*k := by
    nlinarith only [mul_le_mul_of_nonneg_right hsq (mul_nonneg ht hk)]
  apply htop.trans
  by_cases hs : wh^2-1+t≤0
  · apply le_trans _ (le_max_left _ _)
    have hsmall : 1-t+t*(wh^2-1+t)*k≤(1-t/(1+wh))^2 := by
      have h := mul_le_mul_of_nonpos_left hfloor (mul_nonpos_of_nonneg_of_nonpos ht hs)
      have id : 1-t+t*(wh^2-1+t)*(1/(1+wh)^2)=(1-t/(1+wh))^2 := by field_simp [hpos.ne']; ring
      rw [←id]; linarith only [h]
    apply hsmall.trans
    apply pow_le_pow_left₀ _ _ 2
    · rw [sub_nonneg,div_le_one hpos]; linarith only [hu,hw,hwh]
    · linarith only [div_le_div_of_nonneg_right hlt hpos.le]
  · apply le_trans _ (le_max_right _ _)
    apply le_trans _ (chord_max_quad hlt hth (hk.trans hd) (c:=wh^2-1))
    exact add_le_add_right (mul_le_mul_of_nonneg_left hd (mul_nonneg ht (le_of_not_ge hs))) _

/-- The last, unbounded ordinary-radius bin in the first-moment envelope. -/
theorem middle_shape_factor_tail (A : ℂ) {w t h : ℝ} (hw : 2≤w) (hr : ‖1-A‖=w*‖A‖)
    (ht : 0≤t) (hh : t≤h) : ‖1-(t:ℂ)*A‖≤1+h := by
  have hrad := (middle_shape_factor_radii A hr).2
  rw [abs_of_nonpos (by linarith only [hw] : 1-w≤0)] at hrad
  have ha : ‖A‖≤1 := by nlinarith only [hrad,mul_nonneg (sub_nonneg.mpr hw) (norm_nonneg A)]
  have hn := norm_sub_le (1:ℂ) ((t:ℂ)*A)
  rw [norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht] at hn
  linarith only [hn,hh,mul_le_of_le_one_right ht ha]

/-- All single-factor constraints used by the shape certificate, attached
to the actual normalized reciprocals of a marked-root violation. -/
theorem EndpointViolation.middle_shape_coordinates {m : ℕ} (hm : 0<m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    let A j := (a:ℂ)*reciprocalFamily a ζ j
    let w j := ‖ζ j‖/a
    (∑j,w j)≤(m:ℝ)/a ∧ ∀j, 0≤w j ∧ ‖1-A j‖=w j*‖A j‖ ∧ ‖A j‖≤a := by
  intro A w
  have hp := v.radius_pos
  constructor
  · dsimp only [w]; rw [←Finset.sum_div]
    exact div_le_div_of_nonneg_right (v.middle_critical_sum_norm hm ζ hζ) hp.le
  intro j
  have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
  have hf : 1<‖(a:ℂ)-ζ j‖ := by
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hn : (a:ℂ)-ζ j≠0 := norm_ne_zero_iff.mp (by linarith only [hf] : ‖(a:ℂ)-ζ j‖≠0)
  let q := reciprocalFamily a ζ j
  have he : ((a:ℂ)-ζ j)*q=1 := mul_inv_cancel₀ hn
  have heq : 1-A j=(-ζ j)*q := by change 1-(a:ℂ)*q=_; linear_combination -he
  have hA : ‖A j‖=a*‖q‖ := by dsimp only [A,q]; rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le]
  refine ⟨div_nonneg (norm_nonneg _) hp.le,?_,?_⟩
  · rw [heq,norm_mul,norm_neg,hA]; dsimp only [w]; field_simp
  · rw [hA]
    exact mul_le_of_le_one_right hp.le ((norm_inv _).trans_le (inv_le_one_of_one_le₀ hf.le))

/-- A supporting affine function for the logarithmic factor on an entire
time bin simultaneously bounds the full product and every omitted product.
The additional slope cost in the omitted product pays for the removed atom. -/
theorem middle_shape_affine_products {m : ℕ} (q : Fin m → ℂ) (w : Fin m → ℝ)
    {a t b β : ℝ} (_ha : 0<a) (hβ : 0≤β) (hw : ∀j,0≤w j) (hs : ∑j,w j≤(m:ℝ)/a)
    (hfactor : ∀j,‖(1:ℂ)-(a:ℂ)*(t:ℂ)*q j‖≤Real.exp (b+β*w j)) :
    ‖originProduct q a t‖≤Real.exp ((m:ℝ)*(b+β/a)) ∧
    directMajorant q a t≤(∑j,‖q j‖^2)*Real.exp (((m:ℝ)-1)*(b+β/a)+β/a) := by
  let F j := ‖(1:ℂ)-(a:ℂ)*(t:ℂ)*q j‖
  let E j := b+β*w j
  have hn j : 0≤F j := norm_nonneg _
  have prod (S : Finset (Fin m)) : (∏j∈S,F j)≤Real.exp (∑j∈S,E j) := by
    rw [Real.exp_sum]; exact Finset.prod_le_prod (fun j _ => hn j) (fun j _ => hfactor j)
  have he : (∑j,E j) ≤ (m:ℝ)*(b+β/a) := by
    dsimp only [E]; rw [Finset.sum_add_distrib,←Finset.mul_sum]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    linear_combination mul_le_mul_of_nonneg_left hs hβ
  constructor
  · change ‖∏j,((1:ℂ)-(a:ℂ)*(t:ℂ)*q j)‖≤_
    rw [norm_prod]; exact (prod Finset.univ).trans (Real.exp_le_exp.mpr he)
  have hd j : (∏k∈Finset.univ.erase j,F k)≤Real.exp (((m:ℝ)-1)*(b+β/a)+β/a) := by
    apply (prod _).trans (Real.exp_le_exp.mpr _)
    have h := Finset.sum_erase_add Finset.univ E (Finset.mem_univ j)
    change _ + (b+β*w j)=_ at h
    nlinarith only [he,h,mul_nonneg hβ (hw j)]
  have h := Finset.sum_le_sum (s:=Finset.univ) fun j _ => mul_le_mul_of_nonneg_left (hd j) (sq_nonneg ‖q j‖)
  rw [←Finset.sum_mul] at h
  exact h

end Borcea
