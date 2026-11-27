import Borcea.EndpointCompactLocalTail
import Borcea.EndpointCompactWideMoments
import Borcea.EndpointGaussianUniformError

namespace Borcea
open Set MeasureTheory BorceaVariance
open scoped Interval

theorem compact_wide_third_decay (s : Multiset ℂ) (hs : ∀ q ∈ s, ‖q‖≤1)
    (hM : 0 ≤ s.sum.re)
    (hQ : (54/100)*(s.map (fun q => ‖q‖^2)).sum ≤ (s.map (fun q => q^2)).sum.re)
    {u : ℝ} (hu : 0 ≤ u) (hh : u ≤ 3/10) :
    ‖(s.map (fun q => 1-(u:ℂ)*q)).prod‖ ≤
      Real.exp (-(12/100)*u^2*(s.map (fun q => ‖q‖^2)).sum) := by
  let W := (s.map (fun q => ‖q‖^2)).sum
  let Q := (s.map (fun q => q^2)).sum
  let A := -(u:ℂ)*s.sum-(u:ℂ)^2/2*Q
  have hW : 0 ≤ W := Multiset.sum_nonneg (fun x hx => by
    obtain ⟨q,_,rfl⟩ := Multiset.mem_map.mp hx; exact sq_nonneg _)
  obtain ⟨e,he,he'⟩ := gaussian_product_exponent s hu hh (by norm_num : (3/10:ℝ)<1) hs
  rw [he,Complex.norm_exp,Real.exp_le_exp]
  change (A+e).re ≤ -(12/100)*u^2*W
  have hdr : A.re = -u*s.sum.re-u^2/2*Q.re := by
    dsimp only [A]
    rw [← Complex.ofReal_neg,← Complex.ofReal_pow,← Complex.ofReal_ofNat (n:=2),← Complex.ofReal_div]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.sub_re]
  rw [Complex.add_re,hdr]
  change ‖e‖ ≤ u^3/(3*(1-3/10))*W at he'
  change (54/100)*W ≤ Q.re at hQ
  norm_num at he'
  nlinarith only [Complex.re_le_norm e,he',mul_nonneg hu hM,mul_le_mul_of_nonneg_left hQ (sq_nonneg u),
    mul_le_mul_of_nonneg_right hh (mul_nonneg (sq_nonneg u) hW),mul_nonneg (sq_nonneg u) hW]

theorem compact_wide_fifth_decay (s : Multiset ℂ) (hs : ∀ q ∈ s, ‖q‖≤1)
    (hM : 0 ≤ s.sum.re)
    (hQ : (54/100)*(s.map (fun q => ‖q‖^2)).sum ≤ (s.map (fun q => q^2)).sum.re)
    {u : ℝ} (hu : 0 ≤ u) (hh : u ≤ 1/5) :
    ‖(s.map (fun q => 1-(u:ℂ)*q)).prod‖ ≤
      Real.exp (-(185/1000)*u^2*(s.map (fun q => ‖q‖^2)).sum) := by
  let W := (s.map (fun q => ‖q‖^2)).sum
  let Q := (s.map (fun q => q^2)).sum
  let A := -(u:ℂ)*s.sum-(u:ℂ)^2/2*Q
  have hW : 0 ≤ W := Multiset.sum_nonneg (fun x hx => by
    obtain ⟨q,_,rfl⟩ := Multiset.mem_map.mp hx; exact sq_nonneg _)
  obtain ⟨e,he,he'⟩ := gaussian_product_exponent s hu hh (by norm_num : (1/5:ℝ)<1) hs
  rw [he,Complex.norm_exp,Real.exp_le_exp]
  change (A+e).re ≤ -(185/1000)*u^2*W
  have hdr : A.re = -u*s.sum.re-u^2/2*Q.re := by
    dsimp only [A]
    rw [← Complex.ofReal_neg,← Complex.ofReal_pow,← Complex.ofReal_ofNat (n:=2),← Complex.ofReal_div]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.sub_re]
  rw [Complex.add_re,hdr]
  change ‖e‖ ≤ u^3/(3*(1-1/5))*W at he'
  change (54/100)*W ≤ Q.re at hQ
  norm_num at he'
  nlinarith only [Complex.re_le_norm e,he',mul_nonneg hu hM,mul_le_mul_of_nonneg_left hQ (sq_nonneg u),
    mul_le_mul_of_nonneg_right hh (mul_nonneg (sq_nonneg u) hW),mul_nonneg (sq_nonneg u) hW]

theorem compact_wide_gaussian_tail (M Q : ℂ) {W : ℝ} (hw : 2000≤W)
    (hM : 0≤M.re) (hQ : (54/100)*W≤Q.re) {C : ℝ} (hC : 0≤C) (hV : Real.sqrt W+‖M‖ ≤ C*W) :
    (Real.sqrt W+‖M‖)*‖∫ u : ℝ in Ioi (9/50:ℝ),
      Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)‖ ≤ C*40/1000 := by
  let F (u : ℝ) := Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)
  let h : ℝ := 9/50
  let d := W/40
  have hw0 : 0<W := by linarith
  have hd : 0<d := by dsimp [d]; positivity
  have hbound : (1000:ℝ) ≤ Real.exp (W/250) := by
    calc _ ≤ (27/10:ℝ)^7 := by norm_num
         _ ≤ (Real.exp 1)^7 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
         _ = _ := (Real.exp_nat_mul _ _).symm
         _ ≤ _ := Real.exp_le_exp.mpr (by norm_num; linarith)
  have he (u : ℝ) (hu : h<u) : ‖F u‖ ≤ (1/1000)*Real.exp (-d*u) := by
    have h0 : 0≤u := by dsimp only [h] at hu; linarith
    have hbase : u/40+1/250 ≤ (54/200)*u^2 := by
      dsimp only [h] at hu
      nlinarith only [hu,mul_nonneg (sub_nonneg.mpr hu.le) h0]
    have h := Complex.norm_exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)
    change ‖F u‖ = _ at h
    rw [← Complex.ofReal_neg] at h
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h
    rw [h]
    apply (Real.exp_le_exp.mpr (show -u*M.re-u^2/2*Q.re ≤ -(W/250)+(-d*u) by
      dsimp only [d]; nlinarith only [mul_nonneg h0 hM,mul_le_mul_of_nonneg_left hQ (sq_nonneg u),
        mul_le_mul_of_nonneg_right hbase hw0.le])).trans
    rw [Real.exp_add,Real.exp_neg,inv_eq_one_div]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) hbound) (Real.exp_pos _).le
  have hI := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hd) h).const_mul (1/1000:ℝ)
  have hi := MeasureTheory.norm_integral_le_of_norm_le hI (ae_restrict_of_forall_mem measurableSet_Ioi he)
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hd),neg_div_neg_eq] at hi
  have hsmall : Real.exp (-d*h) ≤ 1 := Real.exp_le_one_iff.mpr (by dsimp only [h]; linarith)
  apply (mul_le_mul hV hi (norm_nonneg _) (by positivity)).trans
  have hc := div_le_div_of_nonneg_right hsmall hd.le
  have hh := mul_le_mul_of_nonneg_left hc (show 0≤C*W*(1/1000) by positivity)
  dsimp only [d] at hh
  have heq : C*W*(1/1000)*(1/(W/40)) = C*40/1000 := by field_simp
  rw [heq] at hh
  dsimp only [d]; nlinarith only [hh]

private theorem wide_exponential_cost {W : ℝ} (hw : 10000≤W) :
    W*Real.exp (-W/550)≤1/500 := by
  have he : (10^7:ℝ) ≤ Real.exp 17 := by
    calc _ ≤ (27/10:ℝ)^17 := by norm_num
         _ ≤ (Real.exp 1)^17 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
         _ = _ := by rw [←Real.exp_nat_mul]; norm_num
  have hh := mul_le_mul he (Real.add_one_le_exp (W/10000))
    (by linarith only [hw] : 0≤W/10000+1) (Real.exp_pos _).le
  rw [←Real.exp_add] at hh
  rw [neg_div,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [hh.trans (Real.exp_le_exp.mpr (show 17+W/10000≤W/550 by linarith)),hw]

/-- Absolute physical tail on the full annulus of positive marks, with the
wider signed Gaussian sector. -/
theorem EndpointViolation.compact_hundredth_physical_tail {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (hal : 1/10≤a) (ha : a≤6) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (stats : let q := reciprocalFamily a ζ
      let W := ∑j,‖q j‖^2
      10000≤W ∧ (∑j,q j).re≤85/1000*W ∧ 54/100*W≤(∑j,q j^2).re ∧
      Real.sqrt W+‖∑j,q j‖≤W) :
    let q := reciprocalFamily a ζ
    (Real.sqrt (∑j,‖q j‖^2)+‖∑j,q j‖)*‖∫u in (9/50:ℝ)..a,∏j,(1-(u:ℂ)*q j)‖≤ 12/1000 := by
  let q := reciprocalFamily a ζ
  let W := ∑j,‖q j‖^2
  let M := ∑j,q j
  let Q := ∑j,q j^2
  let B (u : ℝ) := ∏j,(1-(u:ℂ)*q j)
  let V := Real.sqrt W+‖M‖
  obtain ⟨hw,hd,hQ,hV⟩ := stats
  change 10000≤W at hw
  change M.re≤85/1000*W at hd
  change 54/100*W≤Q.re at hQ
  change V≤W at hV
  have hW : 0≤W := by linarith only [hw]
  have hqn (j : Fin m) : ‖q j‖≤1 := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    have hh := v.outside _ (Polynomial.isRoot_of_mem_roots hj)
    change ‖((a:ℂ)-ζ j)⁻¹‖ ≤ 1
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (by simpa only [v.mark_eq,dist_eq_norm] using hh.le)
  let s : Multiset ℂ := List.ofFn q
  have hs (x : ℂ) (hx : x∈s) : ‖x‖≤1 := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (show x∈List.ofFn q from hx)
    exact hqn j
  have Hs : s.sum=M := by simp [s,M,List.sum_ofFn]
  have Hw : (s.map (fun q => ‖q‖^2)).sum=W := by simp [s,W,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  have Hq : (s.map (fun q => q^2)).sum=Q := by simp [s,Q,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  have hM : 0≤M.re := (v.gaussian_reciprocal_moments hm ζ hζ).2.2.1
  have hbound (u : ℝ) (hu : u∈Ι (9/50:ℝ) a) : ‖B u‖≤Real.exp (-W/550) := by
    have hl : 1/10≤u := le_trans (le_min (by norm_num) hal) hu.1.le
    have hp : 0≤u := by linarith only [hl]
    by_cases hshort : u≤1/5
    · have hh := compact_wide_fifth_decay s hs (Hs ▸ hM) (by rw [Hw,Hq]; exact hQ) hp hshort
      have hh' : ‖B u‖≤Real.exp (-(185/1000)*u^2*W) := by
        simpa [s,Hw,B,List.prod_ofFn,List.map_ofFn,List.sum_ofFn,Function.comp_def,W] using hh
      apply hh'.trans (Real.exp_le_exp.mpr _)
      nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/10) hl 2) hW,hW]
    by_cases hloc : u≤3/10
    · have hh := compact_wide_third_decay s hs (Hs ▸ hM) (by rw [Hw,Hq]; exact hQ) hp hloc
      have hh' : ‖B u‖≤Real.exp (-(12/100)*u^2*W) := by
        simpa [s,Hw,B,List.prod_ofFn,List.map_ofFn,List.sum_ofFn,Function.comp_def,W] using hh
      apply hh'.trans (Real.exp_le_exp.mpr _)
      nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/5) (le_of_not_ge hshort) 2) hW,hW]
    · have hua : u≤a := (le_max_iff.mp hu.2).resolve_left (by linarith only [le_of_not_ge hloc])
      have h := middle_segment_decay q hqn hp (hua.trans ha) (v.segment_factor_budget hm ζ hζ hp hua)
      apply h.trans (Real.exp_le_exp.mpr _)
      rw [show ∑ j,(q j).re=M.re by exact (Complex.re_sum _ _).symm]
      change -(u^2*W-2*u*M.re)/16 ≤ -W/550
      have hsc : 16/550≤u^2-17/100*u := by
        nlinarith only [le_of_not_ge hloc,mul_nonneg (sub_nonneg.mpr (le_of_not_ge hloc)) hp]
      nlinarith only [mul_le_mul_of_nonneg_left hd hp,mul_le_mul_of_nonneg_right hsc hW]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have h6 := hi.trans (mul_le_mul_of_nonneg_left (by rw [abs_le]; constructor <;> linarith only [hal,ha] : |a-9/50|≤6) (Real.exp_pos _).le)
  change V*‖∫ u in (9/50:ℝ)..a,B u‖ ≤ _
  nlinarith only [mul_le_mul hV h6 (norm_nonneg _) hW,wide_exponential_cost hw]

end Borcea
