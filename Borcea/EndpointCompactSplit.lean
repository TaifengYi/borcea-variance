import Borcea.EndpointCompactMomentShift
import Borcea.EndpointCompactDeleted

namespace Borcea
open BorceaVariance Set MeasureTheory

private theorem terminal_6200 {m : ℕ} (hm : 10^11≤m) (hk : 0 ≤ 1-(1/6200:ℝ)^2/64) :
    (m:ℝ)*(1-(1/6200:ℝ)^2/64)^(m-1) ≤ 1/1000 := by
  let g : ℝ := (1/6200)^2/64
  have hmR : (10:ℝ)^11 ≤ m := by exact_mod_cast hm
  have hmp : 0≤(m:ℝ) := by positivity
  have hbase : 1-g ≤ Real.exp (-g) := by linarith only [Real.add_one_le_exp (-g)]
  have hp := pow_le_pow_left₀ hk hbase (m-1)
  rw [← Real.exp_nat_mul,mul_neg,Real.exp_neg] at hp
  apply (mul_le_mul_of_nonneg_left hp hmp).trans
  rw [← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have hscale : (10:ℝ)^14 ≤ Real.exp 34 := by
    calc
      _ ≤ (8/3:ℝ)^34 := by norm_num
      _ ≤ (Real.exp 1)^34 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hs : 34 + (m:ℝ)*g/10 ≤ ((m-1:ℕ):ℝ)*g := by
    rw [Nat.cast_sub (by omega),Nat.cast_one]; dsimp [g]; linarith
  have he := mul_le_mul hscale (Real.add_one_le_exp ((m:ℝ)*g/10))
    (by dsimp [g]; positivity : 0≤(m:ℝ)*g/10+1) (Real.exp_pos _).le
  rw [←Real.exp_add] at he
  have h := he.trans (Real.exp_le_exp.mpr hs)
  dsimp [g] at h ⊢
  linarith only [h,hmR]

private theorem compact_scaled_exponential {y : ℝ} (hy : 30≤y) :
    (9/30)*y^2 ≤ (19/100)*Real.exp (49/200*y) := by
  have h32 : y/30 ≤ Real.exp ((y-30)/10) := by linarith only [Real.add_one_le_exp ((y-30)/10),hy]
  have hp := pow_le_pow_left₀ (by linarith : 0≤y/30) h32 2
  rw [←Real.exp_nat_mul] at hp
  have he7 : (1040:ℝ) ≤ Real.exp 7 := by
    calc
      _ ≤ (27/10:ℝ)^7 := by norm_num
      _ ≤ (Real.exp 1)^7 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have he3 : (1397/1000:ℝ) ≤ Real.exp (17/50) := by
    nlinarith only [Real.quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ)≤17/50)]
  have he := mul_le_mul he7 he3 (by norm_num : (0:ℝ)≤1397/1000) (Real.exp_pos _).le
  rw [←Real.exp_add] at he
  have h := mul_le_mul he hp (sq_nonneg _) (Real.exp_pos _).le
  rw [←Real.exp_add] at h
  have h' := h.trans (Real.exp_le_exp.mpr (by push_cast; linarith : (7+17/50)+(2:ℕ)*((y-30)/10)≤49/200*y))
  nlinarith only [h',sq_nonneg y]

private theorem compact_short_chord {m : ℕ} (hm : 1000≤m) (q : Fin m → ℂ) (hq : ∀ j, ‖q j‖≤1)
    {a μ s r : ℝ} (ha : 0<a) (ha6 : a≤6) (hμp : 0<μ) (hdsize : 15 ≤ (m:ℝ)*μ^2) (hys : 30≤(m:ℝ)*r*μ) (hu : μ≤1)
    (hsu : s≤1) (hsq : secondMoment q=s) (hμ : (mean q).re=μ)
    (hr : 0<r) (hrs : r*s=μ) (ha6r : 6*r≤a)
    (hend : factorMean q a 1≤1) :
    (∫ u in (0:ℝ)..(3*r), u*directMajorant q u 1) ≤ 4/15+38/100 := by
  let h := 3*r
  let b := h*μ/2
  let k := 1-r*μ/4
  let y := (m:ℝ)*r*μ
  have hmR : (1000:ℝ) ≤ m := by exact_mod_cast hm
  have hmp : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hrμ : μ≤r := hrs ▸ (mul_le_of_le_one_right hr.le hsu)
  have hy : 30≤y := hys
  have hf := compact_moment_chord (by omega : 0<m) q (ε:=a-h) (d:=μ) (r:=r) hμp hr
    (by nlinarith only [mul_le_mul_of_nonneg_left hu hr.le,ha6r,ha6])
    (hsq ▸ hrs.le) (by dsimp only [h]; linarith) (by dsimp only [h]; linarith) (by linarith) hμ.ge hend
  rw [sub_sub_cancel] at hf
  have hk : 1-(a-h)*r*μ/(2*a) ≤ k := by
    dsimp only [k,h]; rw [sub_le_sub_iff_left,le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right ha6r (mul_nonneg hr.le hμp.le)]
  have hk0 : 0≤k := (factorMean_nonneg q h 1).trans (hf.2.trans hk)
  have hshape (t : ℝ) (ht : t ∈ Icc 0 1) : factorMean q h t ≤ 1-b*t ∨ factorMean q h t ≤ k := by
    rcases hf.1 t ht with ht | ht
    · exact .inl ht
    · exact .inr (ht.trans hk)
  have hb : 0<b := by dsimp [b,h]; positivity
  -- If b exceeds one, use a bounded positive slope in the integral.
  let B := min b 1
  have hB : 0<B := lt_min hb zero_lt_one
  have hB1 : B≤1 := min_le_right _ _
  have hshape' (t : ℝ) (ht : t ∈ Icc 0 1) : factorMean q h t ≤ 1-B*t ∨ factorMean q h t ≤ k := by
    rcases hshape t ht with ht' | ht'
    · exact .inl (ht'.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right (min_le_left _ _) ht.1) _))
    · exact .inr ht'
  have hi := inner_piecewise_integral (by omega : 2≤m) q hq h hB hB1 hk0 hshape'
  have hfirst : h^2*(1/(B^2*((m:ℝ)+1))) ≤ 4/15 := by
    rw [mul_one_div,div_le_iff₀ (by positivity)]
    rcases le_total b 1 with he | he
    · rw [show B=b from min_eq_left he]; dsimp only [b]; nlinarith only [mul_le_mul_of_nonneg_right hdsize (sq_nonneg h),sq_nonneg (h*μ)]
    · rw [show B=1 from min_eq_right he]; dsimp only [h]; nlinarith only [hmR,
        pow_le_pow_left₀ (by positivity : 0≤3*r) (by linarith : 3*r≤3) 2]
  have hbase : k≤Real.exp (-(r*μ/4)) := by dsimp only [k]; linarith only [Real.add_one_le_exp (-(r*μ/4))]
  have hp := pow_le_pow_left₀ hk0 hbase (m-1)
  rw [←Real.exp_nat_mul] at hp
  have harg : ((m-1:ℕ):ℝ)*(-(r*μ/4)) ≤ -(49/200*y) := by
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    dsimp only [y]; nlinarith only [mul_le_mul_of_nonneg_right hmR (mul_nonneg hr.le hμp.le),mul_nonneg hr.le hμp.le]
  have hpow := hp.trans (Real.exp_le_exp.mpr harg)
  have hlate : h^2*((m:ℝ)*k^(m-1)) ≤ 38/100 := by
    have hbnd := mul_le_mul_of_nonneg_left hpow (mul_nonneg (sq_nonneg h) hmp.le)
    rw [Real.exp_neg,←div_eq_mul_inv] at hbnd
    have hscale : h^2*(m:ℝ) ≤ 9/15*y^2 := by
      dsimp only [y,h]
      nlinarith only [mul_le_mul_of_nonneg_right hdsize (mul_nonneg hmp.le (sq_nonneg r))]
    have hdiv : h^2*(m:ℝ)/Real.exp (49/200*y)≤38/100 := (div_le_iff₀ (Real.exp_pos _)).mpr (hscale.trans (by nlinarith only [compact_scaled_exponential hy]))
    nlinarith only [hbnd,hdiv]
  rw [←compact_rescale_majorant q h]
  nlinarith only [mul_le_mul_of_nonneg_left hi (sq_nonneg h),hfirst,hlate]

theorem EndpointViolation.compact_moderate_excludes_scaled {m : ℕ} (hm : 1000≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha6 : a≤6) (hμpos : 0<(mean (reciprocalFamily a ζ)).re)
    (hscale : 6*(mean (reciprocalFamily a ζ)).re ≤ a*secondMoment (reciprocalFamily a ζ))
    (hμsize : 15≤(m:ℝ)*(mean (reciprocalFamily a ζ)).re^2)
    (hyscale : 30*secondMoment (reciprocalFamily a ζ)≤(m:ℝ)*(mean (reciprocalFamily a ζ)).re^2)
    (hωsize : 32≤((m+1:ℕ):ℝ)*(a*secondMoment (reciprocalFamily a ζ)/4)^2)
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4 ≤ (∑ j, |‖z j‖-1|)/((m:ℝ)+1)) : False := by
  let q := reciprocalFamily a ζ
  let μ := (mean q).re
  let s := secondMoment q
  let W := (m:ℝ)*s
  let r := μ/s
  have hm0 : 0<m := by omega
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm0
  have hp := v.radius_pos
  have hμ : 0<μ := hμpos
  have hs0 := QuadraticTangZhang.secondMoment_nonneg q
  have hsf : 1/(1+a)^2 ≤ s := by
    have lo := v.floor
    rw [← hζ,v.mark_eq] at lo
    simpa [s,q,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
      Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,←inv_pow] using lo
  have hsp : 0<s := lt_of_lt_of_le (by positivity) hsf
  have hr : 0<r := div_pos hμ hsp
  have hrs : r*s=μ := div_mul_cancel₀ _ hsp.ne'
  have h6r : 6*r≤a := (mul_le_mul_iff_right₀ hsp).mp (by nlinarith only [hscale,hrs])
  have hfar j : 1 < ‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hq j : ‖q j‖ ≤ 1 := by
    change ‖((a:ℂ)-ζ j)⁻¹‖ ≤ 1; rw [norm_inv]; exact inv_le_one_of_one_le₀ (hfar j).le
  have hsu : s≤1 := (secondMoment_reciprocal_lt_one hm0 a ζ hfar).le
  have hu : μ≤1 := (Complex.re_le_norm _).trans (QuadraticTangZhang.norm_meanComplex_le_one hm0 q hsu)
  have hEnd : factorMean q a 1 ≤ 1 := by
    simpa only [factorMean,Complex.ofReal_one,mul_one,div_le_one hmp,q] using
      (show (∑ j, ‖1-(a:ℂ)*q j‖) ≤ m from v.segment_factor_budget hm0 ζ hζ hp.le le_rfl)
  have hy : 30≤(m:ℝ)*r*μ := by
    apply (mul_le_mul_iff_right₀ hsp).mp
    change 30*s≤(m:ℝ)*μ^2 at hyscale
    nlinarith only [hyscale,congrArg (fun x : ℝ => (m:ℝ)*μ*x) hrs]
  have hshort := compact_short_chord hm q hq hp ha6 hμ hμsize hy hu hsu rfl rfl hr hrs h6r hEnd
  have hW : ∑ j,‖q j‖^2 = W := sum_sq_eq_card_mul_secondMoment hm0 q
  have hX : (∑ j,(q j).re) = (m:ℝ)*μ := by
    change _=(m:ℝ)*((∑ j,(q j).re)/(m:ℝ))
    field_simp
  have hW0 : 0≤W := mul_nonneg hmp.le hsp.le
  have hrμ : μ≤r := hrs ▸ mul_le_of_le_one_right hr.le hsu
  have hcost : 6≤W*(3*r)^2/42 := by
    have h2 : W*r^2 = (m:ℝ)*r*μ := by dsimp only [W]; rw [←hrs]; ring
    nlinarith only [hy,h2]
  have hlam (u : ℝ) (h3 : 3*r≤u) :
      -(u^2*W-2*u*((m:ℝ)*μ))/16 ≤ -u^2*W/48 := by
    have hrw : r*W=(m:ℝ)*μ := by dsimp only [W]; rw [←hrs]; ring
    rw [←hrw]
    nlinarith only [mul_le_mul_of_nonneg_right h3 (mul_nonneg (by linarith : 0≤u) hW0)]
  have hprod := middle_segment_decay q hq hp.le ha6 (v.segment_factor_budget hm0 ζ hζ hp.le le_rfl)
  have hP : ‖originProduct q a 1‖ ≤ 1/380 := by
    change ‖∏ j, (1-(a:ℂ)*(1:ℝ)*q j)‖≤_
    simp only [Complex.ofReal_one,mul_one]
    rw [hW,hX] at hprod
    apply (hprod.trans (Real.exp_le_exp.mpr (hlam a (by linarith)))).trans
    apply (Real.exp_le_exp.mpr _).trans compact_exp_neg_six
    nlinarith only [hcost,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity : 0≤6*r) h6r 2) hW0]
  have hlate (u : ℝ) (hu' : u∈Icc (3*r) a) : u*directMajorant q u 1 ≤ u*(W*3*Real.exp (-u^2*W/42)) := by
    have h0 : 0≤u := by linarith only [hu'.1,hr]
    have h := compact_deleted_decay q hq h0 (hu'.2.trans ha6) (v.segment_factor_budget hm0 ζ hζ h0 hu'.2)
    rw [hW,hX] at h
    have hdec := hlam u hu'.1
    have hdec' : -(u^2*W-2*u*((m:ℝ)*μ))/14 ≤ -u^2*W/42 := by linarith only [hdec]
    exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdec') (by positivity))) h0
  have hc : Continuous (fun u : ℝ => u*directMajorant q u 1) := by unfold directMajorant; fun_prop
  have hc2 : Continuous (fun u : ℝ => u*(W*3*Real.exp (-u^2*W/42))) := by fun_prop
  have hlateI := (intervalIntegral.integral_mono_on (μ:=volume) (show 3*r≤a by linarith)
    (hc.intervalIntegrable _ _) (hc2.intervalIntegrable _ _) hlate).trans (compact_late_gaussian hcost)
  have hi : a^2*(∫ t in (0:ℝ)..1, t*directMajorant q a t) ≤ (4/15+38/100)+63/380 := by
    rw [compact_rescale_majorant,←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (3*r))
      (hc.intervalIntegrable (3*r) a)]
    exact add_le_add hshort hlateI
  let ω := a*s/4
  have hω : 0≤ω := by dsimp [ω]; positivity
  have hnω : 32≤((m+1:ℕ):ℝ)*ω^2 := hωsize
  have he := endpoint_median_shift_exp_strong (by omega : 0<m+1) z v.total v.median (ε:=0) le_rfl (by norm_num)
    hω (by simpa only [Nat.cast_add,Nat.cast_one] using hdev)
  have hE : (25:ℝ)≤Real.exp 4 := by
    calc (25:ℝ) ≤ (27/10:ℝ)^4 := by norm_num
         _ ≤ (Real.exp 1)^4 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
         _ = _ := by rw [←Real.exp_nat_mul]; norm_num
  have hmed := he.trans ((Real.exp_le_exp.mpr (by nlinarith only [hnω] : ((m+1:ℕ):ℝ)*(2*(0:ℝ)^2-ω^2/8)≤-4)).trans
    (show Real.exp (-(4:ℝ))≤1/25 by rw [Real.exp_neg,←one_div]; exact one_div_le_one_div_of_le (by norm_num) hE))
  have hM : ‖(rootPoly z).eval ((a-a:ℝ):ℂ)‖ ≤ 1/25 := by
    simpa only [sub_self,rootPoly,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,norm_prod] using hmed
  have ht := v.shifted_primitive_exact hm0 ζ hζ hp.le hM
  change 1 ≤ ‖originProduct q a 1‖ + 1/25 + a^2*(∫ t in (0:ℝ)..1,t*directMajorant q a t) at ht
  linarith only [ht,hi,hP]

theorem EndpointViolation.compact_moderate_excludes_thirty {m : ℕ} (hm : 1000≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha6 : a≤6) (hμpos : 0<(mean (reciprocalFamily a ζ)).re)
    (hscale : 6*(mean (reciprocalFamily a ζ)).re ≤ a*secondMoment (reciprocalFamily a ζ))
    (hμsize : 30≤(m:ℝ)*(mean (reciprocalFamily a ζ)).re^2)
    (hωsize : 32≤((m+1:ℕ):ℝ)*(a*secondMoment (reciprocalFamily a ζ)/4)^2)
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4 ≤ (∑ j, |‖z j‖-1|)/((m:ℝ)+1)) : False := by
  have hf (j : Fin m) : 1<‖(a:ℂ)-ζ j‖ := by
    have h := v.outside (ζ j) (Polynomial.isRoot_of_mem_roots (by rw [←hζ]; simp))
    simpa only [v.mark_eq,dist_eq_norm] using h
  have hs := (secondMoment_reciprocal_lt_one (by omega : 0<m) a ζ hf).le
  exact v.compact_moderate_excludes_scaled hm ζ hζ ha6 hμpos hscale (by linarith only [hμsize])
    (by linarith only [hs,hμsize]) hωsize hdev

/-- Compact high-drift exclusion, combining the critical-point budget with
a quadratic decay estimate for the product with any one factor omitted. -/
theorem EndpointViolation.compact_moderate_excludes {m : ℕ} (hm : 1000≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha6 : a≤6) (hμpos : 0<(mean (reciprocalFamily a ζ)).re)
    (hscale : 6*(mean (reciprocalFamily a ζ)).re ≤ a*secondMoment (reciprocalFamily a ζ))
    (hμsize : 32≤(m:ℝ)*(mean (reciprocalFamily a ζ)).re^2)
    (hωsize : 32≤((m+1:ℕ):ℝ)*(a*secondMoment (reciprocalFamily a ζ)/4)^2)
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4 ≤ (∑ j, |‖z j‖-1|)/((m:ℝ)+1)) : False :=
  v.compact_moderate_excludes_thirty hm ζ hζ ha6 hμpos hscale (by linarith only [hμsize]) hωsize hdev

theorem EndpointViolation.compact_shifted_from_10pow11 {m : ℕ} (hm : 10^11≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/1000≤a) (ha6 : a≤6) (hdr : 1/50000≤(mean (reciprocalFamily a ζ)).re)
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4 ≤ (∑ j, |‖z j‖-1|)/((m:ℝ)+1)) : False := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let μ := (mean q).re
  have hp := v.radius_pos
  have hmR : (10:ℝ)^11 ≤ m := by exact_mod_cast hm
  have hs0 := QuadraticTangZhang.secondMoment_nonneg q
  have hsf : 1/(1+a)^2 ≤ s := by
    have lo := v.floor
    rw [← hζ,v.mark_eq] at lo
    simpa [s,q,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
      Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,←inv_pow] using lo
  have hs1 := (div_le_iff₀ (by positivity)).mp hsf
  have has : 1/1008 ≤ a*s := by
    have h2 : (1+a)^2 ≤ 1008*a := by nlinarith only [ha,mul_le_mul_of_nonneg_right ha6 hp.le]
    nlinarith only [hs1,mul_le_mul_of_nonneg_right h2 hs0]
  by_cases hscale : 6*μ ≤ a*s
  · apply v.compact_moderate_excludes (by omega) ζ hζ ha6 (lt_of_lt_of_le (by norm_num) hdr) hscale _ _ hdev
    · have h1 := mul_le_mul hmR (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/50000) hdr 2) (sq_nonneg _) (by norm_num)
      nlinarith only [h1]
    · change 32≤((m+1:ℕ):ℝ)*(a*s/4)^2
      push_cast
      have hw : (1:ℝ)/4032 ≤ a*s/4 := by linarith
      nlinarith only [mul_le_mul hmR (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/4032) hw 2)
        (sq_nonneg _) (by norm_num),sq_nonneg (a*s/4)]
  · apply v.compact_median_chord_excludes hm ζ hζ ha ha6 (d:=1/6200) (by norm_num) (by norm_num)
      (terminal_6200 hm) _ hdev
    change 1/6200 ≤ μ
    linarith only [hscale,has]

end Borcea
