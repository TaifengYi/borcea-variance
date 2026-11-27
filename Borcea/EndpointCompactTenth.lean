import Borcea.EndpointCompactSplit

namespace Borcea
open BorceaVariance

private theorem compact_slope_tail {m : ℕ} {a s d N H : ℝ} (ha : 0<a) (hs : s≤1) (hd : 0<d)
    (hN : 100≤N) (hEN : N≤Real.exp H) (hEH : H≤((m-1:ℕ):ℝ)*(d^2/46))
    (hA : 2*a^2/d^2 ≤ 2/5*N) (hsize : 400≤(m:ℝ)*d^2) :
    let k := 1-d^2/(2*23)
    0≤k → k^m+min (a^2*(m:ℝ)) (2*a^2*s/d^2)*k^(m-1)+4/((m:ℝ)*d^2)<1/2 := by
  dsimp only; rw [show (2:ℝ)*23=46 by norm_num]
  let g := d^2/46
  let k := 1-g
  intro hk
  change 0≤k at hk
  have hbase : k ≤ Real.exp (-g) := by dsimp only [k]; linarith only [Real.add_one_le_exp (-g)]
  have h := pow_le_pow_left₀ hk hbase (m-1)
  rw [←Real.exp_nat_mul,mul_neg,Real.exp_neg] at h
  have hNp : 0<N := by linarith
  have hEL := hEN.trans (Real.exp_le_exp.mpr hEH)
  have hkN : k^(m-1) ≤ 1/N := h.trans (by rw [←one_div]; exact one_div_le_one_div_of_le hNp hEL)
  have hg : 0≤g := by dsimp [g]; positivity
  have ht := (pow_le_pow_of_le_one hk (sub_le_self _ hg) (Nat.sub_le m 1)).trans hkN
  have h1 : k^m ≤ 1/100 := ht.trans (one_div_le_one_div_of_le (by norm_num) hN)
  have hB : min (a^2*(m:ℝ)) (2*a^2*s/d^2) ≤ 2/5*N := (min_le_right _ _).trans
    ((div_le_div_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg a)]) (sq_nonneg d)).trans hA)
  have hprod := mul_le_mul hB hkN (pow_nonneg hk _) (by positivity : 0≤2/5*N)
  have h2 : min (a^2*(m:ℝ)) (2*a^2*s/d^2)*k^(m-1)≤2/5 := hprod.trans_eq (by field_simp)
  have h3 : 4/((m:ℝ)*d^2)≤1/100 := (div_le_iff₀ (by linarith only [hsize])).mpr (by linarith)
  change k^m+min (a^2*(m:ℝ)) (2*a^2*s/d^2)*k^(m-1)+4/((m:ℝ)*d^2)<1/2
  linarith only [h1,h2,h3]

theorem EndpointViolation.compact_tenth_high_drift {m : ℕ} (hm : 2200000≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6) (hμ : 0<(mean (reciprocalFamily a ζ)).re)
    (hμsize : 32≤(m:ℝ)*(mean (reciprocalFamily a ζ)).re^2)
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4 ≤ (∑ j, |‖z j‖-1|)/((m:ℝ)+1)) : False := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let μ := (mean q).re
  have hp := v.radius_pos
  have hmR : (2200000:ℝ)≤m := by exact_mod_cast hm
  have hs := QuadraticTangZhang.secondMoment_nonneg q
  have hsf : 1/(1+a)^2 ≤ s := by
    have lo := v.floor
    rw [← hζ,v.mark_eq] at lo
    simpa [s,q,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
      Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,←inv_pow] using lo
  have hs1 := (div_le_iff₀ (by positivity)).mp hsf
  have floor (k : ℝ) (hk : 0<k) (h : (1+a)^2≤k*a) : 1/k ≤ a*s :=
    (div_le_iff₀ hk).mpr (by nlinarith only [hs1,mul_le_mul_of_nonneg_right h hs])
  have has : 1/13≤a*s := by
    apply floor 13 (by norm_num)
    by_cases h1 : a≤1
    · nlinarith only [ha,mul_le_mul_of_nonneg_right h1 hp.le]
    · nlinarith only [le_of_not_ge h1,mul_le_mul_of_nonneg_right ha6 hp.le]
  have hω : 500≤((m+1:ℕ):ℝ)*(a*s/4)^2 := by
    push_cast
    have h : (1:ℝ)/52≤a*s/4 := by linarith only [has]
    nlinarith only [mul_le_mul hmR (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/52) h 2)
      (sq_nonneg _) (by norm_num),sq_nonneg (a*s/4)]
  by_cases hscale : 6*μ≤a*s
  · exact v.compact_moderate_excludes (by omega) ζ hζ ha6 hμ hscale hμsize (by linarith only [hω]) hdev
  have hfar j : 1 < ‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hsu : s≤1 := (secondMoment_reciprocal_lt_one (by omega) a ζ hfar).le
  by_cases hsmall : a≤1/5
  · have hA := floor (61/5) (by norm_num) (by nlinarith only [ha,mul_le_mul_of_nonneg_right hsmall hp.le])
    apply v.compact_median_sloped_excludes (by omega) ζ hζ ha6 (d:=1/74) (by norm_num) (by norm_num)
      (by change 1/74≤a*s/2; linarith only [hA]) (D:=23) le_rfl (by norm_num) (Or.inl hω) _
      (by change 1/74≤μ; linarith only [hscale,hA]) hdev
    apply compact_slope_tail hp hsu (by norm_num) (N:=1500) (H:=8) (by norm_num) _
      (by rw [Nat.cast_sub (by omega),Nat.cast_one]; linarith only [hmR])
      (by rw [div_le_iff₀ (by norm_num)]; nlinarith only [pow_le_pow_left₀ hp.le hsmall 2]) (by linarith only [hmR])
    calc
      (1500:ℝ) ≤ (27/10:ℝ)^8 := by norm_num
      _ ≤ (Real.exp 1)^8 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  · have hA : 1/9≤a*s := by
      apply floor 9 (by norm_num)
      by_cases h1 : a≤1
      · nlinarith only [le_of_not_ge hsmall,mul_le_mul_of_nonneg_right h1 hp.le]
      · nlinarith only [le_of_not_ge h1,mul_le_mul_of_nonneg_right ha6 hp.le]
    apply v.compact_median_sloped_excludes (by omega) ζ hζ ha6 (d:=1/55) (by norm_num) (by norm_num)
      (by change 1/55≤a*s/2; linarith only [hA]) (D:=23) le_rfl (by norm_num) (Or.inl hω) _
      (by change 1/55≤μ; linarith only [hscale,hA]) hdev
    apply compact_slope_tail hp hsu (by norm_num) (N:=1000000) (H:=15) (by norm_num) _
      (by rw [Nat.cast_sub (by omega),Nat.cast_one]; linarith only [hmR])
      (by rw [div_le_iff₀ (by norm_num)]; nlinarith only [pow_le_pow_left₀ hp.le ha6 2]) (by linarith only [hmR])
    calc
      (1000000:ℝ) ≤ (27/10:ℝ)^15 := by norm_num
      _ ≤ (Real.exp 1)^15 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num

theorem EndpointViolation.compact_shifted_from_8million {m : ℕ} (hm : 8000000≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6) (hdr : 1/500≤(mean (reciprocalFamily a ζ)).re)
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4 ≤ (∑ j, |‖z j‖-1|)/((m:ℝ)+1)) : False := by
  have hmR : (8000000:ℝ)≤m := by exact_mod_cast hm
  apply v.compact_tenth_high_drift (by omega) ζ hζ ha ha6 (lt_of_lt_of_le (by norm_num) hdr) _ hdev
  nlinarith only [mul_le_mul hmR (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/500) hdr 2) (sq_nonneg _) (by norm_num)]

theorem EndpointViolation.compact_shifted_from_3280000 {m : ℕ} (hm : 3280000≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6) (hdr : 1/320≤(mean (reciprocalFamily a ζ)).re)
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4 ≤ (∑ j, |‖z j‖-1|)/((m:ℝ)+1)) : False := by
  have hmR : (3280000:ℝ)≤m := by exact_mod_cast hm
  apply v.compact_tenth_high_drift (by omega) ζ hζ ha ha6 (lt_of_lt_of_le (by norm_num) hdr) _ hdev
  nlinarith only [mul_le_mul hmR (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/320) hdr 2) (sq_nonneg _) (by norm_num)]

theorem EndpointViolation.compact_shifted_from_2880000 {m : ℕ} (hm : 2880000≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6) (hdr : 1/300≤(mean (reciprocalFamily a ζ)).re)
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4 ≤ (∑ j, |‖z j‖-1|)/((m:ℝ)+1)) : False := by
  have hmR : (2880000:ℝ)≤m := by exact_mod_cast hm
  apply v.compact_tenth_high_drift (by omega) ζ hζ ha ha6 (lt_of_lt_of_le (by norm_num) hdr) _ hdev
  nlinarith only [mul_le_mul hmR (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/300) hdr 2) (sq_nonneg _) (by norm_num)]

end Borcea
