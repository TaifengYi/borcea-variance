import Borcea.EndpointCompactCutoff
import Borcea.EndpointMedianShift

namespace Borcea
open BorceaVariance

theorem compact_terminal_from_gap {m : ℕ} (hm : 1≤m) {k g : ℝ} (hk : 0≤k)
    (hgap : g ≤ 1-k) (hg : 1/(3*10^15) ≤ g) (hgm : 60 ≤ (m:ℝ)*g) :
    (m:ℝ)*k^(m-1) ≤ 1/1000 := by
  have hgp : 0 < g := lt_of_lt_of_le (by norm_num) hg
  have hg1 : g ≤ 1 := by linarith
  have hmp : 0 ≤ (m:ℝ) := by positivity
  have hbase : k ≤ Real.exp (-g) := by linarith only [hgap,Real.add_one_le_exp (-g)]
  have hp := pow_le_pow_left₀ hk hbase (m-1)
  rw [← Real.exp_nat_mul,mul_neg,Real.exp_neg] at hp
  apply (mul_le_mul_of_nonneg_left hp hmp).trans
  rw [← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have hscale : (10:ℝ)^20 ≤ Real.exp 50 := by
    calc
      _ ≤ (8/3:ℝ)^50 := by norm_num
      _ ≤ (Real.exp 1)^50 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hs : 50 + (m:ℝ)*g/10 ≤ ((m-1:ℕ):ℝ)*g := by
    rw [Nat.cast_sub hm,Nat.cast_one]
    nlinarith only [hgm,hg1]
  have he := mul_le_mul hscale (Real.add_one_le_exp ((m:ℝ)*g/10))
    (by positivity : 0≤(m:ℝ)*g/10+1) (Real.exp_pos _).le
  rw [←Real.exp_add] at he
  nlinarith only [he.trans (Real.exp_le_exp.mpr hs), mul_le_mul_of_nonneg_left hg hmp,hmp]

theorem EndpointViolation.compact_terminal_excludes {m : ℕ} (hm : 10^11 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {h k : ℝ} (hpos : 0<h) (h6 : h≤6) (hg1 : k≤1) (ht : (m:ℝ)*k^(m-1) ≤ 1/1000) (he : factorMean (reciprocalFamily a ζ) h 1≤k)
    (shape : ∀ t ∈ Set.Icc (0:ℝ) 1, factorMean (reciprocalFamily a ζ) h t ≤ 1-h*(1/50000)/2*t ∨
      factorMean (reciprocalFamily a ζ) h t ≤ k)
    (hM : ‖(rootPoly z).eval ((a-h:ℝ):ℂ)‖ ≤ 1/2) : False := by
  let q := reciprocalFamily a ζ
  let d : ℝ := 1/50000
  let b := h*d/2
  have hm0 : 0<m := by omega
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm0
  have hmR : (10:ℝ)^11 ≤ m := by exact_mod_cast hm
  have hk0 : 0 ≤ k := (factorMean_nonneg q h 1).trans he
  have hq j : ‖q j‖ ≤ 1 := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    have hfar := v.outside _ (Polynomial.isRoot_of_mem_roots hj)
    change ‖((a:ℂ)-ζ j)⁻¹‖ ≤ 1
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (by simpa only [v.mark_eq,dist_eq_norm] using hfar.le)
  have hpow : k^m ≤ 1/1000 := (pow_le_pow_of_le_one hk0 hg1 (Nat.sub_le m 1)).trans
    ((le_mul_of_one_le_left (pow_nonneg hk0 _) (by linarith : 1 ≤ (m:ℝ))).trans ht)
  have hb : 0 < b := by dsimp [b,d]; positivity
  have hb1 : b≤1 := by dsimp [b,d]; linarith
  have hi := inner_piecewise_integral (by omega : 2≤m) q hq h hb hb1 hk0 shape
  have hfirst : h^2*(1/(b^2*((m:ℝ)+1))) ≤ 1/10 := by
    rw [mul_one_div,div_le_iff₀ (by positivity)]
    dsimp [b,d]
    nlinarith only [mul_le_mul_of_nonneg_right hmR (sq_nonneg h),sq_nonneg h]
  have hlate : h^2*((m:ℝ)*k^(m-1)) ≤ 36/1000 := by
    have h := mul_le_mul (pow_le_pow_left₀ hpos.le h6 2) ht (mul_nonneg hmp.le (pow_nonneg hk0 _))
      (by norm_num : 0≤(6:ℝ)^2)
    linarith only [h]
  have hI := mul_le_mul_of_nonneg_left hi (sq_nonneg h)
  have htest := v.shifted_primitive_test hm0 ζ hζ hpos.le he hM
  change 1 ≤ k^m+1/2+h^2*(∫ t in (0:ℝ)..1,t*directMajorant q h t) at htest
  nlinarith only [htest,hpow,hI,hfirst,hlate]

theorem EndpointViolation.compact_gap_excludes {m : ℕ} (hm : 10^11 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {h k g : ℝ} (hpos : 0<h) (h6 : h≤6) (hg : 1/(3*10^15)≤g) (hgm : 60≤(m:ℝ)*g)
    (hgap : g≤1-k) (he : factorMean (reciprocalFamily a ζ) h 1≤k)
    (shape : ∀ t ∈ Set.Icc (0:ℝ) 1, factorMean (reciprocalFamily a ζ) h t ≤ 1-h*(1/50000)/2*t ∨
      factorMean (reciprocalFamily a ζ) h t ≤ k)
    (hM : ‖(rootPoly z).eval ((a-h:ℝ):ℂ)‖ ≤ 1/2) : False := by
  have hk0 := (factorMean_nonneg (reciprocalFamily a ζ) h 1).trans he
  exact v.compact_terminal_excludes hm ζ hζ hpos h6 (by linarith)
    (compact_terminal_from_gap (by omega : 1≤m) hk0 hgap hg hgm) he shape hM

/-- The positive-drift estimate only requires a small product at a relative
shift and a lower bound for the degree times that shift. -/
theorem EndpointViolation.compact_shift_excludes {m : ℕ} (hm : 10^11 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/1000 ≤ a) (ha6 : a ≤ 6) (hdr : 1/50000 ≤ (mean (reciprocalFamily a ζ)).re)
    {D : ℝ} (hD : 32 ≤ D) (hD1 : D ≤ 600000) (hsize : 3*10^11*D ≤ (m:ℝ))
    (hshift : ∏ j, ‖((a/D:ℝ):ℂ)-z j‖ ≤ 1/2) : False := by
  let q := reciprocalFamily a ζ
  let d : ℝ := 1/50000
  let ε := a/D
  let h := a-ε
  let b := h*d/2
  let g := 1/(5000000000*D)
  let k := 1-g
  have hp := v.radius_pos
  have hm0 : 0<m := by omega
  have hmp : 0 < (m:ℝ) := by exact_mod_cast hm0
  have hmR : (10:ℝ)^11 ≤ m := by exact_mod_cast hm
  have hDp : 0 < D := by linarith
  have hε : 0 < ε := div_pos hp hDp
  have hεa : ε ≤ a/2 := by
    dsimp only [ε]; rw [div_le_iff₀ hDp]
    nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr hD),hp]
  have hpos : 0 < h := by dsimp [h]; linarith
  have h6 : h ≤ 6 := by dsimp [h]; linarith
  have hgd : ε*d^2/(2*a)=g := by dsimp [ε,d,g]; field_simp; ring
  have hqfar j : 1 < ‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hq j : ‖q j‖ ≤ 1 := by
    change ‖((a:ℂ)-ζ j)⁻¹‖ ≤ 1; rw [norm_inv]; exact inv_le_one_of_one_le₀ (hqfar j).le
  have hM : ‖(rootPoly z).eval ((a-h:ℝ):ℂ)‖ ≤ 1/2 := by
    rw [show a-h=ε by dsimp [h]; ring]
    simpa only [rootPoly,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,norm_prod] using hshift
  have hEnd : factorMean q a 1 ≤ 1 := by
    simpa only [factorMean,Complex.ofReal_one,mul_one,div_le_one hmp,q] using
      (show (∑ j, ‖1-(a:ℂ)*q j‖) ≤ m from v.segment_factor_budget hm0 ζ hζ hp.le le_rfl)
  have ⟨shape,he⟩ := compact_drift_shape hm0 q (ε:=ε) (d:=d) (by norm_num [d]) (by norm_num [d])
    hε.le (by dsimp [d]; linarith) (by linarith) hdr (secondMoment_reciprocal_lt_one hm0 a ζ hqfar).le
    hEnd (by dsimp [d]; linarith)
  rw [hgd] at shape he
  have hk0 : 0 ≤ k := (factorMean_nonneg q h 1).trans he
  have hgl : 1/(3*10^15) ≤ g := by
    dsimp only [g]; apply one_div_le_one_div_of_le (by positivity); linarith
  have hgm : 60 ≤ (m:ℝ)*g := by
    dsimp only [g]; rw [mul_one_div,le_div_iff₀ (by positivity)]; linarith
  exact v.compact_gap_excludes hm ζ hζ hpos h6 hgl hgm
    (by dsimp only [k]; linarith : g ≤ 1-k) he shape hM

private theorem compact_fourth {a : ℝ} (ha : 1/1000 ≤ a) (ha6 : a ≤ 6) :
    (1+a)^4 ≤ 1100*a := by
  have h0 : 0 ≤ 1+a := by linarith
  by_cases h1 : a ≤ 1/100
  · nlinarith only [ha,pow_le_pow_left₀ h0 (by linarith : 1+a ≤ 1+1/100) 4]
  by_cases h2 : a ≤ 1
  · by_cases h : a ≤ 1/2
    · nlinarith only [le_of_not_ge h1,pow_le_pow_left₀ h0 (by linarith : 1+a ≤ 3/2) 4]
    · nlinarith only [le_of_not_ge h,pow_le_pow_left₀ h0 (by linarith : 1+a ≤ 2) 4]
  by_cases h3 : a ≤ 3
  · nlinarith only [le_of_not_ge h2,pow_le_pow_left₀ h0 (by linarith : 1+a ≤ 4) 4]
  nlinarith only [le_of_not_ge h3,pow_le_pow_left₀ h0 (by linarith : 1+a ≤ 7) 4]

theorem EndpointViolation.compact_shifted_from_2e17 {m : ℕ} (hm : 2*10^17 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/1000 ≤ a) (ha6 : a ≤ 6) (hdr : 1/50000 ≤ (mean (reciprocalFamily a ζ)).re)
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4 ≤ (∑ j, |‖z j‖-1|)/((m:ℝ)+1)) : False := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let ω := a*s/4
  have hp := v.radius_pos
  have hmR : 2*(10:ℝ)^17 ≤ m := by exact_mod_cast hm
  have hs := QuadraticTangZhang.secondMoment_nonneg q
  have hsf : 1/(1+a)^2 ≤ s := by
    have lo := v.floor
    rw [← hζ,v.mark_eq] at lo
    simpa [s,q,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
      Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,←inv_pow] using lo
  have hs1 := (div_le_iff₀ (by positivity)).mp hsf
  have hs2 := pow_le_pow_left₀ zero_le_one hs1 2
  have h4 := mul_le_mul_of_nonneg_right (compact_fourth ha ha6) (sq_nonneg s)
  have hbig : 32*(a/600000) ≤ ω^2 := by
    dsimp only [ω]; nlinarith only [mul_le_mul_of_nonneg_left hs2 hp.le,mul_le_mul_of_nonneg_left h4 hp.le,hp]
  have hω : 0 ≤ ω := by dsimp [ω,s]; positivity
  have hsize : 32 ≤ (((m+1:ℕ):ℝ))*ω^2 := by
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hmR (sq_nonneg ω),hbig,ha,sq_nonneg ω]
  apply v.compact_shift_excludes (by omega) ζ hζ ha ha6 hdr (D:=600000) (by norm_num) (by norm_num)
    (by linarith)
  exact endpoint_shifted_product (by omega : 0<m+1) z v.total (by positivity) (by linarith)
    hω (by simpa only [Nat.cast_add,Nat.cast_one] using hdev) hbig hsize

/-- The linear median shift gives uniform high-drift exclusion for the
compact annulus. -/
theorem EndpointViolation.compact_shifted_from_5e14 {m : ℕ} (hm : 5*10^14 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/1000 ≤ a) (ha6 : a ≤ 6) (hdr : 1/50000 ≤ (mean (reciprocalFamily a ζ)).re)
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4 ≤ (∑ j, |‖z j‖-1|)/((m:ℝ)+1)) : False := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let ω := a*s/4
  have hp := v.radius_pos
  have hmR : 5*(10:ℝ)^14 ≤ m := by exact_mod_cast hm
  have hs := QuadraticTangZhang.secondMoment_nonneg q
  have hsf : 1/(1+a)^2 ≤ s := by
    have lo := v.floor
    rw [← hζ,v.mark_eq] at lo
    simpa [s,q,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
      Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,←inv_pow] using lo
  have hs1 := (div_le_iff₀ (by positivity)).mp hsf
  have h49 : (1+a)^2 ≤ 49 := by nlinarith only [mul_nonneg (sub_nonneg.mpr ha6) (show 0≤8+a by linarith)]
  have hlo : 1/49 ≤ s := by nlinarith only [hs1,mul_le_mul_of_nonneg_right h49 hs]
  have hshift : 8*(a/1600) ≤ ω := by dsimp only [ω]; nlinarith only [mul_le_mul_of_nonneg_left hlo hp.le,hp]
  have hω : 0 ≤ ω := by dsimp [ω,s]; positivity
  have hlo' : (1:ℝ)/200000 ≤ ω := by
    dsimp only [ω]; nlinarith only [mul_le_mul ha hlo (by norm_num : 0≤(1/49:ℝ)) hp.le,ha,hlo]
  have hsize : 32 ≤ (((m+1:ℕ):ℝ))*ω^2 := by
    push_cast
    nlinarith only [mul_le_mul hmR (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/200000) hlo' 2)
      (sq_nonneg _) (by norm_num),sq_nonneg ω]
  apply v.compact_shift_excludes (by omega) ζ hζ ha ha6 hdr (D:=1600) (by norm_num) (by norm_num)
    (by linarith)
  apply endpoint_median_shift_half (by omega : 0<m+1) z v.total v.median (by positivity) (by linarith)
    hω (by simpa only [Nat.cast_add,Nat.cast_one] using hdev) hshift hsize

end Borcea
