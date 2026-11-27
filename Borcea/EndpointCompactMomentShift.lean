import Borcea.EndpointCompactSloped

namespace Borcea
open BorceaVariance

theorem EndpointViolation.compact_median_sloped_excludes {m : ℕ} (hm : 1000 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha6 : a ≤ 6) {d : ℝ} (hd : 0<d) (hdu : d≤1/4)
    (hrA : d≤a*secondMoment (reciprocalFamily a ζ)/2)
    {D : ℝ} (hD : 23≤D) (hU : D≤32)
    (hωsize : 500≤((m+1:ℕ):ℝ)*(a*secondMoment (reciprocalFamily a ζ)/4)^2 ∨
      (32≤D ∧ 32≤((m+1:ℕ):ℝ)*(a*secondMoment (reciprocalFamily a ζ)/4)^2))
    (hterm : let k := 1-d^2/(2*D)
      0≤k → k^m + min (a^2*(m:ℝ)) (2*a^2*secondMoment (reciprocalFamily a ζ)/d^2)*k^(m-1) + 4/((m:ℝ)*d^2) < 1/2) (hdr : d ≤ (mean (reciprocalFamily a ζ)).re)
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4 ≤ (∑ j, |‖z j‖-1|)/((m:ℝ)+1)) : False := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let r := d/s
  let ω := a*s/4
  let ε := a*s/D
  let h := a-ε
  let g := d^2/(2*D)
  let k := 1-g
  have hp := v.radius_pos
  have hm0 : 0<m := by omega
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm0
  have hs := QuadraticTangZhang.secondMoment_nonneg q
  have hsf : 1/(1+a)^2 ≤ s := by
    have lo := v.floor
    rw [← hζ,v.mark_eq] at lo
    simpa [s,q,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
      Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,←inv_pow] using lo
  have hs1 := (div_le_iff₀ (by positivity)).mp hsf
  have hspos : 0<s := lt_of_lt_of_le (by positivity) hsf
  have hqfar j : 1 < ‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hsu : s≤1 := (secondMoment_reciprocal_lt_one hm0 a ζ hqfar).le
  have hω : 0 ≤ ω := by dsimp [ω]; positivity
  have hDp : 0<D := by linarith
  have hε : 0<ε := by dsimp [ε]; positivity
  have heq : ε*D=a*s := div_mul_cancel₀ _ hDp.ne'
  have hue : ε≤a/23 := by nlinarith only [heq,mul_le_mul_of_nonneg_left hD hε.le,mul_le_mul_of_nonneg_left hsu hp.le]
  have hpos : 0<h := by dsimp [h]; linarith
  have h6 : h≤6 := by dsimp [h]; linarith
  have hsbound : a*s ≤ 2 := by
    have he := v.segment_factor_budget hm0 ζ hζ hp.le le_rfl
    have hj (j : Fin m) : a*‖q j‖^2 ≤ 1+‖1-(a:ℂ)*q j‖ := by
      have hq : ‖q j‖ ≤ 1 := by
        change ‖((a:ℂ)-ζ j)⁻¹‖≤1; rw [norm_inv]; exact inv_le_one_of_one_le₀ (hqfar j).le
      have htri := norm_sub_le (1:ℂ) (1-(a:ℂ)*q j)
      rw [sub_sub_cancel,norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le] at htri
      exact (mul_le_mul_of_nonneg_left (by nlinarith only [mul_le_mul_of_nonneg_left hq (norm_nonneg (q j))] : ‖q j‖^2≤‖q j‖) hp.le).trans htri
    have ht := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hj j)
    simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one,sum_sq_eq_card_mul_secondMoment hm0] at ht
    apply (mul_le_mul_iff_right₀ hmp).mp
    change ∑ j, ‖1-(a:ℂ)*q j‖ ≤ (m:ℝ) at he
    dsimp only [s]
    nlinarith only [ht,he]
  have hεsmall : ε ≤ 1/10 := by nlinarith only [heq,hsbound,mul_le_mul_of_nonneg_left hD hε.le]
  have hshift : ∏ j, ‖(ε:ℂ)-z j‖ ≤ 1/2 := by
    rcases hωsize with hlarge | ⟨h32,hnω⟩
    · have hmed := endpoint_median_shift_exp (by omega : 0<m+1) z v.total v.median hε.le hεsmall
        hω (by simpa only [Nat.cast_add,Nat.cast_one] using hdev)
      have hεω : 23*ε ≤ 4*ω := by dsimp only [ω]; nlinarith only [heq,mul_le_mul_of_nonneg_left hD hε.le]
      have hlarge' : 500≤((m+1:ℕ):ℝ)*ω^2 := hlarge
      have hg : ((m+1:ℕ):ℝ)*(2*ε^2-ω^2/16) ≤ -1 := by
        nlinarith only [hlarge',mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0≤23*ε) hεω 2)
          (Nat.cast_nonneg (α:=ℝ) (m+1))]
      apply hmed.trans ((Real.exp_le_exp.mpr hg).trans _)
      rw [Real.exp_neg,←inv_eq_one_div]
      exact inv_anti₀ (by norm_num : 0<(2:ℝ)) Real.exp_one_gt_two.le
    · apply endpoint_median_shift_half (by omega : 0<m+1) z v.total v.median hε.le hεsmall
        hω (by simpa only [Nat.cast_add,Nat.cast_one] using hdev) _ hnω
      dsimp only [ω]; nlinarith only [heq,mul_le_mul_of_nonneg_left h32 hε.le]
  have hprod : ‖(rootPoly z).eval ((a-h:ℝ):ℂ)‖ ≤ 1/2 := by
    rw [show a-h=ε by dsimp [h]; ring]
    simpa only [rootPoly,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,norm_prod] using hshift
  have hEnd : factorMean q a 1 ≤ 1 := by
    simpa only [factorMean,Complex.ofReal_one,mul_one,div_le_one hmp,q] using
      (show (∑ j, ‖1-(a:ℂ)*q j‖) ≤ m from v.segment_factor_budget hm0 ζ hζ hp.le le_rfl)
  have hd0 := hd
  have hr : 0<r := by dsimp [r]; positivity
  have hrsmall : r ≤ a/2 := by dsimp only [r]; rw [div_le_iff₀ hspos]; linarith only [hrA]
  have hrs : r*s=d := div_mul_cancel₀ _ hspos.ne'
  have hrd : r*d≤1 := by nlinarith only [mul_le_mul_of_nonneg_left hdu hr.le,hrsmall,ha6]
  have hh := compact_moment_chord hm0 q (r:=r) (ε:=ε) (d:=d) hd0
    hr hrd hrs.le hε.le (by linarith) (by linarith) hdr hEnd
  have hhg : ε*r*d/(2*a) = g := by dsimp [ε,r,g]; field_simp
  rw [hhg] at hh
  have hk0 := (factorMean_nonneg q h 1).trans hh.2
  have hsum := hterm hk0
  change k^m+min (a^2*(m:ℝ)) (2*a^2*s/d^2)*k^(m-1)+4/((m:ℝ)*d^2)<1/2 at hsum
  let b := h*d/2
  have hb : 0<b := by dsimp [b]; positivity
  have hb1 : b≤1 := by dsimp only [b]; nlinarith only [mul_le_mul h6 hdu hd.le (by norm_num : 0≤(6:ℝ))]
  have hq j : ‖q j‖ ≤ 1 := by
    change ‖((a:ℂ)-ζ j)⁻¹‖ ≤ 1; rw [norm_inv]; exact inv_le_one_of_one_le₀ (hqfar j).le
  have hi := inner_piecewise_integral (by omega : 2≤m) q hq h hb hb1 hk0 hh.1
  have hfirst : h^2*(1/(b^2*((m:ℝ)+1))) ≤ 4/((m:ℝ)*d^2) := by
    rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    dsimp only [b]; nlinarith only [sq_nonneg (h*d)]
  have hA : h^2≤a^2 := pow_le_pow_left₀ hpos.le (by dsimp [h]; linarith) 2
  have hlate := mul_le_mul_of_nonneg_right hA (mul_nonneg hmp.le (pow_nonneg hk0 (m-1)))
  have ht := v.shifted_primitive_test hm0 ζ hζ hpos.le hh.2 hprod
  change 1 ≤ k^m+1/2+h^2*(∫ t in (0:ℝ)..1,t*directMajorant q h t) at ht
  rcases le_total (a^2*(m:ℝ)) (2*a^2*s/d^2) with hchoices | hchoices
  · rw [min_eq_left hchoices] at hsum
    nlinarith only [ht,hsum,mul_le_mul_of_nonneg_left hi (sq_nonneg h),hfirst,hlate]
  · rw [min_eq_right hchoices] at hsum
    have hslope := compact_sloped_integral (by omega : 2≤m) q hq hp hpos (by dsimp [h]; linarith)
      hd hr hspos hrs rfl (by dsimp only [h]; linarith) (by linarith) hrd hb1 hdr hEnd
    dsimp only at hslope
    rw [show a-h=ε by dsimp only [h]; ring,hhg] at hslope
    change h^2*(∫ t in (0:ℝ)..1,t*directMajorant q h t) ≤ 4/((m:ℝ)*d^2)+(2*a^2*s/d^2)*k^(m-1) at hslope
    linarith only [ht,hsum,hslope]

theorem EndpointViolation.compact_median_relative_excludes {m : ℕ} (hm : 1000 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha6 : a ≤ 6) {d : ℝ} (hd : 0<d) (hdu : d≤1/100)
    (hrA : d≤a*secondMoment (reciprocalFamily a ζ)/2)
    {D : ℝ} (hD : 23≤D) (hU : D≤32)
    (hωsize : 500≤((m+1:ℕ):ℝ)*(a*secondMoment (reciprocalFamily a ζ)/4)^2 ∨
      (32≤D ∧ 32≤((m+1:ℕ):ℝ)*(a*secondMoment (reciprocalFamily a ζ)/4)^2))
    (hterm : let k := 1-d^2/(2*D)
      0≤k → k^m + a^2*((m:ℝ)*k^(m-1)) + 4/((m:ℝ)*d^2) < 1/2) (hdr : d ≤ (mean (reciprocalFamily a ζ)).re)
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4 ≤ (∑ j, |‖z j‖-1|)/((m:ℝ)+1)) : False := by
  apply v.compact_median_sloped_excludes hm ζ hζ ha6 hd (hdu.trans (by norm_num)) hrA hD hU hωsize _ hdr hdev
  dsimp only
  intro hk
  have h := hterm hk
  have hmin := mul_le_mul_of_nonneg_right (min_le_left (a^2*(m:ℝ)) (2*a^2*secondMoment (reciprocalFamily a ζ)/d^2))
    (pow_nonneg hk (m-1))
  nlinarith only [h,hmin]

theorem EndpointViolation.compact_median_adaptive_excludes {m : ℕ} (hm : 1000 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha6 : a ≤ 6) {d : ℝ} (hd : 0<d) (hdu : d≤1/100)
    (hrA : d≤a*secondMoment (reciprocalFamily a ζ)/2)
    (hωsize : 32≤((m+1:ℕ):ℝ)*(a*secondMoment (reciprocalFamily a ζ)/4)^2)
    (hdsize : 40≤(m:ℝ)*d^2)
    (hterm : 0≤1-d^2/64 → (1-d^2/64)^m ≤ 1/10 ∧ a^2*((m:ℝ)*(1-d^2/64)^(m-1)) ≤ 1/10) (hdr : d ≤ (mean (reciprocalFamily a ζ)).re)
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4 ≤ (∑ j, |‖z j‖-1|)/((m:ℝ)+1)) : False := by
  apply v.compact_median_relative_excludes hm ζ hζ ha6 hd hdu hrA (D:=32) (by norm_num) le_rfl
    (Or.inr ⟨le_rfl,hωsize⟩) _ hdr hdev
  dsimp only
  norm_num1 at *
  intro hk
  obtain ⟨h1,h2⟩ := hterm hk
  have hp : 0<(m:ℝ)*d^2 := by linarith
  have h3 : 4/((m:ℝ)*d^2) ≤ 1/10 := (div_le_iff₀ hp).mpr (by linarith)
  change (1-d^2/64)^m + a^2*((m:ℝ)*(1-d^2/64)^(m-1)) + 4/((m:ℝ)*d^2) < 1/2
  linarith

theorem EndpointViolation.compact_median_chord_excludes {m : ℕ} (hm : 10^11 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/1000 ≤ a) (ha6 : a ≤ 6) {d : ℝ} (hd : 1/50000≤d) (hdu : d≤1/6000)
    (hterm : 0≤1-d^2/64 → (m:ℝ)*(1-d^2/64)^(m-1)≤1/1000) (hdr : d ≤ (mean (reciprocalFamily a ζ)).re)
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4 ≤ (∑ j, |‖z j‖-1|)/((m:ℝ)+1)) : False := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  have hp := v.radius_pos
  have hmR : (10:ℝ)^11 ≤ m := by exact_mod_cast hm
  have hs := QuadraticTangZhang.secondMoment_nonneg q
  have hsf : 1/(1+a)^2 ≤ s := by
    have lo := v.floor
    rw [← hζ,v.mark_eq] at lo
    simpa [s,q,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
      Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,←inv_pow] using lo
  have hs1 := (div_le_iff₀ (by positivity)).mp hsf
  have has : 1/1008 ≤ a*s := by
    have h2 : (1+a)^2 ≤ 1008*a := by nlinarith only [ha,mul_le_mul_of_nonneg_right ha6 hp.le]
    nlinarith only [hs1,mul_le_mul_of_nonneg_right h2 hs]
  have hm0 : (1:ℝ)≤m := by linarith
  apply v.compact_median_adaptive_excludes (by omega) ζ hζ ha6 (lt_of_lt_of_le (by norm_num) hd) (by linarith) _ _ _ _ hdr hdev
  · change d≤a*s/2; linarith
  · change 32≤((m+1:ℕ):ℝ)*(a*s/4)^2
    push_cast
    have hw : (1:ℝ)/4032 ≤ a*s/4 := by linarith
    nlinarith only [mul_le_mul hmR (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/4032) hw 2)
      (sq_nonneg _) (by norm_num),sq_nonneg (a*s/4)]
  · nlinarith only [mul_le_mul hmR (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/50000) hd 2) (sq_nonneg _) (by norm_num)]
  · intro hk
    have h := hterm hk
    have hk1 : 1-d^2/64≤1 := sub_le_self _ (by positivity)
    have hp0 := pow_nonneg hk (m-1)
    exact ⟨((pow_le_pow_of_le_one hk hk1 (Nat.sub_le m 1)).trans
      ((le_mul_of_one_le_left hp0 hm0).trans h)).trans (by norm_num),
      (mul_le_mul (pow_le_pow_left₀ hp.le ha6 2) h (mul_nonneg (Nat.cast_nonneg m) hp0) (by norm_num)).trans (by norm_num)⟩

theorem EndpointViolation.compact_shifted_from_10pow13 {m : ℕ} (hm : 10^13 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/1000 ≤ a) (ha6 : a ≤ 6) (hdr : 1/50000 ≤ (mean (reciprocalFamily a ζ)).re)
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4 ≤ (∑ j, |‖z j‖-1|)/((m:ℝ)+1)) : False := by
  have hmR : (10:ℝ)^13 ≤ m := by exact_mod_cast hm
  exact v.compact_median_chord_excludes (by omega) ζ hζ ha ha6 (d:=1/50000) le_rfl (by norm_num)
    (fun hk => compact_terminal_from_gap (by omega) hk (g:=(1/50000)^2/64) (by norm_num)
      (by norm_num) (by linarith)) hdr hdev

end Borcea
