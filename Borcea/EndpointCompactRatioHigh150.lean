import Borcea.EndpointBridgeDeterminantShift
import Borcea.EndpointBridgeLogExclusion

namespace Borcea
open BorceaVariance

theorem EndpointViolation.compact_ratio_high_30000 {m : ℕ} (hm : 30000≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6)
    (hμ : (7/20)*a*secondMoment (reciprocalFamily a ζ)≤(mean (reciprocalFamily a ζ)).re)
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4 ≤ (∑ j, |‖z j‖-1|)/((m:ℝ)+1)) : False := by
  by_cases ha2 : a≤1/5
  · apply v.inner_positive_drift_30000 hm ha ha2 ζ hζ
    nlinarith only [hμ,mul_nonneg v.radius_pos.le (QuadraticTangZhang.secondMoment_nonneg (reciprocalFamily a ζ))]
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let d := min (1/4) ((7/20)*a*s)
  have h5 := le_of_not_ge ha2
  have hp := v.radius_pos
  have hmR : (30000:ℝ)≤m := by exact_mod_cast hm
  have hmr : (29999:ℝ)≤((m-1:ℕ):ℝ) := by exact_mod_cast (show 29999≤m-1 by omega)
  have hw := v.compact_outer_mass_floor (by omega) h5 ha6 ζ hζ
  change 1/7≤a*s ∧ 36/1000≤a^2*s ∧ (4/5≤s → 9/50≤a*s) at hw
  have hsf : 1/(1+a)^2≤s := by
    have h := v.floor; rw [←hζ,v.mark_eq] at h
    simpa [s,q,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
      Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,←inv_pow] using h
  have hs : 0<s := lt_of_lt_of_le (by positivity) hsf
  have hs49 : 1/49≤s := ((one_div_le_one_div_of_le (by positivity : 0<(1+a)^2)
    (pow_le_pow_left₀ (by linarith : 0≤1+a) (by linarith : 1+a≤7) 2)).trans' (by norm_num)).trans hsf
  have hfar j : 1<‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hs1 : s≤1 := (secondMoment_reciprocal_lt_one (by omega) a ζ hfar).le
  have hdu : d≤1/4 := min_le_left _ _
  have hdv : d≤7/20*a*s := min_le_right _ _
  have hdlo : 1/20≤d := le_min (by norm_num) (by linarith only [hw.1])
  have hd : 0<d := by linarith only [hdlo]
  have hdr := hdv.trans hμ
  have hds : d≤a*s/2 := by nlinarith only [hdv,mul_nonneg hp.le hs.le]
  have hsize : 75≤(m:ℝ)*d^2 := by
    nlinarith only [mul_le_mul hmR (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/20) hdlo 2) (by norm_num) (Nat.cast_nonneg (α:=ℝ) m)]
  have cost (ε : ℝ) (hε : ε=1/10 ∨ (ε=a*s/20 ∧ 4/5≤s)) :
      let g := ε*(d/s)*d/(2*(a-d/s))
      0≤g → g≤1 → (1-g)^m+(2*a^2*s/d^2)*(1-g)^(m-1)+4/((m:ℝ)*d^2)<1/2 := by
    let r := d/s
    let g := ε*r*d/(2*(a-r))
    dsimp only
    intro hg hg1
    change 0≤g at hg
    change g≤1 at hg1
    change (1-g)^m+_*(1-g)^(m-1)+_ < 1/2
    have hr := div_pos hd hs
    have hrs : r*s=d := div_mul_cancel₀ _ hs.ne'
    have hra : r≤a/2 := (div_le_iff₀ hs).mpr (by linarith only [hds])
    have hεlo : a*s/60≤ε := by
      rcases hε with h | ⟨h,_⟩
      · nlinarith only [h,ha6,mul_le_mul_of_nonneg_left hs1 hp.le]
      · nlinarith only [h,mul_nonneg hp.le hs.le]
    have finish (N H : ℝ) (hN : 50≤N) (he : N≤Real.exp H)
        (hH : H≤((m-1:ℕ):ℝ)*g) (hA : 2*a^2*s/d^2 ≤ 2/5*N) :
        (1-g)^m+(2*a^2*s/d^2)*(1-g)^(m-1)+4/((m:ℝ)*d^2)<1/2 := by
      have hN0 : 0<N := by linarith
      have hbase := sub_nonneg.mpr hg1
      have hpow := compact_pow_le_reciprocal hg hg1 hN0 he hH
      have hp' := (pow_le_pow_of_le_one hbase (sub_le_self _ hg) (Nat.sub_le m 1)).trans hpow
      have ht := mul_le_mul hA hpow (pow_nonneg hbase _) (by positivity : 0≤2/5*N)
      rw [show (2/5*N)*(1/N)=2/5 by field_simp] at ht
      have hlow := hp'.trans (one_div_le_one_div_of_le (by norm_num : 0<(50:ℝ)) hN)
      have hearly : 4/((m:ℝ)*d^2)≤3/50 := (div_le_iff₀ (by linarith only [hsize])).mpr (by linarith only [hsize])
      linarith only [hlow,ht,hearly]
    have hexp : (4000:ℝ)≤Real.exp 9 := (by norm_num : (4000:ℝ)≤(27/10)^9).trans (compact_exp_nat_floor 9)
    rcases le_total (1/4:ℝ) ((7/20)*a*s) with hc | hc
    · have hdEq : d=1/4 := min_eq_left hc
      have hgl : d^2/120≤g := by
        dsimp only [g]
        rw [le_div_iff₀ (by linarith only [hra,hp] : 0<2*(a-r))]
        have h := mul_le_mul_of_nonneg_right hεlo (mul_nonneg hr.le hd.le)
        change a*s/60*(r*d)≤ε*(r*d) at h
        nlinarith only [h,congrArg (fun x : ℝ => a*d*x) hrs,mul_nonneg (sq_nonneg d) hr.le]
      refine finish 4000 9 (by norm_num) hexp ?_ ?_
      · rw [hdEq] at hgl
        nlinarith only [mul_le_mul hmr hgl (by norm_num) (Nat.cast_nonneg (α:=ℝ) (m-1))]
      · rw [div_le_iff₀ (sq_pos_of_pos hd),hdEq]
        nlinarith only [mul_le_mul_of_nonneg_left hs1 (sq_nonneg a),pow_le_pow_left₀ hp.le ha6 2]
    · have hdEq : d=7/20*a*s := min_eq_right hc
      have hrEq : r=7/20*a := by dsimp only [r]; rw [hdEq,mul_div_cancel_right₀ _ hs.ne']
      have hgEq : g=(7/26)*ε*d := by
        dsimp only [g]; rw [hrEq]; field_simp; ring
      have bound (N : ℝ) (hb : 2≤(2/5)*N*(7/20)^2*s) : 2*a^2*s/d^2≤2/5*N := by
        rw [div_le_iff₀ (sq_pos_of_pos hd),hdEq]
        nlinarith only [mul_le_mul_of_nonneg_left hb (mul_nonneg (sq_nonneg a) hs.le)]
      rcases hε with h | ⟨h,hS⟩
      · refine finish 4000 9 (by norm_num) hexp ?_ ?_
        · rw [hgEq,h]
          nlinarith only [mul_le_mul hmr hdlo (by norm_num) (Nat.cast_nonneg (α:=ℝ) (m-1))]
        · apply bound; linarith only [hs49]
      · have hL := hw.2.2 hS
        have he : (86:ℝ)≤Real.exp (9/2) := le_trans (by norm_num) (exp_lower_quadratic_after_nat 4 (by norm_num))
        refine finish 86 (9/2) (by norm_num) he ?_ ?_
        · have hG : g=d^2/26 := by rw [hgEq,h,hdEq];ring
          rw [hG]
          have hdL : 63/1000≤d := by rw [hdEq]; linarith only [hL]
          nlinarith only [mul_le_mul hmr (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤63/1000) hdL 2) (by norm_num) (Nat.cast_nonneg (α:=ℝ) (m-1))]
        · apply bound; linarith only [hS]
  by_cases hsmall : s≤4/5
  · exact v.compact_determinant_shift (by omega) ζ hζ h5 ha6 hd hdu hds hdr hsmall (cost _ (Or.inl rfl))
  · have hω : 32≤((m+1:ℕ):ℝ)*(a*s/4)^2 := by
      push_cast
      have hL : 9/200≤a*s/4 := by linarith only [hw.2.2 (le_of_not_ge hsmall)]
      nlinarith only [mul_le_mul (by linarith only [hmR] : (30000:ℝ)≤(m:ℝ)+1)
        (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤9/200) hL 2) (by norm_num) (by positivity)]
    exact v.compact_sharp_shift (by omega) ζ hζ ha6 hd hdu hds hdr hω hdev (cost _ (Or.inr ⟨rfl,le_of_not_ge hsmall⟩))

theorem EndpointViolation.compact_ratio_high_90000 {m : ℕ} (hm : 90000≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6)
    (hμ : (7/20)*a*secondMoment (reciprocalFamily a ζ)≤(mean (reciprocalFamily a ζ)).re)
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4 ≤ (∑ j, |‖z j‖-1|)/((m:ℝ)+1)) : False := by
  exact v.compact_ratio_high_30000 (by omega) ζ hζ ha ha6 hμ hdev

theorem EndpointViolation.compact_ratio_high_150000 {m : ℕ} (hm : 150000≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6)
    (hμ : (7/20)*a*secondMoment (reciprocalFamily a ζ)≤(mean (reciprocalFamily a ζ)).re)
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4 ≤ (∑ j, |‖z j‖-1|)/((m:ℝ)+1)) : False :=
  v.compact_ratio_high_90000 (by omega) ζ hζ ha ha6 hμ hdev

end Borcea
