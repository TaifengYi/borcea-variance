import Borcea.EndpointBridgeLog6000
import Borcea.EndpointBridgeHigh10000
import Borcea.EndpointBridgeMedianDeterminant

namespace Borcea
open BorceaVariance

theorem EndpointViolation.compact_ratio_high_6000 {m : ℕ} (hm : 6000≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6)
    (hμ : (7/20)*a*secondMoment (reciprocalFamily a ζ)≤(mean (reciprocalFamily a ζ)).re)
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4 ≤ (∑ j, |‖z j‖-1|)/((m:ℝ)+1)) : False := by
  by_cases big : 10000≤m
  · exact v.compact_ratio_high_10000 big ζ hζ ha ha6 hμ hdev
  have hlo : a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re := by
    nlinarith only [hμ,mul_nonneg v.radius_pos.le (QuadraticTangZhang.secondMoment_nonneg (reciprocalFamily a ζ))]
  by_cases ha2 : a≤1/5
  · exact v.inner_positive_drift_6000 (by omega) ha ha2 ζ hζ hlo
  by_cases hA : a≤38/100
  · exact v.outer_log_6000 hm (by omega) (le_of_not_ge ha2) hA ζ hζ hlo (Or.inr (Or.inr hμ))
  have ha3 := le_of_not_ge hA
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let d := min (1/4) ((7/20)*a*s)
  have h5 := le_of_not_ge ha2
  have hp := v.radius_pos
  have hmR : (6000:ℝ)≤m := by exact_mod_cast hm
  have hmr : (5999:ℝ)≤((m-1:ℕ):ℝ) := by exact_mod_cast (show 5999≤m-1 by omega)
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
  have hEnd : factorMean q a 1≤1 := by
    have hmpos : 0<(m:ℝ) := by positivity
    simpa only [factorMean,Complex.ofReal_one,mul_one,div_le_one hmpos,q] using
      (show (∑j, ‖1-(a:ℂ)*q j‖)≤m from v.segment_factor_budget (by omega) ζ hζ hp.le le_rfl)
  have has2 := FiniteExclusions.scaled_secondMoment_le_one_add_factor (by omega) a hp.le ζ (fun j => (hfar j).le) hEnd
  change a*s≤1+1 at has2
  have hdu : d≤1/4 := min_le_left _ _
  have hdv : d≤7/20*a*s := min_le_right _ _
  have hdlo : 1/20≤d := le_min (by norm_num) (by linarith only [hw.1])
  have hd : 0<d := by linarith only [hdlo]
  have hdr := hdv.trans hμ
  have hds : d≤a*s/2 := by nlinarith only [hdv,mul_nonneg hp.le hs.le]
  have cost (ε C : ℝ) (hε : (ε=1/10 ∧ C=99/100) ∨ (ε=a*s/20 ∧ 239/250≤s ∧ C=1/2)) :
      let g := ε*(d/s)*d/(2*(a-d/s))
      0≤g → g≤1 → (1-g)^m+(2*a^2*s/d^2)*(1-g)^(m-1)+4/((m:ℝ)*d^2)<C := by
    let r := d/s
    let g := ε*r*d/(2*(a-r))
    dsimp only
    intro hg hg1
    change 0≤g at hg
    change g≤1 at hg1
    change (1-g)^m+_*(1-g)^(m-1)+_ < C
    have hr := div_pos hd hs
    have hrs : r*s=d := div_mul_cancel₀ _ hs.ne'
    have hra : r≤a/2 := (div_le_iff₀ hs).mpr (by linarith only [hds])
    have hεlo : a*s/20≤ε := by
      rcases hε with ⟨h,_⟩ | ⟨h,_,_⟩ <;> linarith only [h,has2]
    have early (d₀ : ℝ) (h₀ : 0<d₀) (h : d₀≤d) : 4/((m:ℝ)*d^2) ≤ 4/(6000*d₀^2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul hmR (pow_le_pow_left₀ h₀.le h 2) (sq_nonneg _) (Nat.cast_nonneg _))
    have finish (N H B E : ℝ) (hN : 0<N) (he : N≤Real.exp H)
        (hH : H≤((m-1:ℕ):ℝ)*g) (hA : 2*a^2*s/d^2 ≤ B*N)
        (hB : 0≤B) (hE : 4/((m:ℝ)*d^2)≤E) (budget : 1/N+B+E<C) :
        (1-g)^m+(2*a^2*s/d^2)*(1-g)^(m-1)+4/((m:ℝ)*d^2)<C := by
      have hbase := sub_nonneg.mpr hg1
      have hpow := compact_pow_le_reciprocal hg hg1 hN he hH
      have hp' := (pow_le_pow_of_le_one hbase (sub_le_self _ hg) (Nat.sub_le m 1)).trans hpow
      have ht := mul_le_mul hA hpow (pow_nonneg hbase _) (mul_nonneg hB hN.le)
      rw [show (B*N)*(1/N)=B by field_simp] at ht
      linarith only [ht,hE,budget,hp']
    rcases le_total (1/4:ℝ) ((7/20)*a*s) with hc | hc
    · have hdEq : d=1/4 := min_eq_left hc
      have hgl : d^2/40≤g := by
        dsimp only [g]
        rw [le_div_iff₀ (by linarith only [hra,hp] : 0<2*(a-r))]
        have h := mul_le_mul_of_nonneg_right hεlo (mul_nonneg hr.le hd.le)
        change a*s/20*(r*d)≤ε*(r*d) at h
        nlinarith only [h,congrArg (fun x : ℝ => a*d*x) hrs,mul_nonneg (sq_nonneg d) hr.le]
      refine finish 4000 9 (3/10) (4/(6000*(1/4)^2)) (by norm_num)
        ((by norm_num : (4000:ℝ)≤(27/10)^9).trans (compact_exp_nat_floor 9)) ?_ ?_ ?_ ?_ ?_
      · rw [hdEq] at hgl
        nlinarith only [mul_le_mul hmr hgl (by norm_num) (Nat.cast_nonneg (α:=ℝ) (m-1))]
      · rw [div_le_iff₀ (sq_pos_of_pos hd),hdEq]
        nlinarith only [mul_le_mul_of_nonneg_left hs1 (sq_nonneg a),pow_le_pow_left₀ hp.le ha6 2]
      · norm_num
      · exact early _ (by norm_num) hdEq.ge
      · rcases hε with ⟨_,rfl⟩|⟨_,_,rfl⟩ <;> norm_num
    · have hdEq : d=7/20*a*s := min_eq_right hc
      have hrEq : r=7/20*a := by dsimp only [r]; rw [hdEq,mul_div_cancel_right₀ _ hs.ne']
      have hgEq : g=(7/26)*ε*d := by dsimp only [g]; rw [hrEq]; field_simp; ring
      have bound (N B : ℝ) (hb : 2≤B*N*(7/20)^2*s) : 2*a^2*s/d^2≤B*N := by
        rw [div_le_iff₀ (sq_pos_of_pos hd),hdEq]
        nlinarith only [mul_le_mul_of_nonneg_left hb (mul_nonneg (sq_nonneg a) hs.le)]
      rcases hε with ⟨h,rfl⟩ | ⟨h,hS,rfl⟩
      · refine finish 2500 8 (1/3) (4/(6000*(1/20)^2)) (by norm_num)
          (le_trans (by norm_num) (exp_lower_quadratic_after_nat 8 (by norm_num : (8:ℝ)≤8))) ?_ ?_ ?_ ?_ ?_
        · rw [hgEq,h]
          nlinarith only [mul_le_mul hmr hdlo (by norm_num) (Nat.cast_nonneg (α:=ℝ) (m-1))]
        · apply bound; linarith only [hs49]
        · norm_num
        · exact early _ (by norm_num) hdlo
        · norm_num
      · have hdL : 127/1000≤d := by
          rw [hdEq]; nlinarith only [mul_le_mul ha3 hS (by norm_num) hp.le]
        have hG : g=d^2/26 := by rw [hgEq,h,hdEq];ring
        refine finish 40 (371/100) (43/100) (4/(6000*(127/1000)^2)) (by norm_num)
          (by
            have hx := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤371/100) 10
            norm_num [Finset.sum_range_succ,Nat.factorial] at hx
            linarith only [hx]) ?_ ?_ ?_ ?_ ?_
        · rw [hG]
          nlinarith only [mul_le_mul hmr (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤127/1000) hdL 2)
            (by norm_num) (Nat.cast_nonneg (α:=ℝ) (m-1))]
        · apply bound; linarith only [hS]
        · norm_num
        · exact early _ (by norm_num) hdL
        · norm_num
  by_cases hsmall : s≤239/250
  · exact v.compact_median_determinant_shift (by omega) ζ hζ h5 ha6 hd hdu hds hdr hsmall (cost _ _ (Or.inl ⟨rfl,rfl⟩))
  · have hω : 32≤((m+1:ℕ):ℝ)*(a*s/4)^2 := by
      push_cast
      have hL : 9/100≤a*s/4 := by nlinarith only [mul_le_mul ha3 (le_of_not_ge hsmall) (by norm_num) hp.le]
      nlinarith only [mul_le_mul (by linarith only [hmR] : (6000:ℝ)≤(m:ℝ)+1)
        (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤9/100) hL 2) (by norm_num) (by positivity)]
    exact v.compact_sharp_shift (by omega) ζ hζ ha6 hd hdu hds hdr hω hdev (cost _ _ (Or.inr ⟨rfl,le_of_not_ge hsmall,rfl⟩))

end Borcea
