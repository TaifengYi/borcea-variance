import Borcea.EndpointBridgeHigh3000
import Borcea.EndpointBridgeSharpBoundary

namespace Borcea
open BorceaVariance

private theorem EndpointViolation.wide_second_moment_shift {m : ℕ} (hm : 2300≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {ε : ℝ} (he : 0≤ε) (he1 : ε≤3/20) (hs : secondMoment (reciprocalFamily a ζ)≤239/250) :
    (m:ℝ)*‖(rootPoly z).eval (ε:ℂ)‖ ≤ ‖(rootPoly z).derivative.eval (z i)‖*(1/100) := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let D := ‖(rootPoly z).derivative.eval (z i)‖
  have hn : 0<(m:ℝ)+1 := by positivity
  have hm0 : 0<m := by omega
  have hmR : (2300:ℝ)≤m := by exact_mod_cast hm
  have hD : 0<D := norm_pos_iff.mpr v.simple
  have h := reciprocal_second_moment_lower (by omega : 2≤m+1) z (z i)
  rw [←hζ] at h
  have hpow : (((m:ℝ)+1)/D)^2≤s^m := by
    conv_rhs at h => rw [v.mark_eq]
    simpa [s,q,D,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,
      Complex.normSq_eq_norm_sq,List.map_ofFn,List.sum_ofFn,Function.comp_def,dist_eq_norm,inv_pow,div_pow] using h
  have hrec : ((m:ℝ)+1)/D ≤ (Real.sqrt s)^m := by
    apply (sq_le_sq₀ (div_nonneg hn.le hD.le) (pow_nonneg (Real.sqrt_nonneg _) _)).mp
    rw [← pow_mul,Nat.mul_comm m 2,pow_mul,Real.sq_sqrt (QuadraticTangZhang.secondMoment_nonneg q)]
    exact hpow
  have hroot : Real.sqrt s≤489/500 := (Real.sqrt_le_left (by norm_num)).mpr (by change s≤239/250 at hs; linarith only [hs])
  have hsmall : Real.sqrt s≤Real.exp (-(11/500:ℝ)) :=
    hroot.trans (by linarith only [Real.add_one_le_exp (-(11/500:ℝ))])
  have hpow' := pow_le_pow_left₀ (Real.sqrt_nonneg s) hsmall m
  rw [←Real.exp_nat_mul] at hpow'
  have shift := normalized_gaussian_disk z v.total v.median (ε:ℂ) (by
    rw [Complex.norm_real,Real.norm_of_nonneg he]; linarith only [he1])
  have hz : ‖(rootPoly z).eval (ε:ℂ)‖ ≤ Real.exp (((m:ℝ)+1)*(ε^2/2)) := by
    simpa only [Complex.norm_real,Real.norm_of_nonneg he,Nat.cast_add,Nat.cast_one,mul_div_assoc] using shift
  have hprod := mul_le_mul (hrec.trans hpow') hz (norm_nonneg _) (Real.exp_pos _).le
  rw [←Real.exp_add] at hprod
  have harg : (m:ℝ)*(-(11/500))+((m:ℝ)+1)*(ε^2/2)≤ -5 := by
    have hε := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he he1 2) hn.le
    nlinarith only [hε,hmR]
  have hratio := hprod.trans ((Real.exp_le_exp.mpr harg).trans
    (show Real.exp (-(5:ℝ))≤1/100 by
      rw [Real.exp_neg,←one_div]
      exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) (exp_lower_quadratic_after_nat 5 (by norm_num : (5:ℝ)≤5)))))
  change _≤D*(1/100)
  rw [div_mul_eq_mul_div] at hratio
  nlinarith only [(div_le_iff₀ hD).mp hratio,norm_nonneg ((rootPoly z).eval (ε:ℂ))]

private theorem EndpointViolation.dense_boundary_2300 {m : ℕ} (hm : 2300≤m) (hmU : m≤3000)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 38/100≤a) (hA : a≤7/10) (hS : 239/250≤secondMoment (reciprocalFamily a ζ)) :
    (m:ℝ)*‖(rootPoly z).eval ((191/5000:ℝ):ℂ)‖ ≤ ‖(rootPoly z).derivative.eval (z i)‖*(1/4) := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let D := ∏j,‖(a:ℂ)-ζ j‖
  let ω := (∑j,|‖z j‖-1|)/((m:ℝ)+1)
  have hm0 : 0<m := by omega
  have hmR : (2300:ℝ)≤m := by exact_mod_cast hm
  have hmP : 0<(m:ℝ) := by exact_mod_cast hm0
  have hf (j : Fin m) : 1<‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hs1 : s≤1 := (secondMoment_reciprocal_lt_one hm0 a ζ hf).le
  have hD : 1≤D := Finset.one_le_prod fun j _=>(hf j).le
  rw [CompactFock.fock_marked_derivative v ζ hζ]
  change _≤((m:ℝ)+1)*D*(1/4)
  suffices h : ‖(rootPoly z).eval ((191/5000:ℝ):ℂ)‖≤D*(1/4) by
    nlinarith only [mul_le_mul_of_nonneg_left h hmP.le,hD]
  by_cases hd : 39≤D
  · have hg := normalized_gaussian_disk z v.total v.median ((191/5000:ℝ):ℂ) (by norm_num)
    have hmU' : (m:ℝ)≤3000 := by exact_mod_cast hmU
    have hx : Real.exp (3:ℝ) ≤ 101/5 := by
      have k := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3
      rw [←Real.exp_nat_mul] at k
      norm_num at k; linarith
    have hx2 : Real.exp (11/5:ℝ) ≤ 97/10 := by
      have a0 := exp_lower_quadratic_after_nat (x:=4/5) 0 (by norm_num)
      norm_num at a0
      have k := mul_le_mul_of_nonneg_right a0 (Real.exp_pos (11/5)).le
      rw [←Real.exp_add,show (4/5:ℝ)+11/5=3 by norm_num] at k
      linarith only [k,hx]
    norm_num only [Complex.norm_real,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤191/5000),Nat.cast_add,Nat.cast_one] at hg
    exact hg.trans ((Real.exp_le_exp.mpr (by nlinarith only [hmU'])).trans (hx2.trans (by linarith only [hd])))
  have hY : 300≤a^2*((m:ℝ)*s) := by
    change 239/250≤s at hS
    nlinarith only [mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤38/100) ha 2)
      (mul_le_mul hmR hS (by norm_num) hmP.le) (by norm_num : (0:ℝ)≤2300*(239/250)) (sq_nonneg a)]
  have hμ : (mean q).re≤64/125*a := by
    by_cases hb : 64/125*a*s≤(mean q).re
    · have hi := weighted_quadratic_integral_price hm0 q v.radius_pos.le (T:=300) (P:=64/125)
        (by norm_num) (by norm_num) (by norm_num; nlinarith only [hY]) (by norm_num; exact hb)
      have hl := v.middle_integral_floor_of_core_from300 (by omega) ζ hζ
        (v.middle_core_of_mass (by omega) (by linarith only [hA]) ζ hζ hY)
      have hcheck : (5/3:ℚ)*EndpointProfile.integralPrice 300 (64/125-1/2) (64/125) < 89/100 := by decide +kernel
      have hc := (Rat.cast_lt (K:=ℝ)).mpr hcheck
      push_cast at hc
      change _≤a^2*(∫t in (0:ℝ)..1,t*directMajorant q a t) at hl
      linarith only [hi,hl,hc]
    · nlinarith only [le_of_not_ge hb,mul_le_of_le_one_right v.radius_pos.le hs1]
  have hrad := v.real_drift_radial_defect hm0 ζ hζ
  change (m:ℝ)*(a-(mean q).re-ω)≤D-D⁻¹ at hrad
  have hω : 421/2500≤ω := by
    by_contra! bad
    have hgap : 17/1000≤a-(mean q).re-ω := by linarith only [ha,hμ,bad]
    nlinarith only [hrad,mul_le_mul hmR hgap (by norm_num) hmP.le,lt_of_not_ge hd,
      inv_nonneg.mpr (zero_le_one.trans hD)]
  have hg := median_radial_gaussian_disk (by omega : 0<m+1) z v.total v.median
    (by norm_num : (0:ℝ)≤421/2500) (by simpa only [Nat.cast_add,Nat.cast_one] using hω)
    ((191/5000:ℝ):ℂ) (by norm_num)
  norm_num only [Complex.norm_real,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤191/5000),Nat.cast_add,Nat.cast_one] at hg
  have hsmall : Real.exp (-(141/100:ℝ))≤1/4 := by
    rw [Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) (exp_lower_quadratic_after_nat (x:=141/100) 1 (by norm_num)))
  exact hg.trans ((Real.exp_le_exp.mpr (by nlinarith only [hmR])).trans (hsmall.trans (by linarith only [hD])))

theorem EndpointViolation.compact_ratio_high_2300 {m : ℕ} (hm : 2300≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha3 : 38/100≤a) (ha6 : a≤6)
    (hμ : (7/20)*a*secondMoment (reciprocalFamily a ζ)≤(mean (reciprocalFamily a ζ)).re)
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4 ≤ (∑ j, |‖z j‖-1|)/((m:ℝ)+1)) : False := by
  by_cases big : 3000≤m
  · exact v.compact_ratio_high_3000 big ζ hζ ha3 ha6 hμ hdev
  by_cases high : 9/4≤a
  · have h := v.outer_shape_drift_from300 (by omega) high ha6 ζ hζ
    nlinarith only [h,hμ,mul_nonneg v.radius_pos.le (QuadraticTangZhang.secondMoment_nonneg (reciprocalFamily a ζ))]
  have haU := le_of_not_ge high
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let d := min (1/2) ((7/20)*a*s)
  have h5 : 1/5≤a := by linarith only [ha3]
  have hp := v.radius_pos
  have hmR : (2300:ℝ)≤m := by exact_mod_cast hm
  have hmr : (2299:ℝ)≤((m-1:ℕ):ℝ) := by exact_mod_cast (show 2299≤m-1 by omega)
  have hw := v.compact_outer_mass_floor (by omega) h5 ha6 ζ hζ
  change 1/7≤a*s ∧ 36/1000≤a^2*s ∧ (4/5≤s → 9/50≤a*s) at hw
  have hsf : 1/(1+a)^2≤s := by
    have h := v.floor; rw [←hζ,v.mark_eq] at h
    simpa [s,q,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
      Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,←inv_pow] using h
  have hs : 0<s := lt_of_lt_of_le (by positivity) hsf
  have hs09 : 9/100≤s := by
    have hx := one_div_le_one_div_of_le (by positivity : 0<(1+a)^2)
      (pow_le_pow_left₀ (by positivity : 0≤1+a) (show 1+a≤13/4 by linarith only [haU]) 2)
    exact (by norm_num : (9/100:ℝ)≤1/(13/4)^2).trans (hx.trans hsf)
  have has19 : 19/100≤a*s := by
    calc
      19/100 ≤ a/(1+a)^2 := (le_div_iff₀ (by positivity)).mpr (by
        nlinarith only [mul_nonneg (sub_nonneg.mpr ha3) (sub_nonneg.mpr haU),ha3])
      _ ≤ a*s := by rw [div_eq_mul_inv,←one_div];exact mul_le_mul_of_nonneg_left hsf hp.le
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
  have hdu : d≤1/2 := min_le_left _ _
  have hdv : d≤7/20*a*s := min_le_right _ _
  have hdlo : 133/2000≤d := le_min (by norm_num) (by linarith only [has19])
  have hd : 0<d := by linarith only [hdlo]
  have hdr := hdv.trans hμ
  have hds : d≤a*s/2 := by nlinarith only [hdv,mul_nonneg hp.le hs.le]
  have cost (ε C : ℝ) (hε : (ε=3/20 ∧ C=99/100) ∨ (239/250≤s ∧ C=3/4 ∧ ((ε=a*s/20 ∧ 7/10≤a) ∨ (ε=191/5000 ∧ a≤7/10)))) :
      let g := ε*(d/s)*d/(2*(a-d/s))
      0≤g → g≤1 → (1-g)^m+(2*a*(a-d/s)*s/d^2)*(1-g)^(m-1)+4/((m:ℝ)*d^2)<C := by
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
      rcases hε with ⟨h,_⟩ | ⟨_,_,⟨h,_⟩|⟨h,hA⟩⟩
      · linarith only [h,has2]
      · linarith only [h]
      · nlinarith only [h,hA,mul_le_of_le_one_right hp.le hs1]
    have early (d₀ : ℝ) (h₀ : 0<d₀) (h : d₀≤d) : 4/((m:ℝ)*d^2) ≤ 4/(2300*d₀^2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul hmR (pow_le_pow_left₀ h₀.le h 2) (sq_nonneg _) (Nat.cast_nonneg _))
    have finish (N H B E : ℝ) (hN : 0<N) (he : N≤Real.exp H)
        (hH : H≤((m-1:ℕ):ℝ)*g) (hA : 2*a*(a-d/s)*s/d^2 ≤ B*N)
        (hB : 0≤B) (hE : 4/((m:ℝ)*d^2)≤E) (budget : 1/N+B+E<C) :
        (1-g)^m+(2*a*(a-d/s)*s/d^2)*(1-g)^(m-1)+4/((m:ℝ)*d^2)<C := by
      have hbase := sub_nonneg.mpr hg1
      have hpow := compact_pow_le_reciprocal hg hg1 hN he hH
      have hp' := (pow_le_pow_of_le_one hbase (sub_le_self _ hg) (Nat.sub_le m 1)).trans hpow
      have ht := mul_le_mul hA hpow (pow_nonneg hbase _) (mul_nonneg hB hN.le)
      rw [show (B*N)*(1/N)=B by field_simp] at ht
      linarith only [ht,hE,budget,hp']
    rcases le_total (1/2:ℝ) ((7/20)*a*s) with hc | hc
    · have hdEq : d=1/2 := min_eq_left hc
      have hgl : d^2/40≤g := by
        dsimp only [g]
        rw [le_div_iff₀ (by linarith only [hra,hp] : 0<2*(a-r))]
        have h := mul_le_mul_of_nonneg_right hεlo (mul_nonneg hr.le hd.le)
        change a*s/20*(r*d)≤ε*(r*d) at h
        nlinarith only [h,congrArg (fun x : ℝ => a*d*x) hrs,mul_nonneg (sq_nonneg d) hr.le]
      refine finish 380 6 (12/100) (4/(2300*(1/2)^2)) (by norm_num)
        ((by norm_num : (380:ℝ)≤(27/10)^6).trans (compact_exp_nat_floor 6)) ?_ ?_ ?_ ?_ ?_
      · rw [hdEq] at hgl
        nlinarith only [mul_le_mul hmr hgl (by norm_num) (Nat.cast_nonneg (α:=ℝ) (m-1))]
      · rw [div_le_iff₀ (sq_pos_of_pos hd),hdEq]
        nlinarith only [mul_le_mul_of_nonneg_left hs1 (sq_nonneg a),pow_le_pow_left₀ hp.le haU 2, mul_nonneg (mul_nonneg hp.le (div_nonneg (by norm_num : (0:ℝ)≤1/2) hs.le)) hs.le]
      · norm_num
      · exact early _ (by norm_num) hdEq.ge
      · rcases hε with ⟨_,rfl⟩|⟨_,rfl,_⟩ <;> norm_num
    · have hdEq : d=7/20*a*s := min_eq_right hc
      have hrEq : r=7/20*a := by dsimp only [r]; rw [hdEq,mul_div_cancel_right₀ _ hs.ne']
      have hgEq : g=(7/26)*ε*d := by dsimp only [g]; rw [hrEq]; field_simp; ring
      have bound (N B : ℝ) (hb : 13/10≤B*N*(7/20)^2*s) : 2*a*(a-d/s)*s/d^2≤B*N := by
        change 2*a*(a-r)*s/d^2≤B*N
        rw [div_le_iff₀ (sq_pos_of_pos hd),hdEq,hrEq]
        nlinarith only [mul_le_mul_of_nonneg_left hb (mul_nonneg (sq_nonneg a) hs.le)]
      rcases hε with ⟨h,rfl⟩ | ⟨hS,rfl,hcases⟩
      · refine finish 380 6 (32/100) (4/(2300*(133/2000)^2)) (by norm_num)
          (le_trans (by norm_num) (exp_lower_quadratic_after_nat 6 (by norm_num : (6:ℝ)≤6))) ?_ ?_ ?_ ?_ ?_
        · rw [hgEq,h]
          nlinarith only [mul_le_mul hmr hdlo (by norm_num) (Nat.cast_nonneg (α:=ℝ) (m-1))]
        · apply bound; linarith only [hs09]
        · norm_num
        · exact early _ (by norm_num) hdlo
        · norm_num
      · have hdL : 127/1000≤d := by
          rw [hdEq]; nlinarith only [mul_le_mul ha3 hS (by norm_num) hp.le]
        refine finish (98/5) 3 (57/100) (4/(2300*(127/1000)^2)) (by norm_num)
          (le_trans (by norm_num) (exp_lower_quadratic_after_nat 3 (by norm_num : (3:ℝ)≤3))) ?_ ?_ ?_ ?_ ?_
        · rcases hcases with ⟨h,haL⟩ | ⟨h,_⟩
          · have hG : g=d^2/26 := by rw [hgEq,h,hdEq];ring
            have hdD : 23/100≤d := by rw [hdEq];nlinarith only [mul_le_mul haL hS (by norm_num) hp.le]
            rw [hG]
            nlinarith only [mul_le_mul hmr (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤23/100) hdD 2) (by norm_num) (Nat.cast_nonneg (α:=ℝ) (m-1))]
          · rw [hgEq,h]
            nlinarith only [mul_le_mul hmr hdL (by norm_num) (Nat.cast_nonneg (α:=ℝ) (m-1))]
        · apply bound; linarith only [hS]
        · norm_num
        · exact early _ (by norm_num) hdL
        · norm_num
  by_cases hsmall : s≤239/250
  · have hbd := v.wide_second_moment_shift hm ζ hζ (by norm_num : (0:ℝ)≤3/20) le_rfl hsmall
    exact v.sharp_boundary_shift (by omega) ζ hζ haU (by norm_num) (by linarith only [ha3]) (by norm_num)
      hd hdu hds hdr hbd (by dsimp only; intro hg hg1; exact (cost _ _ (Or.inl ⟨rfl,rfl⟩) hg hg1).trans_le (by norm_num))
  by_cases haMid : a≤7/10
  · have hbd := v.dense_boundary_2300 hm (by omega) ζ hζ ha3 haMid (le_of_not_ge hsmall)
    exact v.sharp_boundary_shift (by omega) ζ hζ haU (by norm_num) (by linarith only [ha3]) (by norm_num)
      hd hdu hds hdr hbd (by dsimp only; intro hg hg1; exact (cost _ _ (Or.inr ⟨le_of_not_ge hsmall,rfl,Or.inr ⟨rfl,haMid⟩⟩) hg hg1).trans_le (by norm_num))
  let ε := a*s/20
  have he : 0≤ε := by dsimp [ε]; positivity
  have he1 : ε≤1/10 := by dsimp [ε];linarith only [has2]
  have hεa : ε≤a/2 := by dsimp [ε];nlinarith only [mul_le_of_le_one_right hp.le hs1,hp]
  have hω : 15/100≤a*s/4 := by nlinarith only [mul_le_mul (le_of_not_ge haMid) (le_of_not_ge hsmall) (by norm_num) hp.le]
  have hg := median_radial_gaussian_disk (by omega : 0<m+1) z v.total v.median
    (by positivity : 0≤a*s/4) (by simpa only [Nat.cast_add,Nat.cast_one] using hdev) (ε:ℂ)
    (by simpa only [Complex.norm_real,Real.norm_of_nonneg he] using he1)
  simp only [Complex.norm_real,Real.norm_of_nonneg he,Nat.cast_add,Nat.cast_one] at hg
  have hc : ((m:ℝ)+1)*(2*ε^2-(a*s/4)^2/8)≤ -(141/100) := by
    have k := mul_le_mul (by linarith only [hmR] : (2300:ℝ)≤(m:ℝ)+1)
      (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤15/100) hω 2) (by norm_num) (by positivity)
    dsimp only [ε]; nlinarith only [k]
  have hsmallE : Real.exp (-(141/100:ℝ))≤1/4 := by
    rw [Real.exp_neg,←one_div]; exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) (exp_lower_quadratic_after_nat (x:=141/100) 1 (by norm_num)))
  have hb := hg.trans ((Real.exp_le_exp.mpr hc).trans hsmallE)
  have hD : 1≤∏j,‖(a:ℂ)-ζ j‖ := Finset.one_le_prod fun j _=>(hfar j).le
  have hbd : (m:ℝ)*‖(rootPoly z).eval (ε:ℂ)‖≤‖(rootPoly z).derivative.eval (z i)‖*(1/4) := by
    rw [CompactFock.fock_marked_derivative v ζ hζ]
    nlinarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) m),hD,
      mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α:=ℝ) m)]
  exact v.sharp_boundary_shift (by omega) ζ hζ haU he hεa (by norm_num) hd hdu hds hdr hbd
    (by dsimp only; intro hg hg1; exact (cost _ _ (Or.inr ⟨le_of_not_ge hsmall,rfl,Or.inl ⟨rfl,le_of_not_ge haMid⟩⟩) hg hg1).trans_le (by norm_num))

end Borcea






