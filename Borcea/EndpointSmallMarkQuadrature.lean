import Borcea.EndpointRadialTail
import Borcea.DirectBeta
import Borcea.EndpointInnerMoment

namespace Borcea
open BorceaVariance MeasureTheory

private noncomputable def phase (t : ℝ) := (99/100)*t*(67/100-t/2)

private theorem phase_min {l u t : ℝ} (hl : l ≤ t) (hu : t ≤ u) :
    min (phase l) (phase u) ≤ phase t := by
  by_cases hm : t ≤ 67/100
  · apply (min_le_left _ _).trans
    dsimp [phase]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 2*(67/100)-l-t by linarith)]
  · apply (min_le_right _ _).trans
    dsimp [phase]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ u+t-2*(67/100) by linarith)]

private theorem peak_global {Y t u B : ℝ} (hY : 0 ≤ Y) (ht : 0 ≤ t) (htu : t ≤ u)
    (hu : u ≤ 1) (hB : 0 ≤ B) (hb : 1 ≤ (27/10)*((99/100)*(67/100-u/2))*B) :
    Y*t*Real.exp (-(Y*phase t)) ≤ B := by
  let c : ℝ := (99/100)*(67/100-u/2)
  have hcp : 0 < c := by dsimp [c]; linarith
  have hpl : t*c ≤ phase t := by
    dsimp [phase,c]
    nlinarith only [mul_le_mul_of_nonneg_left htu ht]
  have h := (Real.add_one_le_exp (Y*t*c-1))
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at h
  have h27 : 27/10 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hl : Y*t*c*(27/10) ≤ Real.exp (Y*phase t) := by
    calc _ ≤ (Y*t*c)*Real.exp 1 := mul_le_mul_of_nonneg_left h27 (by positivity)
         _ ≤ Real.exp (Y*t*c) := by linarith only [h]
         _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hpl hY])
  rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  change 1 ≤ (27/10)*c*B at hb
  nlinarith only [mul_le_mul_of_nonneg_right hl hB,mul_le_mul_of_nonneg_left hb (mul_nonneg hY ht)]

private theorem peak_tail {Y l t u B : ℝ} (hY : 11 ≤ Y) (ht : 0 ≤ t)
    (hl : l ≤ t) (hu : t ≤ u) (hB : 0 ≤ B)
    (hc : 1 ≤ 11*min (phase l) (phase u))
    (hb : 11*u ≤ B*(1+11*min (phase l) (phase u)/32)^32) :
    Y*t*Real.exp (-(Y*phase t)) ≤ B := by
  let c := min (phase l) (phase u)
  have hcp : 0 ≤ c := by change 1 ≤ 11*c at hc; linarith
  have h := Real.add_one_le_exp (c*(Y-11))
  have hmono : Y ≤ 11*Real.exp (c*(Y-11)) := by
    change 1 ≤ 11*c at hc
    nlinarith only [h,mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hY)]
  have hp := pow_le_pow_left₀ (by positivity : 0≤1+11*c/32)
    (show 1+11*c/32 ≤ Real.exp (11*c/32) by linarith [Real.add_one_le_exp (11*c/32)]) 32
  rw [←Real.exp_nat_mul] at hp
  norm_num at hp
  have hlower : (1+11*c/32)^32 ≤ Real.exp (11*c) := by
    convert hp using 1 <;> congr 1 <;> ring
  have hBexp : 11*u ≤ B*Real.exp (11*c) := hb.trans (mul_le_mul_of_nonneg_left hlower hB)
  have htexp : Y*t ≤ B*Real.exp (Y*c) := by
    have hyt := mul_le_mul hmono hu ht (by positivity)
    have hbc := mul_le_mul_of_nonneg_right hBexp (Real.exp_pos (c*(Y-11))).le
    rw [mul_assoc B,←Real.exp_add,show 11*c+c*(Y-11)=Y*c by ring] at hbc
    nlinarith only [hyt,hbc]
  rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  exact htexp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (phase_min hl hu) (by linarith))) hB)

private def panelCaps : List ℕ := [572,586,601,616,633,650,668,687,707,707,690,674,661,651,644,641,642,648,657,672,692,719,760,809,868,940,1027,1131,1256,1408,1593,1819]

private theorem small_mark_integral (Y : ℝ) (hY : 11 ≤ Y) :
    (∫ t in (0:ℝ)..1, Y*t*Real.exp (-(Y*phase t))) ≤ 814/1000 := by
  let f := fun t : ℝ => Y*t*Real.exp (-(Y*phase t))
  let x := fun k : ℕ => (k:ℝ)/32
  let b := fun k : ℕ => (panelCaps[k]?.getD 0:ℝ)/1000
  have hint (k : ℕ) : IntervalIntegrable f volume (x k) (x (k+1)) := by
    exact (by dsimp [f,phase]; fun_prop : Continuous _).intervalIntegrable _ _
  have hpt (k : ℕ) (hk : k < 32) (t : ℝ) (ht : t ∈ Set.Icc (x k) (x (k+1))) : f t ≤ b k := by
    have hnon : 0 ≤ t := (by dsimp [x]; positivity : 0 ≤ x k).trans ht.1
    by_cases hlow : k ≤ 8
    · apply peak_global (by linarith) hnon ht.2 (by dsimp [x]; push_cast; exact (div_le_one (by norm_num)).mpr (by exact_mod_cast (show k+1≤32 by omega)))
        (by dsimp [b]; positivity)
      interval_cases k <;> norm_num [x,b,panelCaps]
    · apply peak_tail hY hnon ht.1 ht.2 (by dsimp [b]; positivity)
      · interval_cases k <;> norm_num [x,phase]
      · interval_cases k <;> norm_num [x,b,phase,panelCaps]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (n:=32) fun k _ => hint k
  have hseg (k : ℕ) (hk : k < 32) : (∫ t in x k..x (k+1), f t) ≤ b k/32 := by
    have he := intervalIntegral.integral_mono_on (show x k ≤ x (k+1) by dsimp [x]; push_cast; linarith)
      (hint k) (intervalIntegrable_const (c:=b k)) (fun t ht => hpt k hk t ht)
    rw [intervalIntegral.integral_const,smul_eq_mul] at he
    apply he.trans_eq
    dsimp only [x]; push_cast; ring
  have hb := Finset.sum_le_sum (s:=Finset.range 32) fun k hk => hseg k (Finset.mem_range.mp hk)
  rw [hsum] at hb
  norm_num [x] at hb
  apply hb.trans
  norm_num [b,panelCaps,Finset.sum_range_succ]

private theorem small_mark_remainder {m : ℕ} (hm : 299 ≤ m) (q : Fin m → ℂ)
    (hqu : ∀ j, ‖q j‖ ≤ 1) {a : ℝ} (ha : 0 < a)
    (hs : 197/200 ≤ secondMoment q) (hμ : (67/100)*a*secondMoment q ≤ (mean q).re)
    (hY : 11 ≤ (m:ℝ)*a^2*secondMoment q) :
    a^2*(∫ t in (0:ℝ)..1, t*directMajorant q a t) ≤ 823/1000 := by
  let s := secondMoment q
  let Y := (m:ℝ)*a^2*s
  have hm0 : 0 < m := by omega
  have hmR : 299 ≤ (m:ℝ) := by exact_mod_cast hm
  have hs0 : 0 ≤ s := QuadraticTangZhang.secondMoment_nonneg q
  have hrt : 99/100 ≤ Real.sqrt s := by
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hs0]
    change 197/200 ≤ s at hs
    linarith
  have point (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) :
      ((99/100)*a^2)*(t*directMajorant q a t) ≤ Y*t*Real.exp (-(Y*phase t)) := by
    let e := Real.exp (-(Y*phase t))
    let u := a^2*s*t*(67/100-t/2)
    have hu : 0 ≤ u := by
      dsimp only [u]
      exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hs0) ht.1) (by linarith [ht.2])
    have hbeta : beta a (mean q) s t ≤ Real.exp (-2*u) := by
      have hμ' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμ ha.le) ht.1
      change a*(67/100*a*s)*t ≤ a*(mean q).re*t at hμ'
      dsimp [beta,u]
      nlinarith only [hμ',Real.add_one_le_exp (-2*(a^2*s*t*(67/100-t/2)))]
    have hp := pow_le_pow_left₀ (beta_nonneg hm0 q a t) hbeta (m-1)
    rw [←Real.exp_nat_mul,Nat.cast_sub (by omega : 1≤m),Nat.cast_one] at hp
    have hpow : (beta a (mean q) s t)^(m-1) ≤ e^2 := by
      apply hp.trans
      rw [show e^2 = Real.exp (2*(-(Y*phase t))) by dsimp [e]; rw [two_mul,Real.exp_add,pow_two]]
      apply Real.exp_le_exp.mpr
      have hmy := mul_le_mul_of_nonneg_right (show (99/100)*(m:ℝ) ≤ (m:ℝ)-1 by linarith) hu
      dsimp only [Y,u,phase] at *
      nlinarith only [hmy]
    have hsquare := direct_majorant_square hm0 q hqu a t
    have hmajor : directMajorant q a t ≤ (m:ℝ)*Real.sqrt s*e := by
      apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by dsimp [e]; positivity)
      have hh := mul_le_mul_of_nonneg_left hpow
        (show 0≤(m:ℝ)^2*s from mul_nonneg (sq_nonneg _) hs0)
      rw [mul_pow,mul_pow,Real.sq_sqrt hs0]
      change (directMajorant q a t)^2 ≤ ((m:ℝ)*s)*((m:ℝ)*(beta a (mean q) s t)^(m-1)) at hsquare
      nlinarith only [hsquare,hh]
    have htr : (99/100)*Real.sqrt s ≤ s := by
      have hh := mul_le_mul_of_nonneg_right hrt (Real.sqrt_nonneg s)
      nlinarith only [hh,Real.sq_sqrt hs0]
    have ht0 := ht.1
    have h1 := mul_le_mul_of_nonneg_left hmajor (show 0≤(99/100)*a^2*t by positivity)
    have h2 := mul_le_mul_of_nonneg_right htr (show 0≤(m:ℝ)*e*a^2*t by dsimp [e]; positivity)
    change ((99/100)*a^2)*(t*directMajorant q a t) ≤ Y*t*e
    dsimp only [Y]
    nlinarith only [h1,h2]
  have h := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (0:ℝ)≤1)
    (by exact (by unfold directMajorant; fun_prop : Continuous (fun t : ℝ => ((99/100)*a^2)*(t*directMajorant q a t))).intervalIntegrable _ _)
    (by exact (by dsimp [phase]; fun_prop : Continuous (fun t : ℝ => Y*t*Real.exp (-(Y*phase t)))).intervalIntegrable _ _) point
  rw [intervalIntegral.integral_const_mul] at h
  linarith only [h,small_mark_integral Y hY]

theorem endpoint_one_minus_power_le {m : ℕ} {K x : ℝ} (hK : 0 ≤ K) (hx : 0 ≤ x)
    (hX : x ≤ (m:ℝ)*(1-K)) : K^m ≤ 1/(1+x/32)^32 := by
  have hk : K ≤ Real.exp (-(1-K)) := by linarith [Real.add_one_le_exp (-(1-K))]
  have hp := pow_le_pow_left₀ hK hk m
  rw [←Real.exp_nat_mul,mul_neg,Real.exp_neg,←one_div] at hp
  apply hp.trans
  apply one_div_le_one_div_of_le (by positivity)
  have hh := pow_le_pow_left₀ (by positivity : 0≤1+x/32)
    (show 1+x/32 ≤ Real.exp (x/32) by linarith [Real.add_one_le_exp (x/32)]) 32
  rw [←Real.exp_nat_mul,show (32:ℕ)*(x/32)=x by push_cast; ring] at hh
  exact hh.trans (Real.exp_le_exp.mpr hX)

/-- In the 0.12 median disk the radial-deviation inequality holds at
every degree at least 300, including the range where the inner quadratic
radius alone does not reach the mark. -/
theorem EndpointViolation.three_twentyfifths_deviation_gt_from300 {m : ℕ} (hm : 299 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a ≤ 3/25) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots) :
    a*secondMoment (reciprocalFamily a ζ)/4 < (∑ j,|‖z j‖-1|)/((m:ℝ)+1) := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let Y := (m:ℝ)*a^2*s
  let M := ∏ j,‖z j‖
  let R := ‖mean q‖
  let K := factorMean q a 1
  let g := 1-K
  let ω := (∑ j,|‖z j‖-1|)/((m:ℝ)+1)
  have hm0 : 0<m := by omega
  have hmR : 299 ≤ (m:ℝ) := by exact_mod_cast hm
  have hmp : 0 < (m:ℝ) := by linarith
  have hap := v.radius_pos
  have hfar j : 1 < ‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hs := (secondMoment_reciprocal_lt_one hm0 a ζ hfar).le
  change s ≤ 1 at hs
  have hs0 : 0 ≤ s := QuadraticTangZhang.secondMoment_nonneg q
  have hYlog : 2*(Real.log ((m:ℝ)+1)-1) < Y := by
    have h := v.mass_gt_log_cut (by omega : 180 ≤ m+1)
    rw [←hζ,v.mark_eq] at h
    simp only [Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn,Function.comp_def,
      dist_eq_norm,Nat.cast_add,Nat.cast_one] at h
    have he (j : Fin m) : (‖(a:ℂ)-ζ j‖^2)⁻¹ = ‖q j‖^2 := by simp [q,reciprocalFamily]
    simp only [he,sum_sq_eq_card_mul_secondMoment hm0] at h
    dsimp [Y,s]; linarith only [h]
  have hlog5 : 5 ≤ Real.log ((m:ℝ)+1) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    have hh := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 5
    norm_num at hh; linarith only [hmR,hh]
  have hY : 11 ≤ Y := by
    have haa := pow_le_pow_left₀ hap.le ha 2
    have hma0 : 550 ≤ (m:ℝ) := by
      change _ < (m:ℝ)*a^2*s at hYlog
      nlinarith only [hYlog,hlog5,mul_le_of_le_one_right (mul_nonneg hmp.le (sq_nonneg a)) hs,
        mul_le_mul_of_nonneg_left haa hmp.le]
    have hlog6 : 6 ≤ Real.log ((m:ℝ)+1) := by
      apply (Real.le_log_iff_exp_le (by positivity)).mpr
      have he := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 6
      rw [←Real.exp_nat_mul] at he; norm_num at he
      linarith only [hma0,he]
    have hma : 680 ≤ (m:ℝ) := by
      change _ < (m:ℝ)*a^2*s at hYlog
      nlinarith only [hYlog,hlog6,mul_le_of_le_one_right (mul_nonneg hmp.le (sq_nonneg a)) hs,
        mul_le_mul_of_nonneg_left haa hmp.le]
    have h13 : 13 ≤ 2*Real.log ((m:ℝ)+1) := by
      rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,←Real.log_pow]
      apply (Real.le_log_iff_exp_le (by positivity)).mpr
      have hh := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 13
      rw [←Real.exp_nat_mul] at hh; norm_num at hh
      nlinarith only [hh,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤680) hma 2,hma]
    linarith only [h13,hYlog]
  have hsL : 197/200 ≤ s := by
    have hi := v.inner_reciprocal_moment (by omega) (by linarith) ζ hζ
    change _ ≤ (m:ℝ)*(s-1+Real.log (1+a^2)) at hi
    have hh := Real.log_le_sub_one_of_pos (show 0<1+a^2 by positivity)
    by_contra! hbad
    nlinarith only [mul_lt_mul_of_pos_left hbad hmp,hi,hlog5,mul_le_mul_of_nonneg_left hh hmp.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hap.le ha 2) hmp.le,
      mul_pos hmp (show 0 < (1:ℝ) by norm_num)]
  have hM : M ≤ 9/25 := by
    have h := unmarked_product_exterior (by omega : 2 ≤ m+1) z i 0 (by simpa using v.total)
    simp only [dist_zero_right] at h
    have hp := Finset.mul_prod_erase Finset.univ (fun j => ‖z j‖) (Finset.mem_univ i)
    have he := (hp ▸ mul_le_mul_of_nonneg_left h (norm_nonneg (z i)))
    rw [v.mark_eq,Complex.norm_real,Real.norm_of_nonneg hap.le] at he
    have hex : Real.exp (1-a) ≤ 3 :=
      (Real.exp_le_exp.mpr (show 1-a≤1 by linarith)).trans Real.exp_one_lt_three.le
    exact he.trans ((mul_le_mul ha hex (Real.exp_pos _).le (by norm_num)).trans (by norm_num))
  have hM0 : 0 ≤ M := Finset.prod_nonneg fun j _ => norm_nonneg _
  have hR : R ≤ 1 := QuadraticTangZhang.norm_meanComplex_le_one hm0 q hs
  have hK : 0 ≤ K := factorMean_nonneg q a 1
  by_contra! hdev
  change ω ≤ a*s/4 at hdev
  have hg := v.factor_gap_of_small_deviation hm0 ζ hζ hdev
  change a^2*s ≤ (8*a+4)*g at hg
  have hg0 : 0 < g := pos_of_mul_pos_right
    ((mul_pos (sq_pos_of_pos hap) (by linarith : 0<s)).trans_le hg) (by positivity)
  by_cases hhigh : (1/3)*a^2*s ≤ g
  · have hmg : 11/3 ≤ (m:ℝ)*g := by
      dsimp only [Y] at hY
      nlinarith only [hY,mul_le_mul_of_nonneg_left hhigh hmp.le]
    have hp := endpoint_one_minus_power_le hK (by norm_num) hmg
    have hp' : K^m ≤ 1/30 := hp.trans (by norm_num)
    have remainder {d : ℝ} (hd : 0<d) (hg : d*a^2*s ≤ g) :
        a^2/(((m:ℝ)+1)*g^2) ≤ 1/(d^2*11*(197/200)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hh := pow_le_pow_left₀ (by positivity : 0≤d*a^2*s) hg 2
      have hsy : (197/200)*11 ≤ s*Y := mul_le_mul hsL hY (by norm_num) hs0
      have hprod := mul_le_mul_of_nonneg_left hsy (mul_nonneg (sq_nonneg a) (sq_nonneg d))
      dsimp only [Y] at hprod
      nlinarith only [mul_le_mul_of_nonneg_left hh hmp.le,hprod,sq_nonneg g]
    have htest := FiniteExclusions.uniform_unit_product hm0 (le_refl m) z i v.mark_eq v.simple
      ζ hζ (fun j => (hfar j).le) hK (sub_pos.mp hg0) (le_refl K) (le_refl M) hs
    change 1 ≤ K^m+M*R*s^(m/2)+a^2/(((m:ℝ)+1)*g^2) at htest
    have hmid := (mul_le_of_le_one_right (mul_nonneg hM0 (show 0≤R from norm_nonneg _))
      (pow_le_one₀ hs0 hs (n:=m/2))).trans (mul_le_of_le_one_right hM0 hR)
    by_cases hbig : (1/2)*a^2*s ≤ g
    · have hr := remainder (by norm_num : (0:ℝ)<1/2) hbig
      linarith only [hmid,hM,hr,hp',htest]
    · have he := v.reciprocal_mean_mass_error hm0 ζ hζ
      change ‖((a*s:ℝ):ℂ)-mean q‖ ≤ ω+2*g at he
      have ht := norm_sub_norm_le (mean q) ((a*s:ℝ):ℂ)
      rw [norm_sub_rev,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg hap.le hs0)] at ht
      have hr : R ≤ 1/6 := by
        change ‖mean q‖ ≤ _
        nlinarith only [ht,he,hdev,le_of_not_ge hbig,mul_le_of_le_one_right hap.le hs,
          mul_le_of_le_one_right (sq_nonneg a) hs,ha,pow_le_pow_left₀ hap.le ha 2]
      have hrem := remainder (by norm_num : (0:ℝ)<1/3) hhigh
      have hmid' := (mul_le_of_le_one_right (mul_nonneg hM0 (show 0≤R from norm_nonneg _))
        (pow_le_one₀ hs0 hs (n:=m/2))).trans (mul_le_mul hM hr (show 0≤R from norm_nonneg _) (by norm_num))
      linarith only [hmid',hrem,hp',htest]
  · have hmg : 275/124 ≤ (m:ℝ)*g := by
      have hh := mul_le_mul_of_nonneg_right (show 8*a+4 ≤ 124/25 by linarith) hg0.le
      dsimp only [Y] at hY
      nlinarith only [hY,mul_le_mul_of_nonneg_left (hg.trans hh) hmp.le]
    have hp := endpoint_one_minus_power_le hK (by norm_num) hmg
    have hp' : K^m ≤ 59/500 := hp.trans (by norm_num)
    have hμ := v.reciprocal_mean_mass_error hm0 ζ hζ
    change ‖((a*s:ℝ):ℂ)-mean q‖ ≤ ω+2*g at hμ
    have hr : R ≤ 4/25 := by
      have ht := norm_sub_norm_le (mean q) ((a*s:ℝ):ℂ)
      rw [norm_sub_rev,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg hap.le hs0)] at ht
      have haa := pow_le_pow_left₀ hap.le ha 2
      change ‖mean q‖ ≤ _
      nlinarith only [ht,hμ,hdev,le_of_not_ge hhigh,mul_le_of_le_one_right hap.le hs,
        mul_le_of_le_one_right (sq_nonneg a) hs,ha,haa]
    have hμL : (67/100)*a*s ≤ (mean q).re := by
      have he := (Complex.re_le_norm (((a*s:ℝ):ℂ)-mean q)).trans hμ
      rw [Complex.sub_re,Complex.ofReal_re] at he
      nlinarith only [he,hdev,le_of_not_ge hhigh,
        mul_le_mul_of_nonneg_right ha (mul_nonneg hap.le hs0)]
    have hqu j : ‖q j‖ ≤ 1 := by
      change ‖((a:ℂ)-ζ j)⁻¹‖ ≤ 1
      exact (norm_inv _).trans_le (inv_le_one_of_one_le₀ (hfar j).le)
    have hrem := small_mark_remainder hm q hqu hap hsL hμL hY
    have htest := direct_physical_integral_bound hm0 z i v.mark_eq v.simple ζ hζ (le_refl K) (le_refl M)
    have hcoef : (m:ℝ)/((m:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hmid := (mul_le_of_le_one_left (by positivity : 0 ≤ M*R*(Real.sqrt s)^m) hcoef).trans
      ((mul_le_of_le_one_right (mul_nonneg hM0 (show 0≤R from norm_nonneg _))
        (pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hs))).trans
        (mul_le_mul hM hr (show 0≤R from norm_nonneg _) (by norm_num)))
    change 1 ≤ K^m+((m:ℝ)/((m:ℝ)+1))*(M*R*(Real.sqrt s)^m)+_ at htest
    linarith only [htest,hp',hmid,hrem]

theorem EndpointViolation.tenth_deviation_gt_from300 {m : ℕ} (hm : 299 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a ≤ 1/10) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots) :
    a*secondMoment (reciprocalFamily a ζ)/4 < (∑ j,|‖z j‖-1|)/((m:ℝ)+1) := by
  exact v.three_twentyfifths_deviation_gt_from300 hm (by linarith) ζ hζ

end Borcea
