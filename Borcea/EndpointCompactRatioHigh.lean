import Borcea.EndpointCompactTenth

namespace Borcea
open BorceaVariance

theorem compact_pow_le_reciprocal {m : ℕ} {g N H : ℝ} (_hg : 0≤g) (hg1 : g≤1)
    (hN : 0<N) (hNH : N≤Real.exp H) (hH : H≤(m:ℝ)*g) :
    (1-g)^m≤1/N := by
  have hp := pow_le_pow_left₀ (sub_nonneg.mpr hg1)
    (show 1-g≤Real.exp (-g) by linarith only [Real.add_one_le_exp (-g)]) m
  rw [←Real.exp_nat_mul,mul_neg,Real.exp_neg,←one_div] at hp
  exact hp.trans (one_div_le_one_div_of_le hN (hNH.trans (Real.exp_le_exp.mpr hH)))

private theorem ratio_power_sum {m : ℕ} {s a d N H : ℝ} (hd : 0<d) (hN : 30≤N)
    (hNH : N≤Real.exp H) (hH : H≤((m-1:ℕ):ℝ)*(d^2/64)) (hsize : 200≤(m:ℝ)*d^2)
    (hA : 2*a^2*s/d^2≤(2/5)*N) (hk : 0≤1-d^2/(2*32)) :
    (1-d^2/(2*32))^m+min (a^2*(m:ℝ)) (2*a^2*s/d^2)*(1-d^2/(2*32))^(m-1)+4/((m:ℝ)*d^2)<1/2 := by
  norm_num1 at hk ⊢
  let k := 1-d^2/64
  have hN0 : 0<N := by linarith
  have hkP := compact_pow_le_reciprocal (m:=m-1) (by positivity : 0≤d^2/64)
    (by linarith only [hk]) hN0 hNH hH
  have hkm := (pow_le_pow_of_le_one hk (sub_le_self _ (by positivity)) (Nat.sub_le m 1)).trans hkP
  have hsmall := hkm.trans (one_div_le_one_div_of_le (by norm_num : 0<(30:ℝ)) hN)
  have hmul := mul_le_mul ((min_le_right (a^2*(m:ℝ)) _).trans hA) hkP (pow_nonneg hk _) (by positivity : 0≤2/5*N)
  have hh : (2/5*N)*(1/N)=2/5 := by field_simp
  rw [hh] at hmul
  have hf : 4/((m:ℝ)*d^2)≤1/50 := (div_le_iff₀ (by linarith only [hsize])).mpr (by linarith)
  linarith only [hsmall,hmul,hf]

theorem compact_exp_nat_floor (k : ℕ) : (27/10:ℝ)^k≤Real.exp (k:ℝ) := by
  have h := pow_le_pow_left₀ (by norm_num : 0≤(27/10:ℝ)) (by linarith only [Real.exp_one_gt_d9] : (27/10:ℝ)≤Real.exp 1) k
  simpa only [←Real.exp_nat_mul,mul_one] using h

theorem EndpointViolation.compact_ratio_high_320000 {m : ℕ} (hm : 320000≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6)
    (hμ : (7/20)*a*secondMoment (reciprocalFamily a ζ)≤(mean (reciprocalFamily a ζ)).re)
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4 ≤ (∑ j, |‖z j‖-1|)/((m:ℝ)+1)) : False := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let d := min (1/4) ((7/20)*a*s)
  have ha0 := v.radius_pos
  have hmR : (320000:ℝ)≤m := by exact_mod_cast hm
  have hsf : 1/(1+a)^2 ≤ s := by
    have lo := v.floor
    rw [←hζ,v.mark_eq] at lo
    simpa [s,q,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
      Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,←inv_pow] using lo
  have hs : 0<s := lt_of_lt_of_le (by positivity) hsf
  have hf j : 1<‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hs1 : s≤1 := (secondMoment_reciprocal_lt_one (by omega) a ζ hf).le
  have hsF := (div_le_iff₀ (by positivity)).mp hsf
  have floor (k : ℝ) (hk : 0<k) (h : (1+a)^2≤k*a) : 1/k ≤ a*s :=
    (div_le_iff₀ hk).mpr (by nlinarith only [hsF,mul_le_mul_of_nonneg_right h hs.le])
  have has : 1/13≤a*s := by
    apply floor 13 (by norm_num)
    by_cases h : a≤1
    · nlinarith only [ha,mul_le_mul_of_nonneg_left h ha0.le]
    · nlinarith only [le_of_not_ge h,mul_le_mul_of_nonneg_left ha6 ha0.le]
  have hdu : d≤1/4 := min_le_left _ _
  have hdv : d≤(7/20)*a*s := min_le_right _ _
  have hd : 0<d := lt_min (by norm_num) (by positivity)
  have hdd : 1/38≤d := le_min (by norm_num) (by linarith only [has])
  have hsize : 200≤(m:ℝ)*d^2 := by
    have hh := mul_le_mul hmR (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/38) hdd 2) (sq_nonneg _) (by norm_num)
    linarith only [hh]
  have hω : 32≤((m+1:ℕ):ℝ)*(a*s/4)^2 := by
    push_cast
    have hw := mul_le_mul hmR (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/52) (by linarith only [has] : 1/52≤a*s/4) 2) (sq_nonneg _) (by norm_num)
    nlinarith only [hw,sq_nonneg (a*s/4)]
  apply v.compact_median_sloped_excludes (by omega) ζ hζ ha6 hd hdu (by change d≤a*s/2; nlinarith only [hdv,mul_nonneg ha0.le hs.le])
    (D:=32) (by norm_num) le_rfl (Or.inr ⟨le_rfl,hω⟩) _ (hdv.trans hμ) hdev
  dsimp only
  intro hk
  let T := (1-d^2/(2*32))^m+min (a^2*(m:ℝ)) (2*a^2*s/d^2)*(1-d^2/(2*32))^(m-1)+4/((m:ℝ)*d^2)<1/2
  change T
  have cell (k l N H : ℝ) (hk0 : 0<k) (hl : 0<l) (hD : l≤s) (hK : 1/k≤a*s)
      (hN : 30≤N) (hNH : N≤Real.exp H) (hc : 7/(20*k)≤1/4)
      (hH : H≤319999*(7/(20*k))^2/64)
      (hcap : 32*a^2 ≤ (2/5)*N) (hslope : 800≤(2/5)*N*49*l) : T := by
    have hdK : 7/(20*k)≤d := le_min hc (by
      have hh := mul_le_mul_of_nonneg_left hK (by norm_num : (0:ℝ)≤7/20)
      convert hh using 1 <;> ring)
    have hex : H≤((m-1:ℕ):ℝ)*(d^2/64) := by
      have htm : (319999:ℝ)≤((m-1:ℕ):ℝ) := by exact_mod_cast (show 319999≤m-1 by omega)
      have he := mul_le_mul htm (pow_le_pow_left₀ (by positivity : 0≤7/(20*k)) hdK 2) (sq_nonneg _) (by norm_num)
      linarith only [hH,he]
    apply ratio_power_sum hd hN hNH hex hsize _ hk
    rw [div_le_iff₀ (sq_pos_of_pos hd)]
    rcases le_total (1/4:ℝ) ((7/20)*a*s) with hleft | hright
    · rw [show d=1/4 from min_eq_left hleft]
      nlinarith only [hcap,mul_le_mul_of_nonneg_left hs1 (sq_nonneg a)]
    · rw [show d=(7/20)*a*s from min_eq_right hright]
      have hS := mul_le_mul_of_nonneg_left hD (by linarith : 0≤(2/5)*N*49)
      nlinarith only [mul_le_mul_of_nonneg_left (hslope.trans hS) (mul_nonneg (sq_nonneg a) hs.le)]
  by_cases h0 : a≤1/8
  · apply cell (121/10) (64/81) 53 4 (by norm_num) (by norm_num)
      ((one_div_le_one_div_of_le (by positivity : 0<(1+a)^2)
        (pow_le_pow_left₀ (by linarith : 0≤1+a) (by linarith : 1+a≤9/8) 2)).trans' (by norm_num) |>.trans hsf)
      (floor _ (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h0),ha]))
      (by norm_num) ((by norm_num : (53:ℝ)≤(27/10)^4).trans (compact_exp_nat_floor 4)) (by norm_num) (by norm_num)
      (by nlinarith only [pow_le_pow_left₀ ha0.le h0 2]) (by norm_num)
  by_cases h1 : a≤1/2
  · have hsmall : 4/9≤s := ((one_div_le_one_div_of_le (by positivity : 0<(1+a)^2)
      (pow_le_pow_left₀ (by linarith : 0≤1+a) (by linarith : 1+a≤3/2) 2)).trans' (by norm_num)).trans hsf
    apply cell 11 (4/9) 140 5 (by norm_num) (by norm_num) hsmall
      (floor _ (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h0)) (sub_nonneg.mpr h1),le_of_not_ge h0]))
      (by norm_num) ((by norm_num : (140:ℝ)≤(27/10)^5).trans (compact_exp_nat_floor 5)) (by norm_num) (by norm_num)
      (by nlinarith only [pow_le_pow_left₀ ha0.le h1 2]) (by norm_num)
  have hbig : 1/49≤s := ((one_div_le_one_div_of_le (by positivity : 0<(1+a)^2)
    (pow_le_pow_left₀ (by linarith : 0≤1+a) (by linarith : 1+a≤7) 2)).trans' (by norm_num)).trans hsf
  have hE : (3000:ℝ) ≤ Real.exp (17/2) := by
    have h8 := compact_exp_nat_floor 8
    have hh := mul_le_mul h8 (Real.add_one_le_exp (1/2)) (by norm_num) (Real.exp_pos _).le
    rw [←Real.exp_add] at hh
    norm_num at hh ⊢
    linarith only [hh]
  apply cell (33/4) (1/49) 3000 (17/2) (by norm_num) (by norm_num) hbig
    (floor _ (by norm_num) (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h1)) (sub_nonneg.mpr ha6),le_of_not_ge h1]))
    (by norm_num) hE (by norm_num) (by norm_num)
    (by nlinarith only [pow_le_pow_left₀ ha0.le ha6 2]) (by norm_num)

end Borcea
