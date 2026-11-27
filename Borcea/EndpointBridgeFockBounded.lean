import Borcea.EndpointBridgeOrdinaryFock
import Borcea.EndpointSmallMassSound
import Borcea.EndpointTenthBoundedMass

namespace Borcea
open BorceaVariance MeasureTheory Set

theorem subunit_direct_at_time {m : ℕ} (q : Fin m → ℂ) (hq : ∀ j, ‖q j‖ ≤ 1)
    {a t : ℝ} (ha : 0≤a) (ha1 : a<1) (ht : 0≤t) (ht1 : t≤1) :
    directMajorant q a t ≤ (m:ℝ)/(1-a*t)*‖originProduct q a t‖ := by
  let F (j : Fin m) := (1:ℂ)-(a:ℂ)*(t:ℂ)*q j
  have hh j : (1-a*t:ℝ) ≤ ‖F j‖ := by
    have htr := norm_sub_le ((1:ℂ)-(a:ℂ)*(t:ℂ)*q j) (-(a:ℂ)*(t:ℂ)*q j)
    rw [show (1:ℂ)-(a:ℂ)*(t:ℂ)*q j-(-(a:ℂ)*(t:ℂ)*q j)=1 by ring,norm_one] at htr
    simp only [norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg ha,Real.norm_of_nonneg ht] at htr
    change 1-a*t≤‖(1:ℂ)-(a:ℂ)*(t:ℂ)*q j‖
    nlinarith only [htr,mul_le_of_le_one_right (mul_nonneg ha ht) (hq j)]
  have prod j : (∏ k ∈ Finset.univ.erase j, ‖F k‖) ≤ ‖originProduct q a t‖/(1-a*t) := by
    rw [le_div_iff₀ (by linarith only [ha1,mul_le_of_le_one_right ha ht1] : 0<1-a*t),originProduct,QuadraticTangZhang.originProduct,norm_prod]
    change _ ≤ ∏ k, ‖F k‖
    rw [←Finset.mul_prod_erase Finset.univ (fun k => ‖F k‖) (Finset.mem_univ j)]
    nlinarith only [mul_le_mul_of_nonneg_left (hh j) (Finset.prod_nonneg (s:=Finset.univ.erase j)
      (fun k _ => norm_nonneg (F k)))]
  calc
    _ ≤ ∑ _j : Fin m, ‖originProduct q a t‖/(1-a*t) := by
      apply Finset.sum_le_sum
      intro j _
      have hq2 : ‖q j‖^2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) (hq j) 2
      apply (mul_le_of_le_one_left (Finset.prod_nonneg (s:=Finset.univ.erase j)
        (fun k _ => norm_nonneg (F k))) hq2).trans (prod j)
    _ = _ := by simp; ring

namespace CompactFock
open SmallMassGrid

def exponentFrom (l A U x : ℚ) : ℚ := 1-l*x+A/5+U*((1-x)^2+(1/5)^2)/2
def cap (U x y : ℚ) : ℚ := max 1 (U*y*(1-x)-1)
def majorantFrom (l A N U x y : ℚ) : ℚ :=
  min 1 ((⌈1000000*(posExp (exponentFrom l A U x)*TenthFockGrid.pick (cap U x y) (5*y)/N)⌉₊:ℚ)/1000000)
def omittedFrom (l A N U x y : ℚ) : ℚ := majorantFrom l A N U x y / (1-A*y)
def stepFrom (l A N U : ℚ) (j : ℕ) : ℚ :=
  ((2*j+1:ℕ):ℚ)/(2*128^2)*omittedFrom l A N U (node j) (node (j+1))
def priceFrom (l c A N U : ℚ) : ℚ :=
  majorantFrom l A N U 1 1 + A + c + U*(∑ j ∈ Finset.range 128,stepFrom l A N U j)

abbrev exponent := exponentFrom 0
abbrev majorant := majorantFrom 0
abbrev omitted := omittedFrom 0
abbrev step := stepFrom 0

def price (A N U : ℚ) := priceFrom 0 (1/25) A N U

theorem cast_pick (L W : ℚ) : (TenthFockGrid.pick L W:ℝ)=probePick (L:ℝ) (W:ℝ) := by
  unfold TenthFockGrid.pick probePick
  split_ifs with h h' h' <;> try (push_cast; rfl)
  · exact (h' (by exact_mod_cast h)).elim
  · exact (h (by exact_mod_cast h')).elim

theorem majorant_from_sound {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    {l A N : ℚ} (hl0 : 0≤(l:ℝ)) (hℓ : (l:ℝ)≤a) (ha : a≤A) (hA : (A:ℝ)≤1/5) (hN : 0<(N:ℝ)) (hn : (N:ℝ)≤‖(rootPoly z).derivative.eval (z i)‖) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {L U x y : ℚ} (hl : 0<L) (hu : U≤16) (hL : (L:ℝ)≤(m:ℝ)*a^2) (hU : (m:ℝ)*a^2≤U)
    {t : ℝ} (hx : 0≤(x:ℝ)) (hxt : (x:ℝ)≤t) (hty : t≤(y:ℝ)) (hy1 : (y:ℝ)≤1) :
    ‖originProduct (reciprocalFamily a ζ) a t‖≤(majorantFrom l A N U x y:ℝ) := by
  let mass := (m:ℝ)*a^2
  let q := reciprocalFamily a ζ
  have hlR := Rat.cast_pos (K:=ℝ) |>.mpr hl
  have hut : (U:ℝ)≤16 := by exact_mod_cast hu
  have hmpos : 0<mass := hlR.trans_le hL
  have hu0 : 0≤(U:ℝ) := hmpos.le.trans hU
  have ht0 := hx.trans hxt
  have ht1 := hty.trans hy1
  have hx1 := hxt.trans ht1
  have hage := v.compact_ordinary_fock_product_denominator (by omega : 148≤m) (by linarith only [ha,hA]) ζ hζ hN hn ht0 ht1
    (by norm_num : (0:ℝ)<1/5) (by nlinarith only [ha,hA,mul_nonneg v.radius_pos.le ht0])
  change ‖originProduct q a t‖≤Real.exp (1-a*t+1/5*a+mass*((1-t)^2+(1/5)^2)/2)*
    probePick |1-mass*t*(1-t)| (t/(1/5))/(N:ℝ) at hage
  have hé : 1-a*t+1/5*a+mass*((1-t)^2+(1/5)^2)/2≤(exponentFrom l A U x:ℝ) := by
    simp only [exponentFrom,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,
      Rat.cast_mul,Rat.cast_pow,Rat.cast_sub]
    have hs := pow_le_pow_left₀ (sub_nonneg.mpr ht1) (sub_le_sub_left hxt 1) 2
    nlinarith only [ha,mul_le_mul hℓ hxt hx v.radius_pos.le,mul_le_mul hU (add_le_add_left hs ((1/5:ℝ)^2)) (by positivity) hu0]
  have harg : exponentFrom l A U x<256 := by
    apply (Rat.cast_lt (K:=ℝ)).mp
    simp only [exponentFrom,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_mul,
      Rat.cast_pow,Rat.cast_sub]
    nlinarith only [hA,mul_nonneg hl0 hx,mul_le_mul hut (add_le_add_left (pow_le_pow_left₀ (sub_nonneg.mpr hx1)
      (show 1-(x:ℝ)≤1 from by linarith) 2) ((1/5:ℝ)^2)) (by positivity) (by norm_num : (0:ℝ)≤16)]
  have hCap : |1-mass*t*(1-t)|≤(cap U x y:ℝ) := by
    rw [abs_le]
    simp only [cap,Rat.cast_max,Rat.cast_sub,Rat.cast_mul,Rat.cast_one]
    constructor
    · have hh := mul_le_mul (mul_le_mul hU hty ht0 hu0) (sub_le_sub_left hxt 1)
        (sub_nonneg.mpr ht1) (mul_nonneg hu0 (ht0.trans hty))
      linarith only [hh, le_max_right (1:ℝ) ((U:ℝ)*y*(1-x)-1)]
    · exact (by linarith only [mul_nonneg (mul_nonneg hmpos.le ht0) (sub_nonneg.mpr ht1)] :
        1-mass*t*(1-t)≤1).trans (le_max_left _ _)
  have hpk := probePick_mono (abs_nonneg (1-mass*t*(1-t))) (by positivity : 0≤t/(1/5))
    hCap (show t/(1/5)≤((5*y:ℚ):ℝ) by push_cast; linarith only [hty])
  rw [←cast_pick] at hpk
  have hpk0 : 0≤probePick |1-mass*t*(1-t)| (t/(1/5)) := by
    have hh := probePick_majorizes (abs_nonneg (1-mass*t*(1-t))) (by positivity : 0≤t/(1/5))
      (by norm_num : (0:ℝ)≤1)
    norm_num at hh
    linarith
  have he := (Real.exp_le_exp.mpr hé).trans (posExp_sound (exponentFrom l A U x) harg)
  have hprod := mul_le_mul he hpk hpk0 ((Real.exp_pos _).le.trans he)
  have hdiv := div_le_div_of_nonneg_right hprod hN.le
  change ‖originProduct q a t‖≤_
  rw [majorantFrom,Rat.cast_min,Rat.cast_one]
  apply le_min (v.tenth_product_le_one (by omega) ζ hζ ht0 ht1)
  apply (hage.trans hdiv).trans
  norm_cast
  rw [le_div_iff₀ (by norm_num : (0:ℚ)<1000000)]
  exact le_trans (by ring_nf; rfl) (Nat.le_ceil _)

private theorem integral_prefix_bound {c : ℕ} {f : ℝ→ℝ} (hf : Continuous f) {l A N U : ℚ}
    (h : ∀ j<c, ∀ t ∈ Icc (node j:ℝ) (node (j+1):ℝ), f t≤(omittedFrom l A N U (node j) (node (j+1)):ℝ)) :
    (∫t in (0:ℝ)..(node c:ℝ),t*f t) ≤ ((∑j ∈ Finset.range c,stepFrom l A N U j:ℚ):ℝ) := by
  let P (j : ℕ) := (node j:ℝ)
  have hn j : P j=(j:ℝ)/128 := by simp [P,node]
  have hp j : P j≤P (j+1) := by simp only [hn,Nat.cast_add,Nat.cast_one]; linarith
  have cF : Continuous (fun t : ℝ=>t*f t) := continuous_id.mul hf
  have S := intervalIntegral.sum_integral_adjacent_intervals (a:=P) (n:=c)
    (fun j _=>cF.intervalIntegrable (P j) (P (j+1)) (μ:=volume))
  rw [show P 0=0 by norm_num [hn]] at S
  rw [←S,Rat.cast_sum]
  apply Finset.sum_le_sum
  intro j hj
  let K := (omittedFrom l A N U (node j) (node (j+1)):ℝ)
  have hh := intervalIntegral.integral_mono_on (μ:=volume) (hp j) (cF.intervalIntegrable _ _)
    ((show Continuous (fun t : ℝ=>t*K) by fun_prop).intervalIntegrable _ _)
    (fun t ht=>mul_le_mul_of_nonneg_left (h j (Finset.mem_range.mp hj) t ht)
      ((show 0≤P j by rw [hn]; positivity).trans ht.1))
  rw [intervalIntegral.integral_mul_const,integral_id] at hh
  apply hh.trans_eq
  dsimp only [P,K,stepFrom,node]; push_cast; ring


theorem prefix_majorant {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {l A N U : ℚ} (hl0 : 0≤(l:ℝ)) (hℓ : (l:ℝ)≤a) (ha : 1/10≤a) (hA : a≤A) (hA1 : (A:ℝ)≤1/5) (hN : 0<(N:ℝ))
    (hn : (N:ℝ)≤‖(rootPoly z).derivative.eval (z i)‖) (hU : (m:ℝ)*a^2≤U) (hu : U≤16)
    {k : ℕ} (hk : k≤128) :
    (∫t in (0:ℝ)..(node k:ℝ), t*(directMajorant (reciprocalFamily a ζ) a t/(m:ℝ))) ≤
      ((∑j ∈ Finset.range k,stepFrom l A N U j:ℚ):ℝ) := by
  let q := reciprocalFamily a ζ
  have hm0 : 0<m := by omega
  have hmR : (299:ℝ)≤m := by exact_mod_cast hm
  have hmp : 0<(m:ℝ) := by linarith
  have hL : (1:ℝ)≤(m:ℝ)*a^2 := by nlinarith only [mul_le_mul hmR (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/10) ha 2) (by norm_num) hmp.le]
  have hpt {x y : ℚ} {t : ℝ} := @majorant_from_sound m hm z i a v l A N hl0 hℓ hA hA1 hN hn ζ hζ 1 U x y
    (by norm_num) hu (by simpa only [Rat.cast_one] using hL) hU t
  have hf : Continuous (fun t : ℝ => directMajorant q a t/(m:ℝ)) := by unfold directMajorant;fun_prop
  have hq j : ‖q j‖≤1 := by
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ]; simp
    change ‖((a:ℂ)-ζ j)⁻¹‖≤1; rw [norm_inv]
    exact inv_le_one_of_one_le₀ (by simpa only [v.mark_eq,dist_eq_norm] using (v.outside _ (Polynomial.isRoot_of_mem_roots hj)).le)
  apply integral_prefix_bound (c:=k) (l:=l) (A:=A) (N:=N) (U:=U) hf (by
    intro j hj t ht
    let y := (node (j+1):ℝ)
    have hy : y≤1 := by dsimp only [y,node]; push_cast;exact (div_le_one (by norm_num)).mpr (by exact_mod_cast (show j+1≤128 by omega))
    have h0 : 0≤(node j:ℝ) := by dsimp [node]; positivity
    have ht0 := h0.trans ht.1
    have ht1 := ht.2.trans hy
    have he := hpt h0 ht.1 ht.2 hy
    have hd := subunit_direct_at_time q hq v.radius_pos.le (by linarith only [hA,hA1]) ht0 ht1
    have hy0 := ht0.trans ht.2
    have hA0 := v.radius_pos.le.trans hA
    have hcost : 0<1-(A:ℝ)*y := by linarith only [hA1,mul_le_of_le_one_right hA0 hy]
    have hden : 1-(A:ℝ)*y≤1-a*t := by linarith only [mul_le_mul hA ht.2 ht0 hA0]
    have hh := div_le_div₀ ((norm_nonneg _).trans he) he hcost hden
    rw [omittedFrom];push_cast
    rw [div_le_iff₀ hmp]
    change _≤(majorantFrom l A N U (node j) (node (j+1)):ℝ)/(1-(A:ℝ)*y)*(m:ℝ)
    change ‖originProduct q a t‖/(1-a*t)≤_ at hh
    apply hd.trans
    calc _ = (‖originProduct q a t‖/(1-a*t))*(m:ℝ) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right hh hmp.le)

theorem exclude_from_marked {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {l c A N U : ℚ} (hl0 : 0≤(l:ℝ)) (hℓ : (l:ℝ)≤a) (ha : 1/10≤a) (hA : a≤A) (hA1 : (A:ℝ)≤1/5) (hN : 0<(N:ℝ))
    (hn : (N:ℝ)≤‖(rootPoly z).derivative.eval (z i)‖) (hU : (m:ℝ)*a^2≤U) (hu : U≤16)
    (hc : a+1/(((m:ℝ)+1)*a)+1/(m:ℝ)≤(A:ℝ)+c) (hP : priceFrom l c A N U<1) : False := by
  let q := reciprocalFamily a ζ
  have hm0 : 0<m := by omega
  have hmR : (299:ℝ)≤m := by exact_mod_cast hm
  have hmp : 0<(m:ℝ) := by linarith
  have hL : (1:ℝ)≤(m:ℝ)*a^2 := by nlinarith only [mul_le_mul hmR (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/10) ha 2) (by norm_num) hmp.le]
  have hpt {x y : ℚ} {t : ℝ} := @majorant_from_sound m hm z i a v l A N hl0 hℓ hA hA1 hN hn ζ hζ 1 U x y
    (by norm_num) hu (by simpa only [Rat.cast_one] using hL) hU t
  have hg := prefix_majorant hm v ζ hζ hl0 hℓ ha hA hA1 hN hn hU hu (k:=128) le_rfl
  rw [show (node 128:ℝ)=1 by norm_num [node]] at hg
  have hbound := hpt (x:=1) (y:=1) (t:=1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let K := a+1/(((m:ℝ)+1)*a)+1/(m:ℝ)
  have hK := v.signed_core_radius hm0 ζ hζ
  have hj := origin_core_integral_bound q a _ (physical_origin_identity z i v.mark_eq v.simple ζ hζ) hK
  have hK0 : 0≤K := by dsimp [K]; positivity [v.radius_pos]
  push_cast at hj
  have hrat : (m:ℝ)/((m:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have h := norm_add_le (originProduct q a 1+(m:ℂ)*(a:ℂ)*mean q*
    (∫ t in (0:ℝ)..1,originProduct q a t)) (originRemainder q a)
  rw [differential_identity hm0 q a,norm_one] at h
  have h₂ := norm_add_le (originProduct q a 1) ((m:ℂ)*(a:ℂ)*mean q*
    (∫ t in (0:ℝ)..1,originProduct q a t))
  have hraw : 1≤‖originProduct q a 1‖+K+a^2*(∫t in (0:ℝ)..1,t*directMajorant q a t) := by
    change _≤(m:ℝ)/((m:ℝ)+1)*K at hj
    linarith only [h,h₂,hj,mul_le_mul_of_nonneg_right hrat hK0,originRemainder_norm_le_direct_integral q a]
  have hK' : K≤(A:ℝ)+c := hc
  have hi : 0≤∫t in (0:ℝ)..1,t*(directMajorant q a t/(m:ℝ)) := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro t ht
    exact mul_nonneg ht.1 (div_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)) hmp.le)
  have hh := mul_le_mul hU hg hi ((by positivity : 0≤(m:ℝ)*a^2).trans hU)
  have heq : (m:ℝ)*a^2*(∫t in (0:ℝ)..1,t*(directMajorant q a t/(m:ℝ))) =
      a^2*(∫t in (0:ℝ)..1,t*directMajorant q a t) := by
    simp only [←mul_div_assoc,intervalIntegral.integral_div]
    field_simp
  have hp := (Rat.cast_lt (K:=ℝ)).mpr hP
  simp only [priceFrom,Rat.cast_add,Rat.cast_one,Rat.cast_mul] at hp
  change ‖originProduct q a 1‖≤_ at hbound
  linarith only [hp,hraw,hbound,hK',hh,heq]

theorem exclude_from {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {l c A N U : ℚ} (hl0 : 0≤(l:ℝ)) (hℓ : (l:ℝ)≤a) (ha : 1/10≤a) (hA : a≤A) (hA1 : (A:ℝ)≤1/5) (hN : 0<(N:ℝ))
    (hn : (N:ℝ)≤(m:ℝ)+1) (hU : (m:ℝ)*a^2≤U) (hu : U≤16)
    (hc : a+1/(((m:ℝ)+1)*a)+1/(m:ℝ)≤(A:ℝ)+c) (hP : priceFrom l c A N U<1) : False := by
  have hmark : (m:ℝ)+1≤‖(rootPoly z).derivative.eval (z i)‖ := by
    rw [norm_derivative_eq_critical_product]
    have hh : 1≤((rootPoly z).derivative.roots.map (dist (z i))).prod := by
      apply Multiset.one_le_prod
      intro y hy
      obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hy
      exact (v.outside _ (Polynomial.isRoot_of_mem_roots hw)).le
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hh (show 0≤(m:ℝ)+1 by positivity)]
  exact exclude_from_marked hm v ζ hζ hl0 hℓ ha hA hA1 hN (hn.trans hmark) hU hu hc hP

theorem exclude {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {A N U : ℚ} (ha : 1/10≤a) (hA : a≤A) (hA1 : (A:ℝ)≤1/5) (hN : 0<(N:ℝ))
    (hn : (N:ℝ)≤(m:ℝ)+1) (hU : (m:ℝ)*a^2≤U) (hu : U≤16) (hP : price A N U<1) : False := by
  have hmR : (299:ℝ)≤m := by exact_mod_cast hm
  apply exclude_from hm v ζ hζ (l:=0) (c:=1/25) (by norm_num) (by norm_num; exact v.radius_pos.le)
    ha hA hA1 hN hn hU hu _ hP
  push_cast
  have hma : (30:ℝ)≤((m:ℝ)+1)*a := by nlinarith only [mul_le_mul (by linarith only [hmR] : (300:ℝ)≤(m:ℝ)+1) ha (by norm_num) (by positivity)]
  linarith only [hA,one_div_le_one_div_of_le (by norm_num : 0<(30:ℝ)) hma,one_div_le_one_div_of_le (by norm_num : 0<(299:ℝ)) hmR]

end CompactFock
end Borcea
