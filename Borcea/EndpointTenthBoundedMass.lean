import Borcea.EndpointSmallMassSound
import Borcea.EndpointTenthFockProduct
import Borcea.EndpointAngularTruncation

namespace Borcea.TenthFockGrid
open BorceaVariance MeasureTheory Set SmallMassGrid

def pick (L W : ℚ) : ℚ := if 2*W≤L then L else W+L^2/(4*W)
def exponent (U x : ℚ) : ℚ := 1+1/50+U*((1-x)^2+(1/5)^2)/2
def cap (U x y : ℚ) : ℚ := max 1 (U*y*(1-x)-1)
def majorant (L U x y : ℚ) : ℚ :=
  min 1 ((⌈1000000*(posExp (exponent U x)*pick (cap U x y) (5*y)/(100*L))⌉₊:ℚ)/1000000)
def step (L U : ℚ) (j : ℕ) : ℚ :=
  ((2*j+1:ℕ):ℚ)/(2*128^2)*majorant L U (node j) (node (j+1))
def price (L U : ℚ) : ℚ :=
  majorant L U 1 1 + 55/1000 + U*(10/9)*(∑j ∈ Finset.range 128, step L U j)

private theorem cast_pick (L W : ℚ) : (pick L W:ℝ)=probePick (L:ℝ) (W:ℝ) := by
  unfold pick probePick
  split_ifs with h h' h' <;> try (push_cast; rfl)
  · exact (h' (by exact_mod_cast h)).elim
  · exact (h (by exact_mod_cast h')).elim

private theorem pt_sound {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a≤1/10) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {L U x y : ℚ} (hl : 0<L) (hu : U≤16) (hL : (L:ℝ)≤(m:ℝ)*a^2) (hU : (m:ℝ)*a^2≤U)
    {t : ℝ} (hx : 0≤(x:ℝ)) (hxt : (x:ℝ)≤t) (hty : t≤(y:ℝ)) (hy1 : (y:ℝ)≤1) :
    ‖originProduct (reciprocalFamily a ζ) a t‖≤(majorant L U x y:ℝ) := by
  let mass := (m:ℝ)*a^2
  let q := reciprocalFamily a ζ
  have hlR := Rat.cast_pos (K:=ℝ) |>.mpr hl
  have hut : (U:ℝ)≤16 := by exact_mod_cast hu
  have hmpos : 0<mass := hlR.trans_le hL
  have hu0 : 0≤(U:ℝ) := hmpos.le.trans hU
  have ht0 := hx.trans hxt
  have ht1 := hty.trans hy1
  have hx1 := hxt.trans ht1
  have hage := v.tenth_fock_product_bound (by omega : 148≤m) ha ζ hζ ht0 ht1
    (by norm_num : (0:ℝ)<1/5) (by norm_num)
  change ‖originProduct q a t‖≤Real.exp (1+1/5/10+mass*((1-t)^2+(1/5)^2)/2)*
    probePick |1-mass*t*(1-t)| (t/(1/5))/(100*mass) at hage
  have hé : 1+1/5/10+mass*((1-t)^2+(1/5)^2)/2≤(exponent U x:ℝ) := by
    simp only [exponent,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,
      Rat.cast_mul,Rat.cast_pow,Rat.cast_sub]
    have hs := pow_le_pow_left₀ (sub_nonneg.mpr ht1) (sub_le_sub_left hxt 1) 2
    nlinarith only [mul_le_mul hU (add_le_add_left hs ((1/5:ℝ)^2)) (by positivity) hu0]
  have harg : exponent U x<256 := by
    apply (Rat.cast_lt (K:=ℝ)).mp
    simp only [exponent,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_mul,
      Rat.cast_pow,Rat.cast_sub]
    nlinarith only [mul_le_mul hut (add_le_add_left (pow_le_pow_left₀ (sub_nonneg.mpr hx1)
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
  have he := (Real.exp_le_exp.mpr hé).trans (posExp_sound (exponent U x) harg)
  have hprod := mul_le_mul he hpk hpk0 ((Real.exp_pos _).le.trans he)
  have hnon := mul_nonneg (Real.exp_pos (1+1/5/10+mass*((1-t)^2+(1/5)^2)/2)).le hpk0
  have hdiv := div_le_div₀ (hnon.trans hprod) hprod (mul_pos (by norm_num : (0:ℝ)<100) hlR)
    (mul_le_mul_of_nonneg_left hL (by norm_num : (0:ℝ)≤100))
  change ‖originProduct q a t‖≤_
  rw [majorant,Rat.cast_min,Rat.cast_one]
  apply le_min (v.tenth_product_le_one (by omega) ζ hζ ht0 ht1)
  apply (hage.trans hdiv).trans
  norm_cast
  
  rw [le_div_iff₀ (by norm_num : (0:ℚ)<1000000)]
  exact le_trans (by ring_nf; rfl) (Nat.le_ceil _)

private theorem integral_bound {f : ℝ→ℝ} (hf : Continuous f) {L U : ℚ}
    (h : ∀ j<128, ∀ t ∈ Icc (node j:ℝ) (node (j+1):ℝ), f t≤(majorant L U (node j) (node (j+1)):ℝ)) :
    (∫t in (0:ℝ)..1,t*f t) ≤ ((∑j ∈ Finset.range 128,step L U j:ℚ):ℝ) := by
  let P (j : ℕ) := (node j:ℝ)
  have hn j : P j=(j:ℝ)/128 := by simp [P,node]
  have hp j : P j≤P (j+1) := by simp only [hn,Nat.cast_add,Nat.cast_one]; linarith
  have cF : Continuous (fun t : ℝ=>t*f t) := continuous_id.mul hf
  have S := intervalIntegral.sum_integral_adjacent_intervals (a:=P) (n:=128)
    (fun j _=>cF.intervalIntegrable (P j) (P (j+1)) (μ:=volume))
  rw [show P 0=0 by norm_num [hn],show P 128=1 by norm_num [hn]] at S
  rw [←S,Rat.cast_sum]
  apply Finset.sum_le_sum
  intro j hj
  let K := (majorant L U (node j) (node (j+1)):ℝ)
  have hh := intervalIntegral.integral_mono_on (μ:=volume) (hp j) (cF.intervalIntegrable _ _)
    ((show Continuous (fun t : ℝ=>t*K) by fun_prop).intervalIntegrable _ _)
    (fun t ht=>mul_le_mul_of_nonneg_left (h j (Finset.mem_range.mp hj) t ht)
      ((show 0≤P j by rw [hn]; positivity).trans ht.1))
  rw [intervalIntegral.integral_mul_const,integral_id] at hh
  apply hh.trans_eq
  dsimp only [P,K,step,node]; push_cast; ring

theorem no_violation {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a≤1/10) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {L U : ℚ} (hl : 0<L) (hu : U≤16) (hL : (L:ℝ)≤(m:ℝ)*a^2) (hU : (m:ℝ)*a^2≤U)
    (hprice : price L U < 1) : False := by
  let q := reciprocalFamily a ζ
  let f (t : ℝ) := ‖originProduct q a t‖
  let mass := (m:ℝ)*a^2
  have hm0 : 0≤mass := by dsimp [mass]; positivity
  have hf : Continuous f := by dsimp [f,originProduct,QuadraticTangZhang.originProduct]; fun_prop
  have hp {x y:ℚ} {t:ℝ} := @pt_sound m hm z i a v ha ζ hζ L U x y hl hu hL hU t
  have hsum := integral_bound (L:=L) (U:=U) hf (by
    intro j hj t ht
    apply hp (by simp [node]; positivity) ht.1 ht.2
    have h : (j:ℝ)+1≤128 := by exact_mod_cast (by omega : j+1≤128)
    simp [node]
    linarith)
  have he := hp (x:=1) (y:=1) (t:=1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hphys := v.angular_fraction_test_cap (by omega : 148≤m) ha le_rfl ζ hζ
    (by norm_num : (0:ℝ)≤1) le_rfl
  change 1≤f 1+‖mean q‖*(a*Real.exp (1+(m:ℝ)*(a*(1-1))^2/2))+
    mass/(1-(1/10:ℝ))*(∫t in (0:ℝ)..1,t*f t) at hphys
  norm_num only [sub_self,mul_zero,zero_pow (by decide : (2:ℕ)≠0),zero_div,add_zero] at hphys
  have hmu := v.tenth_drift_norm_le hm ha ζ hζ
  change ‖mean q‖≤2*a at hmu
  have hfee : ‖mean q‖*(a*Real.exp 1)≤55/1000 := by
    nlinarith only [mul_le_mul (mul_le_mul_of_nonneg_right hmu v.radius_pos.le)
      Real.exp_one_lt_d9.le (Real.exp_pos _).le (by nlinarith only [sq_nonneg a] : 0≤2*a*a),
      pow_le_pow_left₀ v.radius_pos.le ha 2]
  have hi0 : 0≤∫t in (0:ℝ)..1,t*f t :=
    intervalIntegral.integral_nonneg (by norm_num) (fun t ht=>mul_nonneg ht.1 (norm_nonneg _))
  have hoff := mul_le_mul hU hsum hi0 (hm0.trans hU)
  have hb : (price L U:ℝ)<1 := by exact_mod_cast hprice
  simp only [price,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat] at hb
  change f 1≤_ at he
  nlinarith only [hphys,he,hfee,hoff,hb]

end Borcea.TenthFockGrid

