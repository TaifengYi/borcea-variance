import Borcea.LargeAngularClosure
import Borcea.SmallPositiveDrift

namespace Borcea
open BorceaVariance MeasureTheory

/-- Retaining the length of the omitted factor costs only the marked radius
in the numerator of the linear decay rate. -/
private theorem retained_linear_integral {m : ℕ} (hm : 2 ≤ m) (q : Fin m → ℂ)
    (hq : ∀ j, ‖q j‖ ≤ 1) {a b r : ℝ} (ha : 0 ≤ a)
    (hg : 0 < r*b) (hg1 : r*b ≤ 1)
    (hκ : factorMean q a 1 ≤ 1-b/2)
    (hdel : a ≤ (1/2-r)*((m:ℝ)*b)) :
    (∫ t in (0:ℝ)..1, t*directMajorant q a t) ≤
      secondMoment q/((r*b)^2*((m:ℝ)+1)) := by
  have hmR : 0 < (m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hsub : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<m by omega))
  have hI : (∫ t in (0:ℝ)..1, t*directMajorant q a t) ≤
      ∫ t in (0:ℝ)..1, ((m:ℝ)*secondMoment q)*(t*(1-r*b*t)^(m-1)) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact (by unfold directMajorant; fun_prop : Continuous _).intervalIntegrable 0 1
    · exact (by fun_prop : Continuous _).intervalIntegrable 0 1
    intro t ht
    have hL : factorMean q a t ≤ 1-b/2*t := by
      simpa only [sub_sub_cancel] using factorMean_linear_majorant (by omega) q a hκ ht.1 ht.2
    have he := direct_retained_bound hm q hq ha le_rfl ht.1 le_rfl le_rfl hL
    have hb : 0 ≤ 1-r*b*t := by
      linarith [mul_le_mul hg1 ht.2 ht.1 (by norm_num : (0:ℝ)≤1)]
    have hbase : max 0 (((m:ℝ)*(1-b/2*t)-max 0 (1-a*t))/((m-1:ℕ):ℝ)) ≤ 1-r*b*t := by
      apply max_le hb
      rw [Nat.cast_sub (by omega),Nat.cast_one,div_le_iff₀ hsub]
      nlinarith only [le_max_right 0 (1-a*t),mul_le_mul_of_nonneg_right hdel ht.1,
        mul_nonneg hg.le ht.1]
    have h := he.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
      (pow_le_pow_left₀ (le_max_left 0 _) hbase (m-1)))
      (mul_nonneg hmR.le (QuadraticTangZhang.secondMoment_nonneg q)))
    exact (mul_le_mul_of_nonneg_left h ht.1).trans_eq (by ring)
  rw [intervalIntegral.integral_const_mul] at hI
  refine hI.trans ((mul_le_mul_of_nonneg_left (integral_linear_power_upper (m-1) hg hg1)
    (mul_nonneg hmR.le (QuadraticTangZhang.secondMoment_nonneg q))).trans_eq ?_)
  rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one,sub_add_cancel,
    show (m:ℝ)-1+2=(m:ℝ)+1 by ring]
  field_simp [hg.ne']

private theorem retained_drift_test {m : ℕ} (hm : 2 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    (ha : a ≤ 1/2)
    (hμ : a*secondMoment (reciprocalFamily a ζ) ≤ (mean (reciprocalFamily a ζ)).re)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hdel : a ≤ (1/2-r)*((m:ℝ)*(a^2*secondMoment (reciprocalFamily a ζ))))
    (hb : 0 < a^2*secondMoment (reciprocalFamily a ζ)) :
    let Y := (m:ℝ)*(a^2*secondMoment (reciprocalFamily a ζ))
    1 ≤ Real.exp (-Y/2)+a*Real.exp (1-a)+1/(r^2*Y) := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let b := a^2*s
  let Y := (m:ℝ)*b
  let κ := 1-b/2
  let M := a*Real.exp (1-a)
  have hmR : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hp := v.radius_pos
  have hfar (j : Fin m) : 1 < ‖(a:ℂ)-ζ j‖ := by
    have hh : ζ j ∈ (rootPoly z).derivative.roots := by rw [← hζ]; simp [List.mem_ofFn]
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hh)
  have hqu (j : Fin m) : ‖q j‖ ≤ 1 := (norm_inv _).trans_le (inv_le_one_of_one_le₀ (hfar j).le)
  have hs : s ≤ 1 := (secondMoment_reciprocal_lt_one (by omega) a ζ hfar).le
  have hs0 : 0 ≤ s := QuadraticTangZhang.secondMoment_nonneg q
  have hb' : b ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hs (sq_nonneg a)
    dsimp only [b]; nlinarith [pow_le_pow_left₀ hp.le ha 2]
  have hk0 : 0 ≤ κ := by dsimp only [κ]; linarith
  have hκ : factorMean q a 1 ≤ κ := by
    have hh := factorMean_sq_le_beta (by omega : 0 < m) q a 1
    change _ ≤ beta a (mean q) s 1 at hh
    dsimp [beta] at hh
    change a*s ≤ (mean q).re at hμ
    dsimp only [κ,b]
    nlinarith only [hh,mul_le_mul_of_nonneg_left hμ hp.le,hk0,
      sq_nonneg (b/2),factorMean_nonneg q a 1,sq_nonneg (factorMean q a 1-κ)]
  have hprod : ∏ j, ‖z j‖ ≤ M := by
    have he := unmarked_product_exterior (by omega : 2 ≤ m+1) z i 0
      (by simpa only [dist_zero_right] using v.total)
    simp only [dist_zero_right,v.mark_eq,Complex.norm_real,Real.norm_of_nonneg hp.le] at he
    rw [← Finset.mul_prod_erase Finset.univ (fun j => ‖z j‖) (Finset.mem_univ i),
      v.mark_eq,Complex.norm_real,Real.norm_of_nonneg hp.le]
    exact mul_le_mul_of_nonneg_left he hp.le
  have htest := direct_physical_integral_bound (by omega : 0 < m) z i v.mark_eq v.simple ζ hζ hκ hprod
  have hI := retained_linear_integral hm q hqu hp.le (mul_pos hr hb)
    (mul_le_one₀ hr1 (by exact hb.le) hb') hκ hdel
  have hrem : a^2*(∫ t in (0:ℝ)..1, t*directMajorant q a t) ≤ 1/(r^2*Y) := by
    apply (mul_le_mul_of_nonneg_left hI (sq_nonneg a)).trans
    rw [← mul_div_assoc]
    change b / ((r*b)^2*((m:ℝ)+1)) ≤ 1/(r^2*((m:ℝ)*b))
    have bp : 0 < b := hb
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [sq_nonneg (r*b)]
  have hpow : κ^m ≤ Real.exp (-Y/2) := by
    apply (pow_le_pow_left₀ hk0 (show κ ≤ Real.exp (-b/2) by
      dsimp only [κ]; linarith [Real.add_one_le_exp (-b/2)]) m).trans_eq
    rw [← Real.exp_nat_mul]; dsimp [Y]; congr 1; ring
  have hM0 : 0 ≤ M := mul_nonneg hp.le (Real.exp_pos _).le
  have hmid : (m:ℝ)/((m:ℝ)+1)*(M*‖mean q‖*(Real.sqrt s)^m) ≤ M := by
    have h₁ := QuadraticTangZhang.norm_meanComplex_le_one (by omega) q hs
    have h₂ := pow_le_one₀ (Real.sqrt_nonneg s) (Real.sqrt_le_one.mpr hs) (n:=m)
    have h₃ := mul_le_of_le_one_right hM0 h₁
    have h₄ := mul_le_of_le_one_right (mul_nonneg hM0 (norm_nonneg (mean q))) h₂
    exact (mul_le_of_le_one_left (by positivity)
      ((div_le_one (by positivity)).mpr (by linarith))).trans (h₄.trans h₃)
  exact htest.trans (add_le_add (add_le_add hpow hmid) hrem)

private theorem drift_numeric {a : ℝ} (ha : 21/100 ≤ a) (hb : a ≤ 1/2) :
    (68/25)*a/(1+a+a^2/2) + (1+a)^2/(299*(47/100)^2*a^2) < 99/100 := by
  rcases hb.eq_or_lt with rfl | hlt
  · norm_num
  have hp : 0 < a := by linarith
  let x := 100*a-21
  let y := 50-100*a
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hy : 0 < y := by dsimp [y]; linarith
  have hP : 0 < 17033965022329*y^4+578766099035200*x*y^3+
      1586330885525000*x^2*y^2+1069293593000000*x^3*y+90235681250000*x^4 := by positivity
  rw [div_add_div _ _ (by positivity) (by positivity),div_lt_iff₀ (by positivity)]
  dsimp only [x,y] at hP
  linarith only [hP]

/-- Throughout the inner half-radius disk, a strict endpoint violation in
any degree from 300 would have normalized real reciprocal drift below one. -/
theorem EndpointViolation.normalized_drift_lt_half {m : ℕ} (hm : 299 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a ≤ 1/2) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots) :
    (mean (reciprocalFamily a ζ)).re < a*secondMoment (reciprocalFamily a ζ) := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let b := a^2*s
  let Y := (m:ℝ)*b
  have hp := v.radius_pos
  have hmR : (299:ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : 0 < (m:ℝ) := by linarith
  have hmass := v.mass_gt_log_cut (by omega)
  rw [← hζ,v.mark_eq] at hmass
  have hsum : ((∑ j, ‖q j‖^2)) = (m:ℝ)*s := sum_sq_eq_card_mul_secondMoment (by omega) q
  have hlog : 2*(Real.log ((m:ℝ)+1)-1) < Y := by
    simp only [Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn,Function.comp_def,
      dist_eq_norm,Nat.cast_add,Nat.cast_one] at hmass
    have he (j : Fin m) : (‖(a:ℂ)-ζ j‖^2)⁻¹ = ‖q j‖^2 := by simp [q,reciprocalFamily]
    simp only [he,hsum] at hmass
    dsimp [Y,b]; linarith only [hmass]
  have hY : 9 ≤ Y := by
    have hE : Real.exp (11/2:ℝ) ≤ (m:ℝ)+1 := by
      apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
      rw [← Real.exp_nat_mul,show ((2:ℕ):ℝ)*(11/2)=(11:ℕ)*1 by norm_num,Real.exp_nat_mul]
      have he := pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_d9.le 11
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 300) (show 300 ≤ (m:ℝ)+1 by linarith) 2
      apply he.trans
      norm_num at hh ⊢
      linarith
    linarith [(Real.le_log_iff_exp_le (by positivity : 0 < (m:ℝ)+1)).mpr hE]
  have hdec : Real.exp (-Y/2) < 1/100 := by
    have he : Real.exp (-Y/2) < Real.exp (1-Real.log ((m:ℝ)+1)) :=
      Real.exp_lt_exp.mpr (by linarith)
    rw [Real.exp_sub,Real.exp_log (by positivity)] at he
    apply he.trans_le
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hs : 1/(1+a)^2 ≤ s := by
    have h := v.floor
    rw [← hζ,v.mark_eq] at h
    simpa [s,q,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
      Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,← inv_pow] using h
  have hfloor : 299*a^2 ≤ Y*(1+a)^2 := by
    have hx := (div_le_iff₀ (by positivity : 0 < (1+a)^2)).mp hs
    change 299*a^2 ≤ (m:ℝ)*(a^2*s)*(1+a)^2
    nlinarith only [mul_le_mul_of_nonneg_left hx (mul_nonneg hmpos.le (sq_nonneg a)),
      mul_le_mul_of_nonneg_right hmR (sq_nonneg a)]
  have hdel : a ≤ (1/2-47/100)*Y := by
    by_cases h : a ≤ 27/100
    · linarith
    · have hk := pow_le_pow_left₀ (show 0≤1+a by linarith) (show 1+a≤3/2 by linarith) 2
      have h₂ := mul_le_mul_of_nonneg_left hk (show 0≤Y by linarith)
      nlinarith only [hfloor,h₂,mul_le_mul_of_nonneg_right (le_of_not_ge h) hp.le,hp]
  have hE : a*Real.exp (1-a) ≤ (68/25)*a/(1+a+a^2/2) := by
    rw [Real.exp_sub,← mul_div_assoc]
    apply div_le_div₀ (by positivity) _ (by positivity) (Real.quadratic_le_exp_of_nonneg hp.le)
    nlinarith only [mul_le_mul_of_nonneg_left
      (show Real.exp 1 ≤ 68/25 by linarith [Real.exp_one_lt_d9]) hp.le]
  have bp : 0 < b := pos_of_mul_pos_right (by change 0<Y; linarith) hmpos.le
  by_contra! h
  have hx := retained_drift_test (by omega) v ζ hζ ha h (by norm_num : (0:ℝ)<47/100)
    (by norm_num) hdel bp
  change 1 ≤ Real.exp (-Y/2)+a*Real.exp (1-a)+1/((47/100)^2*Y) at hx
  by_cases ha₀ : a ≤ 21/100
  · have hrat : (68/25)*a/(1+a+a^2/2) ≤ 12/25 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [ha₀,sq_nonneg a]
    have hrec : 1/((47/100)^2*Y) ≤ 51/100 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  · have hrec : 1/((47/100)^2*Y) ≤ (1+a)^2/(299*(47/100)^2*a^2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hfloor]
    linarith only [hx,hdec,hE,hrec,drift_numeric (le_of_not_ge ha₀) ha]

end Borcea
