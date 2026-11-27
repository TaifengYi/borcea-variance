import Borcea.EndpointSmallMarkCentroid
import Borcea.EndpointInnerMoment
import Borcea.EndpointGaussianComplete

namespace Borcea
open BorceaVariance MeasureTheory Set

/-- The low angular moment branch of the small geometric median disk. -/
theorem EndpointViolation.small_mark_low_angle_of_reciprocal_sum
    (sector : ∀ L c : ℂ, 0 ≤ L.re → (81/100:ℝ) ≤ c.re → ‖c‖ ≤ 1 →
      (89/100:ℝ) ≤ (1+‖L‖)*‖∫ t : ℝ in Ioi 0, Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖)
    {m : ℕ} (hm : 60000 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a ≤ 1/100) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hmb : ‖∑ j,reciprocalFamily a ζ j‖ ≤ (12/100)*(m:ℝ))
    (hI : (∑ j, (reciprocalFamily a ζ j).im^2)/(m:ℝ) ≤ 9/100) : False := by
  let q := reciprocalFamily a ζ
  let W := ∑ j, ‖q j‖^2
  let J := ∑ j, (q j).im^2
  let M := ∑ j, q j
  let Q := ∑ j, q j^2
  let V := Real.sqrt W+‖M‖
  have hp := v.radius_pos
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0<m)
  have hm2 : (60000:ℝ) ≤ m := by exact_mod_cast hm
  have hW0 : 0 ≤ W := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  obtain ⟨hWu,hWl,hM,hJ,hQr,hQn,hM2⟩ := v.gaussian_reciprocal_moments (by omega) ζ hζ
  change W ≤ (m:ℝ) at hWu
  change (m:ℝ) ≤ (1+a)^2*W at hWl
  change 0 ≤ M.re at hM
  change a*J ≤ 2*(1+a)*M.re at hJ
  change Q.re=W-2*J at hQr
  change ‖Q‖ ≤ W at hQn
  change a*‖M‖^2 ≤ 2*(m:ℝ)*M.re at hM2
  have hratio : (m:ℝ) ≤ (1021/1000)*W := hWl.trans (mul_le_mul_of_nonneg_right
    (by nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (show 0≤2+a+1/100 by linarith)] : (1+a)^2≤1021/1000) hW0)
  have hj : J ≤ (9/100)*(m:ℝ) := (div_le_iff₀ hm0).mp hI
  have hq : (81/100)*W ≤ Q.re := by linarith only [hQr,hj,hratio,hW0]
  have hn : 0 < (m:ℝ)+1 := by positivity
  have hmass := v.mass_gt_log_cut (by omega)
  rw [←hζ,v.mark_eq] at hmass
  have he (j : Fin m) : (‖(a:ℂ)-ζ j‖^2)⁻¹ = ‖q j‖^2 := by simp [q,reciprocalFamily]
  simp only [Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn,Function.comp_def,
    dist_eq_norm,Nat.cast_add,Nat.cast_one,he] at hmass
  have hcut : 2*(Real.log ((m:ℝ)+1)-1) ≤ a^2*W := hmass.le
  have hlog : 10 ≤ Real.log ((m:ℝ)+1) := by
    apply (Real.le_log_iff_exp_le hn).mpr
    rw [show (10:ℝ)=(10:ℕ)*1 by norm_num,Real.exp_nat_mul]
    nlinarith only [pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 10,hm2]
  have hw : 10000 ≤ W := by linarith
  change ‖M‖ ≤ (12/100)*(m:ℝ) at hmb
  have hroot : Real.sqrt W ≤ W/100 := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith only [mul_nonneg hW0 (sub_nonneg.mpr hw)]
  have hv : V ≤ (7/50)*W := by dsimp only [V]; linarith
  let s : Multiset ℂ := List.ofFn q
  have Hs : s.sum = M := by simp [s,M,List.sum_ofFn]
  have Hw : (s.map (fun q => ‖q‖^2)).sum = W := by simp [s,W,List.sum_ofFn,List.map_ofFn,Function.comp_def]
  have Hq : (s.map (fun q => q^2)).sum = Q := by simp [s,Q,List.sum_ofFn,List.map_ofFn,Function.comp_def]
  have hs (x : ℂ) (hx : x ∈ s) : ‖x‖ ≤ 1 := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (show x∈List.ofFn q from hx)
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    have hh := v.outside _ (Polynomial.isRoot_of_mem_roots hj)
    change ‖((a:ℂ)-ζ j)⁻¹‖≤1
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (by simpa only [v.mark_eq,dist_eq_norm] using hh.le)
  apply v.middle_gaussian_contradiction_of_mass sector (by omega) ζ hζ (C:=7/50) (T:=1/5)
    (by norm_num) (by norm_num) (by norm_num)
  · exact ⟨by change 216≤W; linarith only [hw],hWu,hM,hq,hQn,by change V≤_; linarith only [hv]⟩
  · apply small_mark_local_tail_tenth_log hp (by linarith : a ≤ 9/50) (by linarith : 0<W) hn
      (by linarith) hlog hcut (by change V≤_; linarith only [hv,hW0])
    intro u hua huh
    have hb := middle_small_side_decay s hs (Hs ▸ hM) (by rw [Hw,Hq]; exact hq) (hp.le.trans hua) huh
    simpa [s,Hw,List.prod_ofFn,List.map_ofFn,List.sum_ofFn,Function.comp_def,W] using hb

/-- The low angular moment branch of the small geometric median disk. -/
theorem EndpointViolation.small_mark_low_angle_exclusion_of_sector
    (sector : ∀ L c : ℂ, 0 ≤ L.re → (81/100:ℝ) ≤ c.re → ‖c‖ ≤ 1 →
      (89/100:ℝ) ≤ (1+‖L‖)*‖∫ t : ℝ in Ioi 0, Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖)
    {m : ℕ} (hm : 148 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a ≤ 1/1000) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hI : (∑ j, (reciprocalFamily a ζ j).im^2)/(m:ℝ) ≤ 9/100) : False := by
  have hp := v.radius_pos
  have hmR : (148:ℝ)≤m := by exact_mod_cast hm
  have hm0 : 0<(m:ℝ) := by linarith
  have hl2 : 2 ≤ Real.log ((m:ℝ)+1) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    rw [show (2:ℝ)=(2:ℕ)*1 by norm_num,Real.exp_nat_mul]
    nlinarith only [pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 2,hmR]
  have hs := secondMoment_reciprocal_lt_one (by omega : 0<m) a ζ (fun j => by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj))
  have ht := v.inner_reciprocal_moment hm (by linarith) ζ hζ
  have hl := Real.log_le_sub_one_of_pos (show 0<1+a^2 by positivity)
  have hm2 : 2000000 ≤ m := by
    exact_mod_cast (show (2000000:ℝ) ≤ m by
      nlinarith only [ht,hl2,mul_le_mul_of_nonneg_left hs.le hm0.le,
        mul_le_mul_of_nonneg_left hl hm0.le,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le ha 2) hm0.le])
  exact v.small_mark_low_angle_of_reciprocal_sum sector (by omega) (by linarith) ζ hζ
    (v.small_mark_reciprocal_sum hm2 ha ζ hζ) hI

/-- At every degree from 149 a violation within one thousandth of the
normalized median radius has angular moment above nine hundredths. -/
theorem EndpointViolation.small_mark_angular_moment_gt {m : ℕ} (hm : 148 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a ≤ 1/1000) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    9/100 < (∑ j, (reciprocalFamily a ζ j).im^2)/(m:ℝ) :=
  lt_of_not_ge (v.small_mark_low_angle_exclusion_of_sector endpoint_gaussian_sector hm ha ζ hζ)

end Borcea

