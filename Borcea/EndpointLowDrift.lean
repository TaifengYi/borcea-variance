import Borcea.EndpointMiddleGaussian
import Borcea.EndpointMiddleInnerTail

namespace Borcea
open BorceaVariance MeasureTheory Set

/-- The full small-mark Gaussian exclusion, including arbitrarily small positive marks. -/
theorem EndpointViolation.short_low_drift_false_of_sector
    (sector : ∀ L c : ℂ, 0 ≤ L.re → (81/100:ℝ) ≤ c.re → ‖c‖ ≤ 1 →
      (89/100:ℝ) ≤ (1+‖L‖)*‖∫ t : ℝ in Ioi 0, Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖)
    {m : ℕ} (hm : 100000000 ≤ m) (hlog : 100 ≤ Real.log ((m:ℝ)+1))
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a ≤ 9/50) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hd : (mean (reciprocalFamily a ζ)).re ≤ a*secondMoment (reciprocalFamily a ζ)/100) : False := by
  let q := reciprocalFamily a ζ
  let W := ∑ j, ‖q j‖^2
  let J := ∑ j, (q j).im^2
  let M := ∑ j, q j
  let Q := ∑ j, q j^2
  let V := Real.sqrt W+‖M‖
  have hp := v.radius_pos
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0<m)
  have hmR : (100000000:ℝ) ≤ m := by exact_mod_cast hm
  have hW0 : 0 ≤ W := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  obtain ⟨hWu,hWl,hM,hJ,hQr,hQn,hM2⟩ := v.gaussian_reciprocal_moments (by omega) ζ hζ
  change W ≤ (m:ℝ) at hWu
  change (m:ℝ) ≤ (1+a)^2*W at hWl
  change 0 ≤ M.re at hM
  change a*J ≤ 2*(1+a)*M.re at hJ
  change Q.re=W-2*J at hQr
  change ‖Q‖ ≤ W at hQn
  change a*‖M‖^2 ≤ 2*(m:ℝ)*M.re at hM2
  have hWd : W = (m:ℝ)*secondMoment q := sum_sq_eq_card_mul_secondMoment (by omega) q
  have hratio : (m:ℝ) ≤ (7/5)*W := hWl.trans (mul_le_mul_of_nonneg_right
    (by nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (show 0≤2+a+9/50 by linarith)] : (1+a)^2≤7/5) hW0)
  have hw : 1000000 ≤ W := by linarith
  have hX : M.re ≤ a*W/100 := by
    change (∑j,(q j).re)/(m:ℝ) ≤ a*secondMoment q/100 at hd
    rw [div_le_iff₀ hm0] at hd
    change (∑j,q j).re ≤ _
    rw [Complex.re_sum,hWd]; linarith only [hd]
  have hjb : J ≤ 3/100*W := by
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith only [hJ,mul_le_mul_of_nonneg_right (show 2*(1+a)≤3 by linarith) hM,hX]
  have hq : 81/100*W ≤ Q.re := by linarith
  have hmb : ‖M‖ ≤ (19/100)*W := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : (2:ℕ)≠0)).mp
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith only [hM2,mul_le_mul_of_nonneg_left hX hm0.le,
      mul_le_mul_of_nonneg_right hratio (mul_nonneg hp.le hW0),mul_nonneg hp.le (sq_nonneg W)]
  have hroot : Real.sqrt W ≤ W/1000 := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith only [mul_nonneg hW0 (sub_nonneg.mpr hw)]
  have hv : V ≤ W/5 := by dsimp only [V]; linarith
  have hmass := v.mass_gt_log_cut (by omega)
  rw [←hζ,v.mark_eq] at hmass
  have he (j : Fin m) : (‖(a:ℂ)-ζ j‖^2)⁻¹ = ‖q j‖^2 := by simp [q,reciprocalFamily]
  simp only [Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn,Function.comp_def,
    dist_eq_norm,Nat.cast_add,Nat.cast_one,he] at hmass
  have hcut : 2*(Real.log ((m:ℝ)+1)-1) ≤ a^2*W := hmass.le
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
  apply v.middle_gaussian_contradiction sector (by omega) ζ hζ (C:=1/5) (T:=1/20)
    (by norm_num) (by norm_num) (by norm_num)
  · exact ⟨hw,hWu,hM,hq,hQn,by change V≤_; linarith only [hv]⟩
  · apply small_mark_local_tail hp ha (by linarith : 0<W) (by positivity : 0<(m:ℝ)+1)
      (by linarith) hlog hcut hv
    intro u hua huh
    have hb := middle_small_side_decay s hs (Hs ▸ hM) (by rw [Hw,Hq]; exact hq) (hp.le.trans hua) huh
    simpa [s,Hw,List.prod_ofFn,List.map_ofFn,List.sum_ofFn,Function.comp_def,W] using hb

/-- A strict endpoint violation forces a positive drift on each side of
the small-mark boundary. -/
theorem EndpointViolation.low_drift_exclusion_of_sector
    (sector : ∀ L c : ℂ, 0 ≤ L.re → (81/100:ℝ) ≤ c.re → ‖c‖ ≤ 1 →
      (89/100:ℝ) ≤ (1+‖L‖)*‖∫ t : ℝ in Ioi 0, Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖)
    {m : ℕ} (hm : 100000000 ≤ m) (hlog : 100 ≤ Real.log ((m:ℝ)+1))
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha6 : a ≤ 6) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hd : if a ≤ 1/1000 then (mean (reciprocalFamily a ζ)).re ≤ a*secondMoment (reciprocalFamily a ζ)/100
      else (mean (reciprocalFamily a ζ)).re ≤ 1/(10^8:ℝ)) : False := by
  let q := reciprocalFamily a ζ
  have hmR : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0<m)
  by_cases hs : a ≤ 1/1000
  · rw [if_pos hs] at hd
    exact v.short_low_drift_false_of_sector sector hm hlog (by linarith) ζ hζ hd
  rw [if_neg hs] at hd
  by_cases hmid : 9/50 ≤ a
  · apply v.middle_low_drift_false_of_sector sector hm hmid ha6 ζ hζ
    change (∑j,(q j).re)/(m:ℝ) ≤ _ at hd
    rw [div_le_iff₀ hmR] at hd
    change ∑ j,(q j).re ≤ _
    linarith
  apply v.short_low_drift_false_of_sector sector hm hlog (le_of_not_ge hmid) ζ hζ
  obtain ⟨_,hfloor,_,_,_,_,_⟩ := v.gaussian_reciprocal_moments (by omega) ζ hζ
  have hW := sum_sq_eq_card_mul_secondMoment (by omega) q
  change (m:ℝ) ≤ (1+a)^2*(∑ j,‖q j‖^2) at hfloor
  rw [hW] at hfloor
  have h2 : (1+a)^2 ≤ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hmid))
      (show 0≤2+a+9/50 by linarith [v.radius_pos])]
  have hs2 : 1 ≤ 2*secondMoment q := by
    apply (mul_le_mul_iff_right₀ hmR).mp
    nlinarith only [hfloor,mul_le_mul_of_nonneg_right h2
      (mul_nonneg hmR.le (QuadraticTangZhang.secondMoment_nonneg q))]
  apply hd.trans
  change _ ≤ a*secondMoment q/100
  nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_ge hs) (QuadraticTangZhang.secondMoment_nonneg q),hs2]

end Borcea
