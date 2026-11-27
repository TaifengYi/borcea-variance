import Borcea.EndpointTenthMidGrid
import Borcea.EndpointSmallMassSound

set_option maxRecDepth 10000

namespace Borcea.TenthMid
open MeasureTheory Set
open SmallMassGrid (negExp posExp negExp_sound posExp_sound)

private noncomputable def earlyR (t : ℝ) := 35/1000*t+385/1000*t^2
private noncomputable def lateR (t : ℝ) := 43/100*t*(1-t)

@[simp] private theorem cast_early (t : ℚ) : (early t:ℝ)=earlyR (t:ℝ) := by simp [early,earlyR]
@[simp] private theorem cast_late (t : ℚ) : (late t:ℝ)=lateR (t:ℝ) := by simp [late,lateR]
@[simp] private theorem cast_node (j : ℕ) : (node j:ℝ)=(j:ℝ)/128 := by simp [node]

private theorem bound_product {X : ℝ} {f : ℝ → ℝ} {b : ℚ} (hb0 : 0≤b) (hb : (b:ℝ)≤X)
    {y : ℚ} {g t : ℝ} (hy : 0≤(y:ℝ)) (hg : (y:ℝ)≤g) (hf : f t ≤ Real.exp (-(X*g))) :
    f t ≤ (negExp (b*y):ℝ) := by
  apply hf.trans ((Real.exp_le_exp.mpr _).trans (negExp_sound _ (mul_nonneg hb0
    (by exact_mod_cast hy))))
  push_cast
  exact neg_le_neg (mul_le_mul hb hg hy (by linarith [show (0:ℝ)≤(b:ℝ) by exact_mod_cast hb0]))

theorem angular_grid_sound {X : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (hf0 : ∀ t, 0≤f t)
    (he : ∀ t ∈ Icc (0:ℝ) (1/2), f t ≤ Real.exp (-(X*(35/1000*t+385/1000*t^2))))
    (hl : ∀ t ∈ Icc (1/2:ℝ) 1, f t ≤ Real.exp (-(43/100*X*t*(1-t))))
    {b : ℕ} (hb : (lower b:ℝ) ≤ X) (hb' : X ≤ (upper b:ℝ)) (hg : good b = true) :
    ∃ H ∈ Icc (0:ℝ) 1, f H+(fee b:ℝ)*Real.exp (X*(1-H)^2/2)+
      X/(968/1000)*(∫ t in (0:ℝ)..H, t*f t) < 1 := by
  let K := stop b
  let p (j : ℕ) := (node j:ℝ)
  have ⟨hK,hP,hB⟩ := of_decide_eq_true hg
  change K≤128 at hK
  change probe b K < 256 at hP
  change bound b K < 1 at hB
  have hlow : 0 ≤ lower b := Nat.cast_nonneg _
  have hupQ : 0 ≤ upper b := add_nonneg hlow (Nat.cast_nonneg _)
  have hup : 0 ≤ (upper b:ℝ) := by exact_mod_cast hupQ
  have hfee : 0 ≤ (fee b:ℝ) := by dsimp [fee]; push_cast; positivity
  have h0 j : 0 ≤ p j := by simp [p]; positivity
  have hp j : p j ≤ p (j+1) := by simp [p]; push_cast; linarith
  have h1 j (hj : j≤128) : p j ≤ 1 := by
    have : (j:ℝ)≤128 := by exact_mod_cast hj
    simp only [p,cast_node]; linarith
  have hhalf j (hj : j≤64) : p j ≤ 1/2 := by
    have : (j:ℝ)≤64 := by exact_mod_cast hj
    simp only [p,cast_node]; linarith
  have hhalf' j (hj : 64≤j) : 1/2 ≤ p j := by
    have : 64≤(j:ℝ) := by exact_mod_cast hj
    simp only [p,cast_node]; linarith
  have he0 {t : ℝ} (ht : 0≤t) : 0≤earlyR t := by dsimp [earlyR]; positivity
  have hl0 {t : ℝ} (ht : 0≤t) (ht' : t≤1) : 0≤lateR t :=
    mul_nonneg (mul_nonneg (by norm_num) ht) (sub_nonneg.mpr ht')
  have HL (t : ℝ) (ht : t ∈ Icc (1/2:ℝ) 1) : f t ≤ Real.exp (-(X*lateR t)) := by
    simpa only [lateR,show X*(43/100*t*(1-t))=43/100*X*t*(1-t) by ring] using hl t ht
  have endpoint : f (p K) ≤ (negExp (lower b*point K):ℝ) := by
    by_cases hk : K≤64
    · rw [point,ite_eq_left hk]
      apply bound_product hlow hb (by simpa [p] using he0 (h0 K)) (by simp [p,earlyR]) (he (p K) ⟨h0 K,hhalf K hk⟩)
    · rw [point,ite_eq_right hk]
      apply bound_product hlow hb (by simpa [p] using hl0 (h0 K) (h1 K hK)) (by simp [p])
        (HL (p K) ⟨hhalf' K (by omega),h1 K hK⟩)
  have cellU (j : ℕ) (hj : j<K) (t : ℝ) (ht : t∈Icc (p j) (p (j+1))) :
      f t ≤ (negExp (lower b*cell j):ℝ) := by
    by_cases hk : j<64
    · rw [cell,ite_eq_left hk]
      apply bound_product hlow hb (by simpa [p] using he0 (h0 j)) _ (he t
        ⟨(h0 j).trans ht.1,ht.2.trans (hhalf _ (by omega))⟩)
      rw [cast_early]; change earlyR (p j) ≤ earlyR t
      dsimp only [earlyR]
      linarith only [ht.1,pow_le_pow_left₀ (h0 j) ht.1 2]
    · rw [cell,ite_eq_right hk]
      have hh := hhalf' j (by omega)
      have hu := h1 (j+1) (by omega)
      have tip := HL t ⟨hh.trans ht.1,ht.2.trans hu⟩
      apply bound_product hlow hb (by simpa [p] using hl0 (h0 (j+1)) hu) _ tip
      rw [cast_late]; change lateR (p (j+1)) ≤ lateR t
      dsimp only [lateR]
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (show 0≤p (j+1)+t-1 by linarith [ht.1,ht.2])]
  have cF : Continuous (fun t => t*f t) := continuous_id.mul hf
  have S := intervalIntegral.sum_integral_adjacent_intervals (a:=p) (n:=K)
    (fun j _ => cF.intervalIntegrable (p j) (p (j+1)) (μ:=volume))
  have Z : p 0=0 := by norm_num [p]
  rw [Z] at S
  have hsum : (∫ t in (0:ℝ)..p K,t*f t) ≤ ((∑ j ∈ Finset.range K, step b j : ℚ):ℝ) := by
    rw [← S,Rat.cast_sum]
    apply Finset.sum_le_sum
    intro j hj
    let U := (negExp (lower b*cell j):ℝ)
    have H := intervalIntegral.integral_mono_on (μ:=volume) (hp j) (cF.intervalIntegrable _ _)
      ((show Continuous (fun t : ℝ => t*U) by fun_prop).intervalIntegrable _ _)
      (fun t ht => mul_le_mul_of_nonneg_left (cellU j (Finset.mem_range.mp hj) t ht) ((h0 j).trans ht.1))
    rw [intervalIntegral.integral_mul_const,integral_id] at H
    apply H.trans_eq
    dsimp only [p,U,step,node]; push_cast; ring
  have hcost := posExp_sound (probe b K) hP
  have hprobe : X*(1-p K)^2/2 ≤ (probe b K:ℝ) := by
    simp only [probe,Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,Rat.cast_one,Rat.cast_sub,Rat.cast_pow,Rat.cast_ofNat]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb' (sq_nonneg _)) (by norm_num)
  have hpos : 0 ≤ ∫ t in (0:ℝ)..p K,t*f t :=
    intervalIntegral.integral_nonneg (h0 K) fun t ht => mul_nonneg ht.1 (hf0 t)
  have hR := mul_le_mul (div_le_div_of_nonneg_right hb' (by norm_num : (0:ℝ)≤968/1000)) hsum hpos
    (div_nonneg hup (by norm_num : (0:ℝ)≤968/1000))
  refine ⟨p K,⟨h0 K,h1 K hK⟩,?_⟩
  have hbound : (bound b K:ℝ)<1 := by exact_mod_cast hB
  dsimp only [bound] at hbound
  push_cast only [Rat.cast_add,Rat.cast_div,Rat.cast_natCast,Rat.cast_mul,Rat.cast_one,Rat.cast_ofNat] at hbound
  linarith only [endpoint,hR,hbound,mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hprobe).trans hcost) hfee]

end Borcea.TenthMid
