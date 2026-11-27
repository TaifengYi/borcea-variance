import Borcea.EndpointSmallMassGrid
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace Borcea.SmallMassGrid
open MeasureTheory Set

theorem negExp_sound (y : ℚ) (hy : 0≤y) : Real.exp (-(y:ℝ)) ≤ (negExp y:ℝ) := by
  have h0 : 0≤(y:ℝ) := by exact_mod_cast hy
  have ht : 0 < (taylor y:ℝ) := by dsimp [taylor]; push_cast; positivity
  have hT := Real.sum_le_exp_of_nonneg h0 9
  have hT' : (taylor y:ℝ) ≤ Real.exp (y:ℝ) := by
    norm_num [Finset.sum_range_succ,Nat.factorial] at hT
    dsimp [taylor]; push_cast; linarith only [hT]
  have hr : 1000000/(taylor y:ℝ) ≤ (⌈1000000/taylor y⌉₊:ℝ) := by
    exact_mod_cast Nat.le_ceil (1000000/taylor y)
  rw [Real.exp_neg]
  apply (inv_anti₀ ht hT').trans
  dsimp [negExp]; push_cast
  rw [le_div_iff₀ (by norm_num)]
  simpa [div_eq_mul_inv,mul_comm] using hr

theorem posExp_sound (y : ℚ) (hy : y<256) : Real.exp (y:ℝ) ≤ (posExp y:ℝ) := by
  let u := (y:ℝ)/256
  have hu : 0 < 1-u := by dsimp [u]; exact_mod_cast (by linarith : (0:ℚ)<1-y/256)
  have h := Real.add_one_le_exp (-u)
  rw [Real.exp_neg] at h
  have he : Real.exp u ≤ (1-u)⁻¹ := by
    apply (le_inv_comm₀ (Real.exp_pos _) hu).mpr
    linarith
  have hb := pow_le_pow_left₀ (Real.exp_pos _).le he 256
  rw [←Real.exp_nat_mul, show ((256:ℕ):ℝ)*u=(y:ℝ) by dsimp [u]; ring] at hb
  simpa [posExp,u] using hb

private noncomputable def earlyR (t : ℝ) := 42/1000*t+40/100*t^2
private noncomputable def lateR (t : ℝ) := 39/100*t*(1-t)

@[simp] private theorem cast_early (t : ℚ) : (early t:ℝ)=earlyR (t:ℝ) := by simp [early,earlyR]
@[simp] private theorem cast_late (t : ℚ) : (late t:ℝ)=lateR (t:ℝ) := by simp [late,lateR]
@[simp] private theorem cast_node (j : ℕ) : (node j:ℝ)=(j:ℝ)/128 := by simp [node]

private theorem bound_product {X : ℝ} {f : ℝ → ℝ} {b : ℕ} (hb : (b:ℝ)≤X)
    {y : ℚ} {g t : ℝ} (hy : 0≤(y:ℝ)) (hg : (y:ℝ)≤g) (hf : f t ≤ Real.exp (-(X*g))) :
    f t ≤ (negExp ((b:ℚ)*y):ℝ) := by
  apply hf.trans ((Real.exp_le_exp.mpr _).trans (negExp_sound _ (mul_nonneg (Nat.cast_nonneg b)
    (by exact_mod_cast hy))))
  push_cast
  exact neg_le_neg (mul_le_mul hb hg hy (by linarith [Nat.cast_nonneg (α:=ℝ) b]))

theorem angular_grid_sound {X : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (hf0 : ∀ t, 0≤f t)
    (he : ∀ t ∈ Icc (0:ℝ) (1/2), f t ≤ Real.exp (-(X*(42/1000*t+40/100*t^2))))
    (hl : ∀ t ∈ Icc (1/2:ℝ) 1, f t ≤ Real.exp (-(39/100*X*t*(1-t))))
    {b : ℕ} (hb : (b:ℝ) ≤ X) (hb' : X ≤ (b:ℝ)+1) (hg : good b = true) :
    ∃ H ∈ Icc (0:ℝ) 1, f H+328/1000000*Real.exp (X*(1-H)^2/2)+
      X/(999/1000)*(∫ t in (0:ℝ)..H, t*f t) < 1 := by
  let K := stop b
  let p (j : ℕ) := (node j:ℝ)
  have ⟨hK,hP,hB⟩ := of_decide_eq_true hg
  change K≤128 at hK
  change probe b K < 256 at hP
  change bound b K < 1 at hB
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
    simpa only [lateR,show X*(39/100*t*(1-t))=39/100*X*t*(1-t) by ring] using hl t ht
  have endpoint : f (p K) ≤ (negExp ((b:ℚ)*point K):ℝ) := by
    by_cases hk : K≤64
    · rw [point,if_pos hk]
      apply bound_product hb (by simpa [p] using he0 (h0 K)) (by simp [p,earlyR]) (he (p K) ⟨h0 K,hhalf K hk⟩)
    · rw [point,if_neg hk]
      apply bound_product hb (by simpa [p] using hl0 (h0 K) (h1 K hK)) (by simp [p])
        (HL (p K) ⟨hhalf' K (by omega),h1 K hK⟩)
  have cellU (j : ℕ) (hj : j<K) (t : ℝ) (ht : t∈Icc (p j) (p (j+1))) :
      f t ≤ (negExp ((b:ℚ)*cell j):ℝ) := by
    by_cases hk : j<64
    · rw [cell,if_pos hk]
      apply bound_product hb (by simpa [p] using he0 (h0 j)) _ (he t
        ⟨(h0 j).trans ht.1,ht.2.trans (hhalf _ (by omega))⟩)
      rw [cast_early]; change earlyR (p j) ≤ earlyR t
      dsimp only [earlyR]
      linarith only [ht.1,pow_le_pow_left₀ (h0 j) ht.1 2]
    · rw [cell,if_neg hk]
      have hh := hhalf' j (by omega)
      have hu := h1 (j+1) (by omega)
      apply bound_product hb (by simpa [p] using hl0 (h0 (j+1)) hu) _ (HL t ⟨hh.trans ht.1,ht.2.trans hu⟩)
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
    let U := (negExp ((b:ℚ)*cell j):ℝ)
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
  have hR := mul_le_mul (div_le_div_of_nonneg_right hb' (by norm_num : (0:ℝ)≤999/1000)) hsum hpos
    (by positivity : (0:ℝ)≤((b:ℝ)+1)/(999/1000))
  refine ⟨p K,⟨h0 K,h1 K hK⟩,?_⟩
  have hbound : (bound b K:ℝ)<1 := by exact_mod_cast hB
  dsimp only [bound] at hbound
  push_cast only [Rat.cast_add,Rat.cast_div,Rat.cast_natCast,Rat.cast_mul,Rat.cast_one,Rat.cast_ofNat] at hbound
  linarith only [endpoint,hR,hbound,(Real.exp_le_exp.mpr hprobe).trans hcost]

end Borcea.SmallMassGrid
