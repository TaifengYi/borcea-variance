import Borcea.LowDegreeQuadraturePanels
import Borcea.LowDegreeCoverPhysical

namespace Borcea.LowDegreeCover.ProjectedQuadrature
open BorceaVariance Certificate FiniteExclusions FiniteCells

def kappa (V H s : ℚ) := min (upperRoot (V*s)) (upperRoot (1-H))

theorem kappa_sound {m : ℕ} (hm : 0<m) (w : Configuration m) {V H s : ℚ}
    (hV : secondMoment w.critical≤(V:ℝ)) (hs : secondMoment w.q≤(s:ℝ))
    (hH : (H:ℝ)≤2*w.a*(mean w.q).re-w.a^2*secondMoment w.q) :
    factorMean w.q w.a 1 ≤ (kappa V H s:ℝ) := by
  have hne (j : Fin m) : (w.a:ℂ)-w.critical j≠0 := norm_pos_iff.mp (zero_lt_one.trans (w.far j))
  have hv := factorMean_endpoint_sq_le hm w.a w.critical hne hV
  have he := factorMean_sq_le_beta hm w.q w.a 1
  simp only [beta,one_pow,mul_one] at he
  change (factorMean w.q w.a 1)^2 ≤ (V:ℝ)*secondMoment w.q at hv
  have v0 := (QuadraticTangZhang.secondMoment_nonneg w.critical).trans hV
  have hx := hv.trans (mul_le_mul_of_nonneg_left hs v0)
  have hy : (factorMean w.q w.a 1)^2≤1-(H:ℝ) := by linarith only [hH,he]
  have root {x : ℚ} (h : (factorMean w.q w.a 1)^2≤(x:ℝ)) : factorMean w.q w.a 1 ≤ (upperRoot x:ℝ) :=
    le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by exact_mod_cast (upperRoot_spec x).1)
      (h.trans (by exact_mod_cast (upperRoot_spec x).2))
  rw [kappa,Rat.cast_min]
  exact le_min (root (by exact_mod_cast hx)) (root (by exact_mod_cast hy))

def grid (N j : ℕ) : ℚ := (j:ℚ)/N

theorem grid_sound {N : ℕ} (hN : 0<N) : meshCheck N (grid N) = true := by
  apply decide_eq_true
  have h : 0<(N:ℚ) := by exact_mod_cast hN
  refine ⟨by simp [grid],by simp [grid,h.ne'],?_,?_⟩
  · intro i
    exact ⟨by dsimp [grid]; positivity,(div_le_one h).mpr (by exact_mod_cast (show (i:ℕ)≤N by omega))⟩
  · intro i
    apply div_le_div_of_nonneg_right _ h.le
    exact_mod_cast (show (i:ℕ)≤(i:ℕ)+1 by omega)

def remainder (m N : ℕ) (b : FiniteExclusions.Box) (V H : ℚ) : ℚ :=
  ∑ j∈Finset.range N, segment m b.sh H (b.al^2*b.sl) (kappa V H b.sh) b.ah (grid N j) (grid N (j+1))

def score (m N : ℕ) (b : FiniteExclusions.Box) (M V H : ℚ) : ℚ :=
  (kappa V H b.sh)^m+((m:ℚ)/(m+1))*(M*b.rh*(upperRoot b.sh)^m)+b.ah^2*remainder m N b V H

def rejects (m N : ℕ) (b : FiniteExclusions.Box) (M V H : ℚ) : Bool :=
  decide (0<b.sh ∧ 0≤b.sl ∧ 0≤b.al ∧ 0<N ∧ score m N b M V H < 1)

theorem necessary {m : ℕ} (h0 : 0<m) (w : Configuration m) (c : Cell) (hw : w.inCell c)
    {K R : ℚ} (hK : factorMean w.q w.a 1≤(K:ℝ))
    (integral : (∫t in (0:ℝ)..1, t*directMajorant w.q w.a t)≤(R:ℝ)) :
    1≤((K^m+((m:ℚ)/(m+1))*(c.m.hi*c.box.rh*(upperRoot c.box.sh)^m)+c.box.ah^2*R:ℚ):ℝ) := by
  let f := fun t : ℝ => t*directMajorant w.q w.a t
  let b := c.box
  obtain ⟨_,ua,_,ur,_,us⟩ := Cell.box_contains hw
  have hM : ∏ j, ‖w.z j‖≤(c.m.hi:ℝ) := hw.2.2.2.2
  have hM0 := (Finset.prod_nonneg (s:=Finset.univ) (fun j _ => norm_nonneg (w.z j))).trans hM
  have int0 : 0≤∫ t in (0:ℝ)..1, f t := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro t ht
    dsimp [f,directMajorant]
    positivity [ht.1]
  have primitive := direct_physical_integral_bound h0 w.z w.mark w.atMark w.simple w.critical w.enumeration hK hM
  have hsqrt : Real.sqrt (secondMoment w.q)≤(upperRoot b.sh:ℝ) :=
    (Real.sqrt_le_left (by exact_mod_cast (upperRoot_spec b.sh).1)).2
      (us.trans (by exact_mod_cast (upperRoot_spec b.sh).2))
  have ht := mul_le_mul (mul_le_mul_of_nonneg_left ur hM0)
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt m) (pow_nonneg (Real.sqrt_nonneg _) m)
    (mul_nonneg hM0 ((norm_nonneg _).trans ur))
  have hwR := mul_le_mul (pow_le_pow_left₀ w.nonneg ua 2) integral int0 (sq_nonneg _)
  push_cast only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,Rat.cast_one]
  exact primitive.trans (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ht (by positivity))) hwR)

theorem sound {m : ℕ} (hm : 3≤m) (w : Configuration m) (c : Cell) (hw : w.inCell c)
    {V H : ℚ} (hV : secondMoment w.critical≤(V:ℝ))
    (hH : (H:ℝ)≤2*w.a*(mean w.q).re-w.a^2*secondMoment w.q) (N : ℕ) :
    rejects m N c.box c.m.hi V H = false := by
  rw [rejects,decide_eq_false_iff_not]
  rintro ⟨_,hsl,hal,hN,accept⟩
  let b := c.box
  have hb := Cell.box_contains hw
  obtain ⟨la,ua,_,ur,ls,us⟩ := hb
  have h0 : 0<m := by omega
  have hs0 := QuadraticTangZhang.secondMoment_nonneg w.q
  have hM : ∏ j, ‖w.z j‖≤(c.m.hi:ℝ) := hw.2.2.2.2
  have hM0 := (Finset.prod_nonneg (s:=Finset.univ) (fun j _ => norm_nonneg (w.z j))).trans hM
  have hK := kappa_sound h0 w hV us hH
  have hK0 := factorMean_nonneg w.q w.a 1
  have al0 : 0≤(b.al:ℝ) := by exact_mod_cast hal
  have sl0 : 0≤(b.sl:ℝ) := by exact_mod_cast hsl
  have hA := mul_le_mul (pow_le_pow_left₀ al0 la 2) ls sl0 (sq_nonneg w.a)
  have hunit j : ‖w.q j‖≤1 := (reciprocal_norm_lt_one w.a w.critical w.far j).le
  let f := fun t : ℝ => t*directMajorant w.q w.a t
  have cont : Continuous f := by dsimp [f,directMajorant]; fun_prop
  have gridOK := grid_sound hN
  have hp := meshCheck_sound gridOK
  have integral : (∫ t in (0:ℝ)..1, f t) ≤ (remainder m N b V H:ℝ) := by
    apply sum_segment_upper_bounds gridOK cont.continuousOn
    intro j hj
    exact segment_sound hm w.q hunit w.a w.nonneg ua us (mul_nonneg (sq_nonneg _) hsl)
      (by exact_mod_cast hA) hH hK (hp.2.2.1 j (by omega)).1 (hp.2.2.2 j hj) (hp.2.2.1 (j+1) (by omega)).2
  have hscore : 1≤(score m N b c.m.hi V H:ℝ) := necessary h0 w c hw hK integral
  exact (not_lt_of_ge hscore) (by exact_mod_cast accept)

end Borcea.LowDegreeCover.ProjectedQuadrature
