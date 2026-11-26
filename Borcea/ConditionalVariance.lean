import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! Collinear reduction for the conditional dual variance bound in
`current/exponents/33_20/certificate/conditional_dual_variance.tex`. -/

open Filter Set Topology

namespace Borcea

private def polygonRadii {n : ℕ} (i : Fin n) (u E : ℝ) : Set (Fin n → ℝ) :=
  {y | (∀ j, 0 ≤ y j) ∧ y i = u ∧ (∑ j, y j) = E ∧
    ∀ j, 2*Real.sqrt (y j) ≤ ∑ k, Real.sqrt (y k)}

private lemma compact_polygonRadii {n : ℕ} (i : Fin n) (u E : ℝ) :
    IsCompact (polygonRadii i u E) := by
  apply (isCompact_Icc (α := Fin n → ℝ) (a := 0) (b := fun _ => E)).of_isClosed_subset
  · apply IsClosed.inter
    · change IsClosed {y : Fin n → ℝ | ∀ j, 0 ≤ y j}
      rw [Set.ofPred_forall]; exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
    apply IsClosed.inter (isClosed_eq (continuous_apply i) continuous_const)
    apply IsClosed.inter (isClosed_eq (by fun_prop) continuous_const)
    change IsClosed {y : Fin n → ℝ | ∀ j, 2*Real.sqrt (y j) ≤ ∑ k, Real.sqrt (y k)}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le (by fun_prop) (by fun_prop)
  · intro y hy
    exact ⟨hy.1, fun j => (Finset.single_le_sum (fun k _ => hy.1 k)
      (Finset.mem_univ j)).trans_eq hy.2.2.1⟩

private lemma strict_polygon_free_pair {n : ℕ} (i : Fin n) (r : Fin n → ℝ)
    (hr : ∀ j, 0 ≤ r j) (hs : ∀ j, 2*r j < ∑ k, r k) :
    ∃ j k, j ≠ i ∧ k ≠ i ∧ k ≠ j ∧ 0 < r j ∧ 0 < r k := by
  classical
  let T := Finset.univ.erase i
  have hsum : r i + ∑ k ∈ T, r k = ∑ k, r k := Finset.add_sum_erase _ _ (Finset.mem_univ i)
  have pick (s : Finset (Fin n)) (hh : 0 < ∑ h ∈ s, r h) : ∃ j ∈ s, 0 < r j := by
    by_contra! h
    exact hh.not_ge (Finset.sum_nonpos h)
  obtain ⟨j,hj,hjp⟩ := pick T
    (by linarith [hs i,hr i] : 0 < ∑ k ∈ T, r k)
  have hrem := Finset.add_sum_erase T r hj
  obtain ⟨k,hk,hkp⟩ := pick (T.erase j)
    (by linarith [hs i,hs j] : 0 < ∑ k ∈ T.erase j, r k)
  exact ⟨j,k,(Finset.mem_erase.mp hj).1,(Finset.mem_erase.mp
    (Finset.mem_erase.mp hk).2).1,(Finset.mem_erase.mp hk).1,hjp,hkp⟩

private lemma extremal_polygon_saturated {n : ℕ} {d u E : ℝ} (hd : 1 < d)
    (i : Fin n) (y : Fin n → ℝ) (hy : y ∈ polygonRadii i u E)
    (hmax : ∀ z ∈ polygonRadii i u E, ∑ j, z j ^ d ≤ ∑ j, y j ^ d) :
    ∃ k, 2*Real.sqrt (y k) = ∑ j, Real.sqrt (y j) := by
  classical
  by_contra! hne
  have hp j := lt_of_le_of_ne (hy.2.2.2 j) (hne j)
  obtain ⟨j,k,hji,hki,hkj,hjp,hkp⟩ := strict_polygon_free_pair i
    (fun j => Real.sqrt (y j)) (fun j => Real.sqrt_nonneg _) hp
  have hjpos := Real.sqrt_pos.mp hjp
  have hkpos := Real.sqrt_pos.mp hkp
  let V (t : ℝ) (h : Fin n) := y h + (if h = j then t else 0) - (if h = k then t else 0)
  have hV (h : Fin n) : Continuous (fun t => V t h) := by
    dsimp only [V]; split_ifs <;> fun_prop
  have hV0 (h : Fin n) : V 0 h = y h := by simp [V]
  have hg (s : ℝ) : (∑ h, V s h) = E := by
    simp [V, Finset.sum_sub_distrib, Finset.sum_add_distrib, hy.2.2.1]
  have hpoly : ∀ᶠ t in 𝓝 (0:ℝ), ∀ h, 2*Real.sqrt (V t h) < ∑ l, Real.sqrt (V t l) := by
    apply Filter.eventually_all.mpr
    intro h
    apply Filter.Tendsto.eventually_lt
      (g := fun t : ℝ => ∑ l, Real.sqrt (V t l))
      (y := 2*Real.sqrt (y h)) (z := ∑ l, Real.sqrt (y l))
    · have HC : Continuous (fun t : ℝ => 2*Real.sqrt (V t h)) :=
        continuous_const.mul (Real.continuous_sqrt.comp (hV h))
      simpa only [hV0] using (HC.continuousAt (x := 0)).tendsto
    · have HC : Continuous (fun t : ℝ => ∑ l, Real.sqrt (V t l)) :=
        continuous_finsetSum _ (fun l _ => Real.continuous_sqrt.comp (hV l))
      simpa only [hV0] using (HC.continuousAt (x := 0)).tendsto
    · exact hp h
  have hboth : ∀ᶠ t in 𝓝 (0:ℝ), (V t ∈ polygonRadii i u E) := by
    filter_upwards [hpoly, Ioo_mem_nhds (neg_lt_zero.mpr hjpos) hkpos] with t ht htk
    refine ⟨fun h => ?_, ?_, hg t, fun h => (ht h).le⟩
    · by_cases hj : h = j
      · subst h; simp [V,hkj.symm]; linarith [htk.1]
      · by_cases hk : h = k
        · subst h; simp [V,hkj]; linarith [htk.2]
        · simpa [V,hj,hk] using hy.1 h
    · simpa [V,hji.symm,hki.symm] using hy.2.1
  have hnegcont : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x := (0:ℝ))).tendsto
  have hneg := hnegcont.eventually hboth
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hplus,hminus⟩ :=
    (hpos.and ((hboth.and hneg).filter_mono nhdsWithin_le_nhds)).exists
  have avg (l : Fin n) : (1/2 : ℝ) * V t l + (1/2 : ℝ) * V (-t) l = y l := by
    dsimp [V]; split_ifs <;> ring
  have hconv := (strictConvexOn_rpow hd)
  have hle (l : Fin n) : y l ^ d ≤ (1/2 : ℝ)*(V t l)^d + (1/2 : ℝ)*(V (-t) l)^d := by
    simpa only [smul_eq_mul, avg] using hconv.convexOn.2 (hplus.1 l) (hminus.1 l)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hdif : V t j ≠ V (-t) j := by simp [V,hkj.symm]; linarith
  have hjlt : y j ^ d < (1/2 : ℝ)*(V t j)^d + (1/2 : ℝ)*(V (-t) j)^d := by
    simpa only [smul_eq_mul, avg] using hconv.2 (hplus.1 j) (hminus.1 j) hdif
      (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have hlt := Finset.sum_lt_sum (s := Finset.univ) (fun l _ => hle l) ⟨j,Finset.mem_univ _,hjlt⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hlt
  linarith only [hlt,hmax _ hplus,hmax _ hminus]

private lemma squared_norm_mem_polygon {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    (z : Fin n → V) (i : Fin n) (hz : (∑ j, z j) = 0) :
    (fun j => ‖z j‖^2) ∈ polygonRadii i (‖z i‖^2) (∑ j, ‖z j‖^2) := by
  classical
  refine ⟨fun j => sq_nonneg _, rfl, rfl, fun j => ?_⟩
  simp only [Real.sqrt_sq (norm_nonneg _)]
  have hsum := Finset.add_sum_erase Finset.univ z (Finset.mem_univ j)
  rw [hz] at hsum
  have hneg : z j = -(∑ k ∈ Finset.univ.erase j, z k) := eq_neg_of_add_eq_zero_left hsum
  have hnorm := norm_sum_le (Finset.univ.erase j) z
  rw [← norm_neg _, ← hneg] at hnorm
  rw [← Finset.add_sum_erase Finset.univ (fun k => ‖z k‖) (Finset.mem_univ j)]
  linarith

/-- Conditional complex-to-real extremizer reduction. The complex tuple supplies
the exact marked modulus and total quadratic moment. A centered real tuple
with those same data attains at least its q-moment. -/
theorem conditional_moment_real_reduction {n : ℕ} (z : Fin n → ℂ) (i : Fin n)
    (hz : (∑ j, z j) = 0) {q : ℝ} (hq : 2 < q) :
    ∃ y : Fin n → ℝ, y i = ‖z i‖ ∧ (∑ j, y j) = 0 ∧
      (∑ j, y j^2) = ∑ j, ‖z j‖^2 ∧ (∑ j, ‖z j‖^q ≤ ∑ j, |y j|^q) ∧
      (∃ k, (y k ≤ 0 ∧ ∀ j, j ≠ k → 0 ≤ y j) ∨ (0 ≤ y k ∧ ∀ j, j ≠ k → y j ≤ 0)) ∧
      ∀ x : Fin n → ℝ, x i = ‖z i‖ → (∑ j, x j) = 0 → (∑ j, x j^2) = ∑ j, ‖z j‖^2 →
        ∑ j, |x j|^q ≤ ∑ j, |y j|^q := by
  classical
  let L (j : Fin n) := ‖z j‖^2
  let E := ∑ j, L j
  let K := polygonRadii i (L i) E
  have hL : L ∈ K := squared_norm_mem_polygon z i hz
  let d := q/2
  have hd : 1 < d := by dsimp [d]; linarith
  have hcont : Continuous (fun v : Fin n → ℝ => ∑ j, (v j)^d) :=
    continuous_finsetSum _ (fun j _ => (Real.continuous_rpow_const (by linarith : 0 ≤ d)).comp
      (continuous_apply j))
  obtain ⟨w,hw,hm⟩ := (compact_polygonRadii i (L i) E).exists_isMaxOn
    (show K.Nonempty from ⟨L,hL⟩) hcont.continuousOn
  obtain ⟨k,hk⟩ := extremal_polygon_saturated hd i w hw (fun v hv => hm hv)
  let y (j : Fin n) := if j=k then -Real.sqrt (w j) else Real.sqrt (w j)
  have hy (j : Fin n) : |y j| = Real.sqrt (w j) := by
    simp [y,apply_ite abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hcen : ∑ j, y j = 0 := by
    rw [← Finset.add_sum_erase Finset.univ y (Finset.mem_univ k)]
    simp only [y,ite_eq_left rfl]
    have hparts : (∑ j ∈ Finset.univ.erase k, if j=k then -Real.sqrt (w j) else Real.sqrt (w j))
        = ∑ j ∈ Finset.univ.erase k, Real.sqrt (w j) := by
      exact Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
    rw [hparts]
    have ht := Finset.add_sum_erase Finset.univ (fun j => Real.sqrt (w j)) (Finset.mem_univ k)
    linarith only [hk,ht]
  have hi : |y i| = ‖z i‖ := by rw [hy, hw.2.1]; exact Real.sqrt_sq (norm_nonneg _)
  have hquad : (∑ j, y j^2) = E := by
    convert hw.2.2.1 using 1
    exact Finset.sum_congr rfl fun j _ =>
      (sq_abs (y j)).symm.trans (by rw [hy]; exact Real.sq_sqrt (hw.1 j))
  have hpow (x : ℝ) (hx : 0 ≤ x) : (x^2)^d = x^q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    congr 1; dsimp [d]; ring
  have hobj := hm hL
  change (∑ j, L j ^ d) ≤ ∑ j, w j ^ d at hobj
  have hmoment : (∑ j, ‖z j‖ ^ q) ≤ ∑ j, |y j| ^ q := by
    calc
      _ = ∑ j, L j ^ d := Finset.sum_congr rfl fun j _ => (hpow _ (norm_nonneg _)).symm
      _ ≤ _ := hobj
      _ = _ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hy, ← hpow _ (Real.sqrt_nonneg _), Real.sq_sqrt (hw.1 j)]
  have hglobal (x : Fin n → ℝ) (hxi : x i = ‖z i‖) (hzero : (∑ j, x j) = 0)
      (hE : (∑ j, x j^2) = E) : (∑ j, |x j|^q) ≤ ∑ j, |y j|^q := by
    have hmem := squared_norm_mem_polygon x i hzero
    simp only [Real.norm_eq_abs,sq_abs,hxi,hE] at hmem
    have h := hm (show (fun j => x j^2) ∈ K from hmem)
    calc
      _ = ∑ j, (x j^2)^d := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← sq_abs, hpow _ (abs_nonneg _)]
      _ ≤ _ := h
      _ = _ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hy, ← hpow _ (Real.sqrt_nonneg _), Real.sq_sqrt (hw.1 j)]
  by_cases hsign : 0 ≤ y i
  · exact ⟨y, (abs_of_nonneg hsign).symm.trans hi, hcen, hquad, hmoment,
      ⟨k,Or.inl ⟨by simp [y,Real.sqrt_nonneg], fun j hj => by simp [y,hj,Real.sqrt_nonneg]⟩⟩, hglobal⟩
  · refine ⟨-y, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [abs_of_neg (lt_of_not_ge hsign)] using hi
    · simpa [Finset.sum_neg_distrib] using congrArg Neg.neg hcen
    · simpa using hquad
    · simpa using hmoment
    · exact ⟨k, Or.inr ⟨by simp [y,Real.sqrt_nonneg], fun j hj => by simp [y,hj,Real.sqrt_nonneg]⟩⟩
    · simpa using hglobal

end Borcea
