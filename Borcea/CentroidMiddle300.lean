import Borcea.CentroidUniformData
import Borcea.CentroidSmallJoint
import Borcea.CentroidProductHalf
import Borcea.SeventeenFiniteClosurePhysical

namespace Borcea.FiniteExclusions
open BorceaVariance UniformCover

/-- The middle annulus needs only two fixed subdivision trees in the whole
degree range. The critical variance bound of one is used on the upper
ordinary-product half. -/
theorem centroid_middle_300 {m : ℕ} (hm : 299 ≤ m) (z : Fin (m+1) → ℂ)
    (i : Fin (m+1)) (a : ℝ) (ha : 3/16 ≤ a) (ha4 : a ≤ 4) (hi : z i=(a:ℂ))
    (c : ℂ) (hz : ∑ j,z j=0) (hcost : ∑ j,dist (z j) c^(17/10:ℝ)<(m+1:ℕ))
    (hf : ∀ w, (rootPoly z).derivative.eval w=0 → 1 < dist (z i) w) : False := by
  have ha0 : 0≤a := by linarith
  have hm0 : 0<m := by omega
  have hmR : (299:ℝ) ≤ m := by exact_mod_cast hm
  have hmp : 0 < (m:ℝ) := by linarith
  have hlog : ((0:ℚ):ℝ) ≤ Real.log ((m:ℝ)+1) := by
    rw [Rat.cast_zero]; apply Real.log_nonneg; linarith
  have hcard : (rootPoly z).derivative.roots.card=m := by
    rw [BorceaVariance.roots_card,Polynomial.natDegree_derivative]; simp [rootPoly]
  have ex := multiset_fin_enumeration (rootPoly z).derivative.roots
  rw [hcard] at ex
  obtain ⟨ζ,hζ⟩ := ex
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let r := ‖mean q‖
  let k := factorMean q a 1
  let M := ∏ j, ‖z j‖
  have hfar j : 1 < ‖(a:ℂ)-ζ j‖ := by
    have he : ζ j ∈ (rootPoly z).derivative.roots := by rw [← hζ]; simp
    simpa [hi,dist_eq_norm] using hf _ (Polynomial.isRoot_of_mem_roots he)
  have hd : (rootPoly z).derivative.eval (z i) ≠ 0 := by
    intro e; have h := hf _ e; rw [dist_self] at h; linarith
  have hs0 : 0 ≤ s := QuadraticTangZhang.secondMoment_nonneg q
  have hs1 : s ≤ 1 := (secondMoment_reciprocal_lt_one hm0 a ζ hfar).le
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r ≤ 1 := QuadraticTangZhang.norm_meanComplex_le_one hm0 q hs1
  have h33 := trial_cost_mono_unit (by omega : 0 < m+1) (by norm_num : 0 < (33/20:ℝ))
    (by norm_num : (33/20:ℝ) ≤ 17/10) (fun j => dist (z j) c) (fun _ => dist_nonneg) hcost
  have hc : ∑ j, ‖z j-c‖^(33/20:ℝ) < (m+1:ℕ) := by simpa only [dist_eq_norm] using h33
  have hmark : M ≤ 2*a := by
    have h := marked_product_le_twice z i c hz (by simpa only [dist_eq_norm] using hcost.le)
    simpa only [M,hi,Complex.norm_real,Real.norm_of_nonneg ha0] using h
  have ht : ∑ j, ‖z j‖ ≤ (m:ℝ)+1 := by
    simpa only [Nat.cast_add,Nat.cast_one] using centered_firstMoment_le (by omega) z c hz hc.le
  have hj := centroid_small_joint hm0 z i ha0 hi hz ht ζ hζ (fun j => (hfar j).le)
  have hj' : 3*a*(a+1/(m:ℝ)) ≤ 3*a*(a+1/299) := by
    have hdiv := div_le_div_of_nonneg_left zero_le_one (by norm_num : (0:ℝ)<299) hmR
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have direct (P : ℚ) (hP : M ≤ (P:ℝ)) : PhysicalPrimitive P a r s k := by
    intro K hK hK1 hk
    have first := uniform_unit_product hm0 hm z i hi hd ζ hζ (fun j => (hfar j).le)
      hK hK1 hk (le_min hP hmark) hs1
    have second := uniform_unit_joint hm0 hm z i hi hd ζ hζ (fun j => (hfar j).le)
      hK hK1 hk (hj.trans hj')
    change 1 ≤ K^299+min (P:ℝ) (2*a)*r*s^(299/2)+a^2/((((299:ℕ):ℝ)+1)*(1-K)^2) at first
    norm_num only [Nat.reduceDiv,Nat.cast_ofNat,show (299:ℝ)+1=300 by norm_num] at first second
    rw [add_min, min_add,le_min_iff]
    exact ⟨first,second⟩
  let U := (∑ j,‖z j‖^2)/((m+1:ℕ):ℝ)
  have hU0 : 0≤U := by dsimp [U]; positivity
  by_cases upper : 1/2 ≤ M
  · have ha' : 1/4 ≤ a := by linarith only [upper,hmark]
    have hM1 : M ≤ 1 := by
      simpa [M,rootPoly,Polynomial.eval_prod] using (strict_centroid_product_33_20 z c hz hc).le
    have cap := centroid_product_half_cap (by omega : 0 < m+1) z c hz hc.le upper
    have huv : (((m+1:ℕ):ℝ)-2)/(((m+1:ℕ):ℝ)-1)*(1+1/((m+1:ℕ):ℝ)) ≤ ((1:ℚ):ℝ) := by
      push_cast
      rw [add_sub_cancel_right]
      field_simp
      nlinarith
    have env := physical_centroidEnvelope (V:=1) (by decide : 2≤299) hm (le_refl _) hlog
      z i a ha0 hi c hz hcost hf ζ hζ _ cap huv
    apply UniformCover.excludes true env (fun _ => rfl) (direct _ (by simpa [prodCap] using hM1))
      _ _ upperProduct_accepted
    norm_num only [upperProductDomain,FiniteCells.Cell.Contains,FiniteCells.Interval.Contains,
      Rat.cast_div,Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat]
    exact ⟨⟨by simpa using ha',by simpa using ha4⟩,⟨by simpa using hr0,by simpa using hr1⟩,
      ⟨by simpa using hs0,by simpa using hs1⟩,⟨by norm_num,by norm_num⟩⟩
  · let V : ℚ := ⌈U⌉₊
    have he : U ≤ (V:ℝ) := by simpa [V] using (Nat.le_ceil U)
    have huv : (((m+1:ℕ):ℝ)-2)/(((m+1:ℕ):ℝ)-1)*U ≤ (V:ℝ) := by
      apply le_trans _ he
      apply mul_le_of_le_one_left hU0
      push_cast
      rw [add_sub_cancel_right]
      apply (div_le_one hmp).mpr
      linarith
    have env := physical_centroidEnvelope (V:=V) (by decide : 2≤299) hm (le_refl _) hlog
      z i a ha0 hi c hz hcost hf ζ hζ U (le_refl _) huv
    apply UniformCover.excludes false env (by simp) (direct _ (by simpa [prodCap] using (le_of_not_ge upper)))
      _ _ lowerProduct_accepted
    norm_num only [lowerProductDomain,FiniteCells.Cell.Contains,FiniteCells.Interval.Contains,
      Rat.cast_div,Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat]
    exact ⟨⟨by simpa using ha,by simpa using ha4⟩,⟨by simpa using hr0,by simpa using hr1⟩,
      ⟨by simpa using hs0,by simpa using hs1⟩,⟨by norm_num,by norm_num⟩⟩

end Borcea.FiniteExclusions
