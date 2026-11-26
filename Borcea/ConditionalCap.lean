import Borcea.ConditionalPattern
import Borcea.PairDisk

namespace Borcea

private lemma normalized_extremes {m x w y : ℝ} (hm : 3 ≤ m)
    (hxw : x ≤ w) (hwy : w ≤ y) (hs : x+(m-2)*w+y=0)
    (he : x^2+(m-2)*w^2+y^2=m) :
    |w| ≤ 1/Real.sqrt (m-1) ∧
    x = -(m-2)*w/2 - Real.sqrt (m/2-m*(m-2)*w^2/4) ∧
    y = -(m-2)*w/2 + Real.sqrt (m/2-m*(m-2)*w^2/4) := by
  let H := (y-x)/2
  have hd : 0 ≤ H := by dsimp [H]; linarith
  have hxl : x = -(m-2)*w/2-H := by dsimp [H]; linarith only [hs]
  have hyl : y = -(m-2)*w/2+H := by dsimp [H]; linarith only [hs]
  have hsq : m/2-m*(m-2)*w^2/4 = H^2 := by rw [hxl,hyl] at he; linarith only [he]
  have hrad : Real.sqrt (m/2-m*(m-2)*w^2/4) = H := by rw [hsq,Real.sqrt_sq hd]
  rw [hrad]
  refine ⟨?_,hxl,hyl⟩
  have hpos : 0 ≤ H^2-(m*w/2)^2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hxw) (sub_nonneg.mpr hwy)
    rw [hxl,hyl] at hp
    linarith only [hp]
  have hlow : (m-1)*w^2 ≤ 1 := by
    apply (mul_le_mul_iff_left₀ (by linarith : 0 < m)).mp
    linarith only [hpos,hsq]
  have hrt : 0 < Real.sqrt (m-1) := Real.sqrt_pos.mpr (by linarith)
  apply (le_div_iff₀ hrt).mpr
  have hpow : (|w| * Real.sqrt (m-1))^2 ≤ 1^2 := by
    rw [mul_pow,sq_abs,Real.sq_sqrt (by linarith)]
    linarith only [hlow]
  exact (sq_le_sq₀ (by positivity) zero_le_one).mp hpow

private lemma conditioned_coordinates {m u x l y : ℝ} (hm : 3 ≤ m)
    (hxl : x ≤ l) (hly : l ≤ y) (hs : u+x+(m-2)*l+y=0)
    (he : u^2+x^2+(m-2)*l^2+y^2=m+1) :
    let b := -u/m
    let S := Real.sqrt ((m+1)*(m-u^2))/m
    ∃ w : ℝ, |w| ≤ 1/Real.sqrt (m-1) ∧
      x = b+S*(-(m-2)*w/2-Real.sqrt (m/2-m*(m-2)*w^2/4)) ∧
      l = b+S*w ∧ y = b+S*(-(m-2)*w/2+Real.sqrt (m/2-m*(m-2)*w^2/4)) := by
  let b := -u/m
  let S := Real.sqrt ((m+1)*(m-u^2))/m
  have hmpos : 0 < m := by linarith
  have hb : m*b = -u := by dsimp [b]; field_simp
  have hcenter : (x-b)+(m-2)*(l-b)+(y-b)=0 := by linarith only [hs,hb]
  have hvar : m*((x-b)^2+(m-2)*(l-b)^2+(y-b)^2) = (m+1)*(m-u^2) := by
    have hu : u = -(m*b) := by linarith only [hb]
    rw [hu] at hs he ⊢
    linear_combination m*he - (2*m*b)*hs
  have hnp : 0 ≤ (m+1)*(m-u^2) := by
    rw [← hvar]
    have hm2 : 0 ≤ m-2 := by linarith
    positivity
  have hsnp : 0 ≤ S := div_nonneg (Real.sqrt_nonneg _) hmpos.le
  have heq : (x-b)^2+(m-2)*(l-b)^2+(y-b)^2 = m*S^2 := by
    dsimp [S]; rw [div_pow,Real.sq_sqrt hnp,← hvar]; field_simp
  by_cases hS : S = 0
  · simp only [hS,zero_pow (by decide : 2 ≠ 0),mul_zero] at heq
    have h1 := sq_nonneg (x-b)
    have h2 := mul_nonneg (show 0 ≤ m-2 by linarith) (sq_nonneg (l-b))
    have h3 := sq_nonneg (y-b)
    have hll : l=b := by
      have : (m-2)*(l-b)^2=0 := by linarith only [heq,h1,h2,h3]
      rcases mul_eq_zero.mp this with bad | hh
      · linarith
      · nlinarith [sq_eq_zero_iff.mp hh]
    have hxx : x=b := by
      by_contra h
      linarith only [heq,h2,h3,sq_pos_of_ne_zero (sub_ne_zero.mpr h)]
    have hyy : y=b := by
      by_contra h
      linarith only [heq,h1,h2,sq_pos_of_ne_zero (sub_ne_zero.mpr h)]
    refine ⟨0,by simp, ?_, ?_, ?_⟩ <;>
      change _ = b+S*_ <;> rw [hS,zero_mul,add_zero] <;> assumption
  · have hpos := lt_of_le_of_ne hsnp (Ne.symm hS)
    let X := (x-b)/S
    let W := (l-b)/S
    let Y := (y-b)/S
    have hsum : X+(m-2)*W+Y=0 := by dsimp [X,W,Y]; field_simp; linarith only [hcenter]
    have hquad : X^2+(m-2)*W^2+Y^2=m := by dsimp [X,W,Y]; field_simp; linarith only [heq]
    obtain ⟨hw,hX,hY⟩ := normalized_extremes hm
      (div_le_div_of_nonneg_right (sub_le_sub_right hxl b) hpos.le)
      (div_le_div_of_nonneg_right (sub_le_sub_right hly b) hpos.le) hsum hquad
    refine ⟨W,hw,?_,?_,?_⟩
    · change x = b+S*_
      rw [← hX]; field_simp; ring
    · change l=b+S*W
      dsimp [W]; field_simp; ring
    · change y = b+S*_
      rw [← hY]; field_simp; ring

/-- The one-parameter upper q-moment bound used by the conditional variance
checker. The free parameter belongs to the full closed interval scanned by
the native program. The zero-spread case is included. -/
theorem conditional_moment_cap {n : ℕ} (hn : 4 ≤ n) (z : Fin n → ℂ) (i : Fin n)
    (hz : (∑ j, z j) = 0) (hquad : ∑ j, ‖z j‖^2 = n) {q : ℝ} (hq : 2 < q) :
    let m := (n:ℝ)-1
    let u := ‖z i‖
    let b := -u/m
    let S := Real.sqrt ((m+1)*(m-u^2))/m
    ∃ w : ℝ, |w| ≤ 1/Real.sqrt (m-1) ∧
      let A := (m-2)*w/2
      let H := Real.sqrt (m/2-m*(m-2)*w^2/4)
      (∑ j, ‖z j‖^q) ≤ u^q+|b+S*(-A-H)|^q+(m-2)*|b+S*w|^q+|b+S*(-A+H)|^q := by
  let m := (n:ℝ)-1
  let u := ‖z i‖
  let b := -u/m
  let S := Real.sqrt ((m+1)*(m-u^2))/m
  have hm : 3 ≤ m := by
    have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
    dsimp [m]; linarith
  obtain ⟨e,l,h,hord,hs,he,ho⟩ := conditional_moment_pattern hn z i hz hq
  rw [hquad] at he
  have hfree : (n:ℝ)-3 = m-2 := by dsimp [m]; ring
  rw [hfree] at hs he ho
  have hN : (n:ℝ) = m+1 := by dsimp [m]; ring
  rw [hN] at he
  have use_pair (x l y : ℝ) (hx : x ≤ l) (hy : l ≤ y)
      (hs : u+x+(m-2)*l+y=0) (he : u^2+x^2+(m-2)*l^2+y^2=m+1)
      (ho : (∑ j, ‖z j‖^q) ≤ u^q+|x|^q+(m-2)*|l|^q+|y|^q) :
      ∃ w : ℝ, |w| ≤ 1/Real.sqrt (m-1) ∧
        (∑ j, ‖z j‖^q) ≤ u^q+|b+S*(-((m-2)*w/2)-Real.sqrt (m/2-m*(m-2)*w^2/4))|^q+
        (m-2)*|b+S*w|^q+|b+S*(-((m-2)*w/2)+Real.sqrt (m/2-m*(m-2)*w^2/4))|^q := by
    obtain ⟨w,hw,hx',hl',hy'⟩ := conditioned_coordinates hm hx hy hs he
    refine ⟨w,hw,?_⟩
    simpa only [hx',hl',hy',neg_mul,neg_div,b,S] using ho
  rcases hord with horder | horder
  · exact use_pair e l h horder.1 horder.2 hs he ho
  · refine use_pair h l e horder.1 horder.2 ?_ ?_ ?_
    · dsimp only [u]; linarith only [hs]
    · dsimp only [u]; linarith only [he]
    · dsimp only [u]; linarith only [ho]

/-- Conditional upper bound on the physical quadratic variance `U≥1`
at `p=33/20`, with the same parameter and exponent as the finite checker. -/
theorem conditional_variance_cap_33_20 {n : ℕ} (hn : 4 ≤ n) (z : Fin n → ℂ) (i : Fin n)
    (hz : (∑ j, z j) = 0) (hv : variance (33/20) z < 1) :
    let U := (∑ j, ‖z j‖^2)/(n:ℝ)
    let m := (n:ℝ)-1
    let u := ‖z i‖/Real.sqrt U
    let b := -u/m
    let S := Real.sqrt ((m+1)*(m-u^2))/m
    1 ≤ U → ∃ w : ℝ, |w| ≤ 1/Real.sqrt (m-1) ∧
      let A := (m-2)*w/2
      let H := Real.sqrt (m/2-m*(m-2)*w^2/4)
      U ≤ ((u^(33/13:ℝ)+|b+S*(-A-H)|^(33/13:ℝ)+(m-2)*|b+S*w|^(33/13:ℝ)+
        |b+S*(-A+H)|^(33/13:ℝ))/(n:ℝ))^(26/33:ℝ) := by
  intro U m u b S hU
  let R := Real.sqrt U
  let v (j : Fin n) := z j / (R : ℂ)
  let q := (33/13 : ℝ)
  have hUpos : 0 < U := by linarith
  have hR : 0 < R := Real.sqrt_pos.mpr hUpos
  have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hR2 : R^2 = U := Real.sq_sqrt hUpos.le
  have hnorm (j : Fin n) : ‖v j‖ = ‖z j‖/R := by
    simp [v,Real.norm_of_nonneg hR.le]
  have hcen : (∑ j, v j) = 0 := by simp [v, ← Finset.sum_div,hz]
  have hquad : ∑ j, ‖v j‖^2 = n := by
    simp only [hnorm,div_pow,← Finset.sum_div,hR2]
    apply (div_eq_iff hUpos.ne').mpr
    dsimp [U]; field_simp
  have hdiv (j : Fin n) : ‖v j‖^q = ‖z j‖^q/R^q := by
    rw [hnorm,Real.div_rpow (norm_nonneg _) hR.le]
  have hbase := second_moment_dual_33_20 (by omega) z hz hv
  change U^q ≤ _ at hbase
  have hRq : 0 < R^q := Real.rpow_pos_of_pos hR _
  have hpow : (R^q)^2 = U^q := by
    rw [← hR2, sq R, Real.mul_rpow hR.le hR.le, sq]
  have hdual : R^q ≤ (∑ j, ‖v j‖^q)/(n:ℝ) := by
    simp only [hdiv, ← Finset.sum_div]
    rw [div_div, mul_comm (R^q), ← div_div, le_div_iff₀ hRq, ← sq, hpow]
    exact hbase
  have hq : 2 < q := by norm_num [q]
  obtain ⟨w,hw,hcap⟩ := conditional_moment_cap hn v i hcen hquad hq
  refine ⟨w,hw,?_⟩
  dsimp only at hcap ⊢
  simp only [hnorm] at hcap
  simp only [hnorm] at hdual
  have ht := Real.rpow_le_rpow hRq.le
    (hdual.trans (div_le_div_of_nonneg_right hcap hnR.le)) (by norm_num : (0:ℝ) ≤ 26/33)
  rw [← Real.rpow_mul hR.le, show q*(26/33)=(2:ℕ) by norm_num [q], Real.rpow_natCast,hR2] at ht
  exact ht

end Borcea
