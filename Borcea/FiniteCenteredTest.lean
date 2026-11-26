import Borcea.DirectPrimitive
import Borcea.FiniteExclusions
import BorceaVariance.SmallDegree.CoefficientTest

/-! Physical and rational forms of native rule 11. The centered coefficient
integral and iterated Schoenberg estimate are from Teng Zhang's pinned
`BorceaVariance.SmallDegree.CoefficientTest` development. -/
namespace Borcea.FiniteExclusions
open BorceaVariance

/-- A dyadic square-root proposal, with a rational check on its upper endpoint. -/
def upperRoot (x : ℚ) : ℚ :=
  let scale : ℕ := 2^40
  let y : ℚ := (Nat.sqrt ⌊x*scale^2⌋₊+1 : ℕ)/(scale:ℚ)
  if 0 ≤ y ∧ x ≤ y^2 then y else |x|+1

theorem upperRoot_spec (x : ℚ) : 0 ≤ upperRoot x ∧ x ≤ (upperRoot x)^2 := by
  dsimp only [upperRoot]
  split_ifs with h
  · exact h
  · constructor
    · positivity
    · nlinarith [le_abs_self x,abs_nonneg x,sq_nonneg |x|]

private theorem root_bound {x : ℝ} {X : ℚ} (hx : 0 ≤ x) (h : x ≤ X) (k : ℕ) :
    x^((k:ℝ)/2) ≤ ((upperRoot X:ℚ):ℝ)^k := by
  have hu : 0 ≤ ((upperRoot X:ℚ):ℝ) := by exact_mod_cast (upperRoot_spec X).1
  have hb : (X:ℝ) ≤ ((upperRoot X:ℚ):ℝ)^2 := by exact_mod_cast (upperRoot_spec X).2
  have hr := Real.rpow_le_rpow hx (h.trans hb) (by positivity : 0 ≤ (k:ℝ)/2)
  rw [← Real.rpow_natCast (upperRoot X:ℝ) 2,← Real.rpow_mul hu,
    show (2:ℕ)*((k:ℝ)/2)=(k:ℝ) by push_cast; ring,Real.rpow_natCast] at hr
  exact hr

def betaSum (k p : ℕ) (d : ℚ) : ℚ :=
  ∑ j ∈ Finset.range (p+1), ((k+j).choose k:ℚ)*d^j

private theorem betaSum_cast (k p : ℕ) (d : ℚ) :
    ((betaSum k p d : ℚ):ℝ) = integralPowerSum k p d := by
  simp [betaSum,integralPowerSum]

/-- Rational coefficient score from native rule 11, evaluated with outer
bounds on the marked radius, mean modulus, second moment and product. -/
def coefficientScore (m : ℕ) (A r s M v d : ℚ) : ℚ :=
  M*r*(upperRoot s)^m + d^(m+1) + A*r * ∑ k ∈ Finset.Ico 2 (m+1),
    (upperRoot (A^2*v*((k:ℚ)-1)/((m:ℚ)-1)))^k * betaSum k (m-k) d

/-- Every physical tuple has score at least one. Either endpoint exponent
can supply the preceding moment bounds; the primitive identity itself is exact. -/
theorem physical_coefficientScore {m : ℕ} (hm : 2 ≤ m) (z : Fin (m+1) → ℂ)
    (i : Fin (m+1)) {a : ℝ} (ha : 0 ≤ a) (hi : z i=(a:ℂ))
    (hd : (rootPoly z).derivative.eval (z i) ≠ 0) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots)
    (A r s M v d : ℚ) (hA : a ≤ A) (hr : ‖mean (reciprocalFamily a ζ)‖ ≤ r)
    (hs : secondMoment (reciprocalFamily a ζ) ≤ s) (hM : ∏ j, ‖z j‖ ≤ M)
    (hv : centeredVariance (reciprocalFamily a ζ) ≤ v)
    (hδ : ‖(1:ℂ)-(a:ℂ)*mean (reciprocalFamily a ζ)‖ ≤ d) :
    (1:ℚ) ≤ coefficientScore m A r s M v d := by
  let q := reciprocalFamily a ζ
  let J := jointProduct (fun k => z (i.succAbove k)) q
  have hm' : 0 < m := by omega
  have hg := coefficient_integral_test hm' q ha J (physical_origin_identity z i hi hd ζ hζ)
    (physical_joint_product_bound hm' z i hi q hM) hδ
  have hsq := QuadraticTangZhang.secondMoment_nonneg q
  have hvs := centeredVariance_nonneg hm' q
  have hM0 : 0 ≤ (M:ℝ) := (Finset.prod_nonneg (fun _ _ => norm_nonneg _)).trans hM
  have hd0 := (norm_nonneg _).trans hδ
  have hsu : Real.sqrt (secondMoment q) ≤ (upperRoot s:ℝ) := by
    apply (Real.sqrt_le_left (by exact_mod_cast (upperRoot_spec s).1)).2
    exact hs.trans (by exact_mod_cast (upperRoot_spec s).2)
  have hcore := mul_le_mul (mul_le_mul_of_nonneg_left hr hM0)
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsu m) (pow_nonneg (Real.sqrt_nonneg _) _)
    (mul_nonneg hM0 ((norm_nonneg _).trans hr))
  let B (k : ℕ) : ℝ := (a^2*centeredVariance q*((k:ℝ)-1)/((m:ℝ)-1))^((k:ℝ)/2)*
    integralPowerSum k (m-k) d
  have hsum : ∑ k ∈ Finset.Ico 2 (m+1), B k ≤
      ∑ k ∈ Finset.Ico 2 (m+1), ((upperRoot (A^2*v*((k:ℚ)-1)/((m:ℚ)-1)):ℚ):ℝ)^k *
        ((betaSum k (m-k) d:ℚ):ℝ) := by
    apply Finset.sum_le_sum
    intro k hk
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by have := (Finset.mem_Ico.mp hk).1; omega)
    have hmR : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hn0 := sub_nonneg.mpr hk'
    have hm0 := sub_nonneg.mpr hmR
    have ha2 := pow_le_pow_left₀ ha hA 2
    have hx : a^2*centeredVariance q*((k:ℝ)-1)/((m:ℝ)-1) ≤
        (((A^2*v*((k:ℚ)-1)/((m:ℚ)-1)):ℚ):ℝ) := by
      push_cast
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul ha2 hv hvs (sq_nonneg _)) hn0) hm0
    dsimp only [B]
    rw [betaSum_cast]
    apply mul_le_mul_of_nonneg_right (root_bound (by positivity) hx k)
    unfold integralPowerSum; positivity
  have hB (k) (hk : k ∈ Finset.Ico 2 (m+1)) : 0 ≤ B k := by
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by have := (Finset.mem_Ico.mp hk).1; omega)
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    dsimp [B,integralPowerSum]
    positivity
  have htail := mul_le_mul (mul_le_mul hA hr (norm_nonneg _) (ha.trans hA)) hsum
    (Finset.sum_nonneg hB) (mul_nonneg (ha.trans hA) ((norm_nonneg _).trans hr))
  apply (Rat.cast_le (K := ℝ)).mp
  unfold coefficientScore
  push_cast
  exact hg.trans (add_le_add (add_le_add hcore le_rfl) htail)

/-- Native rule 11 with the covariance upper bound for the comparison disk. -/
def Box.rejectsCoefficient (b : Box) (m : ℕ) (M V : ℚ) : Bool :=
  let v := b.sh-b.rl^2
  decide (0 ≤ b.rl ∧ 0 ≤ V ∧ coefficientScore m b.ah b.rh b.sh M v (upperRoot (V*v)) < 1)

theorem coefficient_box_sound {m : ℕ} (hm : 2 ≤ m) (z : Fin (m+1) → ℂ) (i : Fin (m+1))
    {a : ℝ} (ha : 0 ≤ a) (hi : z i=(a:ℂ)) (hd : (rootPoly z).derivative.eval (z i) ≠ 0)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots)
    (hc : ∑ j, ζ j=0) (hne : ∀ j, (a:ℂ)-ζ j≠0)
    {b : Box} (hb : b.Contains a ‖mean (reciprocalFamily a ζ)‖ (secondMoment (reciprocalFamily a ζ)))
    {M V : ℚ} (hM : ∏ j, ‖z j‖ ≤ M) (hV : secondMoment ζ ≤ V) :
    b.rejectsCoefficient m M V = false := by
  unfold Box.rejectsCoefficient
  rw [decide_eq_false_iff_not]
  rintro ⟨hl,hV₀,ht⟩
  obtain ⟨_,hA,hrl,hr,hsl,hs⟩ := hb
  let q := reciprocalFamily a ζ
  let v := b.sh-b.rl^2
  have hv : centeredVariance q ≤ (v:ℝ) := by
    have hl' : 0 ≤ (b.rl:ℝ) := by exact_mod_cast hl
    have hh := pow_le_pow_left₀ hl' hrl 2
    unfold centeredVariance
    dsimp [v]; push_cast
    exact sub_le_sub hs hh
  have hcauchy := reciprocal_moment_B (by omega : 0<m) a ζ hc hne hV
  have hv' : ‖(1:ℂ)-(a:ℂ)*mean q‖^2 ≤ ((V*v:ℚ):ℝ) := by
    rw [Rat.cast_mul]
    exact hcauchy.trans (mul_le_mul_of_nonneg_left hv (by exact_mod_cast hV₀))
  have hu : ‖(1:ℂ)-(a:ℂ)*mean q‖ ≤ (upperRoot (V*v):ℝ) :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by exact_mod_cast (upperRoot_spec (V*v)).1)
      (by decide : (2:ℕ)≠0)).mp (hv'.trans (by exact_mod_cast (upperRoot_spec (V*v)).2))
  exact (not_lt_of_ge (physical_coefficientScore hm z i ha hi hd ζ hζ _ _ _ _ _ _ hA hr hs hM hv hu)) ht

/-- If the total squared reciprocal deficit is small, all reciprocal moduli
have a positive floor. This gives the critical variance cap also when some
critical distances are exactly one. -/
theorem radial_variance_closed {m : ℕ} (hm : 0 < m) (a : ℝ) (ζ : Fin m → ℂ)
    (hc : ∑ j, ζ j=0) (hf : ∀ j, 1 ≤ ‖(a:ℂ)-ζ j‖) {S L : ℝ}
    (hs : S ≤ secondMoment (reciprocalFamily a ζ)) (hL : 0 < L)
    (hl : L ≤ 1-(m:ℝ)*(1-S)) :
    secondMoment ζ ≤ 1+(1-S)/L-a^2 := by
  let q := reciprocalFamily a ζ
  let w (j : Fin m) := 1-‖q j‖^2
  have hq (j : Fin m) : ‖q j‖ ≤ 1 := by
    change ‖((a:ℂ)-ζ j)⁻¹‖ ≤ 1
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (hf j)
  have hw (j : Fin m) : 0 ≤ w j := by
    dsimp [w]
    exact sub_nonneg.mpr (by simpa using pow_le_pow_left₀ (norm_nonneg _) (hq j) 2)
  have hsum : ∑ j, w j = (m:ℝ)*(1-secondMoment q) := reciprocal_weight_sum hm a ζ
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have henergy := centered_shift_energy hm ζ hc a
  have hpoint (j : Fin m) : ‖(a:ℂ)-ζ j‖^2 ≤ 1+w j/L := by
    have hj := Finset.single_le_sum (fun k _ => hw k) (Finset.mem_univ j)
    rw [hsum] at hj
    have hdef := mul_le_mul_of_nonneg_left (sub_le_sub_left hs 1) hmR.le
    have hsq : L ≤ ‖q j‖^2 := by dsimp only [w] at hj; linarith
    have hne := (hL.trans_le hsq).ne'
    have he : ‖(a:ℂ)-ζ j‖^2 = 1+w j/‖q j‖^2 := by
      change ‖(a:ℂ)-ζ j‖^2 = 1+(1-‖q j‖^2)/‖q j‖^2
      rw [show ‖(a:ℂ)-ζ j‖^2=(‖q j‖^2)⁻¹ by simp [q,reciprocalFamily]]
      rw [← one_div,eq_comm,add_div' _ _ _ hne]
      ring
    rw [he]
    exact add_le_add_right (div_le_div_of_nonneg_left (hw j) hL hsq) _
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpoint j)
  rw [henergy,Finset.sum_add_distrib,← Finset.sum_div,hsum] at hh
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
  have hh' : a^2+secondMoment ζ ≤ 1+(1-secondMoment q)/L := by
    apply le_of_mul_le_mul_left (a := (m:ℝ)) _ hmR
    simpa only [mul_add,mul_one,mul_div_assoc] using hh
  have hsc := div_le_div_of_nonneg_right (sub_le_sub_left hs 1) hL.le
  linarith

/-- Two adjacent original degree-seven rule-11 boxes, combined along the
product coordinate. All critical inputs, including multiplicities, are tied
to the ordinary polynomial. -/
theorem degreeSeven_centered_exclusion (z : Fin 7 → ℂ) (i : Fin 7)
    {a : ℝ} (hi : z i=(a:ℂ)) (hz : ∑ j, z j=0)
    (ζ : Fin 6 → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots)
    (hf : ∀ w, (rootPoly z).derivative.eval w=0 → 1 ≤ dist (z i) w)
    (hbox : (⟨1/2,9/16,15/32,1/2,31/32,1⟩:Box).Contains a
      ‖mean (reciprocalFamily a ζ)‖ (secondMoment (reciprocalFamily a ζ)))
    (hM : ∏ j, ‖z j‖ ≤ 1/4) : False := by
  let b : Box := ⟨1/2,9/16,15/32,1/2,31/32,1⟩
  have check : b.rejectsCoefficient 6 (1/4) (41/52) = true := by decide +kernel
  have hc0 : (rootPoly z).roots.sum = 0 := by
    simpa only [rootPoly_roots_eq,Multiset.sum_coe,List.sum_ofFn] using hz
  have hcent := critical_root_sum_zero (rootPoly z) (by simp [rootPoly]) hc0
  rw [← hζ] at hcent
  have hc : ∑ j, ζ j = 0 := by simpa only [Multiset.sum_coe,List.sum_ofFn] using hcent
  have hfar (j : Fin 6) : 1 ≤ ‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by
      rw [← hζ,Multiset.mem_coe,List.mem_ofFn]
      exact ⟨j,rfl⟩
    simpa [hi,dist_eq_norm] using hf _ (Polynomial.isRoot_of_mem_roots hj)
  have hne (j) : (a:ℂ)-ζ j ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (hfar j))
  have hd : (rootPoly z).derivative.eval (z i) ≠ 0 := by
    intro h
    have he := hf _ h
    norm_num at he
  have hA : (1/2:ℝ) ≤ a := by simpa using hbox.1
  have hs : (31/32:ℝ) ≤ secondMoment (reciprocalFamily a ζ) := by simpa using hbox.2.2.2.2.1
  have hV := radial_variance_closed (by decide : 0 < 6) a ζ hc hfar hs
    (by norm_num : (0:ℝ)<13/16) (by norm_num)
  have hV' : secondMoment ζ ≤ ((41/52:ℚ):ℝ) := by norm_num at hV ⊢; nlinarith
  have hM' : ∏ j, ‖z j‖ ≤ ((1/4:ℚ):ℝ) := by simpa using hM
  have hn := coefficient_box_sound (by decide : 2 ≤ 6) z i (by linarith) hi hd ζ hζ hc hne hbox hM' hV'
  exact Bool.noConfusion (check.symm.trans hn)

end Borcea.FiniteExclusions
