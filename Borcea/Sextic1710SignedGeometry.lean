import Borcea.FiniteCenteredTest
import BorceaVariance.Certificate.PositiveKernel
import BorceaVariance.Certificate.PositiveGeometry

namespace Borcea.FiniteExclusions
open BorceaVariance

namespace SignedCoefficient

def pointLower (m : ℕ) (b : Box) : ℚ := max 0 (1-(m:ℚ)*(1-b.sl))

def realLower (m : ℕ) (b : Box) : ℚ :=
  max (-1) (max ((m:ℚ)*b.rl-(m-1))
    (((m:ℚ)^2*b.rl^2 + pointLower m b - ((m:ℚ)-1)^2)/(2*m*b.rl)))

def realVariance (m : ℕ) (b : Box) : ℚ :=
  min (((m:ℚ)-1)*(1-b.rl)^2) ((1-b.rl)*(b.rh-realLower m b))

def quadraticLower (m : ℕ) (b : Box) : ℚ :=
  (m:ℚ)/2*(b.sl-b.rh^2-2*realVariance m b)

def endpointSquare (b : Box) (V H : ℚ) : ℚ :=
  max 0 (min (V*(b.sh-b.rl^2)) (1-H-b.al^2*max 0 (b.sl-b.rh^2)))

def phaseSquare (b : Box) (H : ℚ) : ℚ :=
  max 0 (2*(1-((H+b.al^2*b.sl)/(2*b.ah))/b.rh))

private theorem point_lower {m : ℕ} (hm : 0<m) (a : ℝ) (ζ : Fin m → ℂ)
    (hf : ∀ j, 1<‖(a:ℂ)-ζ j‖) (b : Box) (hs : (b.sl:ℝ) ≤ secondMoment (reciprocalFamily a ζ)) (j : Fin m) :
    (pointLower m b:ℝ) ≤ ‖reciprocalFamily a ζ j‖^2 := by
  have h := reciprocal_sq_lower hm a ζ hf j
  dsimp only [pointLower]; push_cast
  exact max_le (sq_nonneg _) (by nlinarith only [h,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg m : (0:ℝ)≤m)])

theorem quadratic_lower {m : ℕ} (hm : 2≤m) (a : ℝ) (ζ : Fin m → ℂ)
    (hf : ∀ j, 1<‖(a:ℂ)-ζ j‖) (b : Box) (hrl : 0 < (b.rl:ℝ))
    (hb : b.Contains a ‖mean (reciprocalFamily a ζ)‖ (secondMoment (reciprocalFamily a ζ))) :
    let q := reciprocalFamily a ζ
    (quadraticLower m b:ℝ) ≤ (elementarySymmetric (fun j => rotateToMean q j-(‖mean q‖:ℂ)) 2).re := by
  intro q
  rcases hb with ⟨_,_,hr1,hr2,hs1,_⟩
  have hu (j : Fin m) : ‖q j‖ ≤ 1 := (reciprocal_norm_lt_one a ζ hf j).le
  have hr0 : 0 < ‖mean q‖ := hrl.trans_le hr1
  have hμ := norm_pos_iff.mp hr0
  have hq (j : Fin m) : (pointLower m b:ℝ) ≤ ‖q j‖^2 := point_lower (by omega) a ζ hf b hs1 j
  have hunit : ‖mean q‖ ≤ 1 := by
    have he := centeredVariance_nonneg (by omega : 0<m) q
    have hh := secondMoment_reciprocal_lt_one (by omega : 0<m) a ζ hf
    change secondMoment q < 1 at hh
    change 0 ≤ secondMoment q-‖mean q‖^2 at he
    nlinarith only [he,hh,sq_nonneg (‖mean q‖-1)]
  have ht1 : (pointLower m b:ℝ) ≤ 1 := by
    let j : Fin m := ⟨0,by omega⟩
    exact (hq j).trans (by simpa using pow_le_pow_left₀ (norm_nonneg _) (hu j) 2)
  have hlow := Certificate.real_coordinate_lower_mono hm hrl hr1 ht1
  have hcast : (realLower m b:ℝ) = realCoordinateLower m b.rl (pointLower m b) := by
    unfold realLower realCoordinateLower; push_cast; rfl
  have hw := (rotated_real_variance_bound (by omega : 0<m) q hμ hu hq).2
  let W := realCoordinateVariance (rotateToMean q) ‖mean q‖
  have hW0 : 0 ≤ W := by unfold W realCoordinateVariance; positivity
  have hW1 := hw.trans (min_le_left _ _)
  have hW2 := hw.trans (min_le_right _ _)
  have hdt : 0 ≤ ‖mean q‖-realCoordinateLower m ‖mean q‖ (pointLower m b) := by
    by_contra! h
    have hh : (1-‖mean q‖)*(‖mean q‖-realCoordinateLower m ‖mean q‖ (pointLower m b)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hunit) h.le
    by_cases he : ‖mean q‖=1
    · have hp := secondMoment_reciprocal_lt_one (by omega : 0<m) a ζ hf
      have hv := centeredVariance_nonneg (by omega : 0<m) q
      change 0 ≤ secondMoment q-‖mean q‖^2 at hv; rw [he] at hv
      change secondMoment q < 1 at hp; linarith
    · have := mul_neg_of_pos_of_neg (sub_pos.mpr (lt_of_le_of_ne hunit he)) h
      linarith only [hW0,hW2,this]
  have hWW : W ≤ (realVariance m b:ℝ) := by
    unfold realVariance; push_cast; apply le_min
    · apply hW1.trans
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hunit) (sub_le_sub_left hr1 1) 2)
        (sub_nonneg.mpr (by exact_mod_cast (show 1≤m by omega)))
    · apply hW2.trans
      apply mul_le_mul (sub_le_sub_left hr1 1) _ hdt (by linarith only [hr1,hunit])
      rw [hcast]; exact sub_le_sub hr2 hlow
  rw [rotated_quadratic_real (by omega) q hμ]
  have hv : (b.sl:ℝ)-(b.rh:ℝ)^2 ≤ centeredVariance q :=
    sub_le_sub hs1 (pow_le_pow_left₀ (norm_nonneg _) hr2 2)
  unfold quadraticLower; push_cast
  have hm0 : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  change realCoordinateVariance (rotateToMean q) ‖mean q‖ ≤ _ at hWW
  nlinarith only [mul_le_mul_of_nonneg_left hv hm0, mul_le_mul_of_nonneg_left hWW hm0]

theorem endpoint_bound {m : ℕ} (hm : 0<m) (a : ℝ) (ζ : Fin m → ℂ)
    (hc : ∑j, ζ j=0) (hne : ∀ j, (a:ℂ)-ζ j≠0) (b : Box) (V H : ℚ)
    (ha0 : 0 ≤ (b.al:ℝ)) (hr0 : 0 ≤ (b.rl:ℝ))
    (hb : b.Contains a ‖mean (reciprocalFamily a ζ)‖ (secondMoment (reciprocalFamily a ζ)))
    (hV : secondMoment ζ ≤ V)
    (hH : (H:ℝ) ≤ 2*a*(mean (reciprocalFamily a ζ)).re-a^2*secondMoment (reciprocalFamily a ζ)) :
    ‖(1:ℂ)-(a:ℂ)*mean (reciprocalFamily a ζ)‖^2 ≤ (endpointSquare b V H:ℝ) := by
  let q := reciprocalFamily a ζ
  rcases hb with ⟨hal,hah,hrl,hrh,hsl,hsh⟩
  have hv := centeredVariance_nonneg hm q
  have hvl : max 0 ((b.sl:ℝ)-(b.rh:ℝ)^2) ≤ centeredVariance q :=
    max_le hv (sub_le_sub hsl (pow_le_pow_left₀ (norm_nonneg _) hrh 2))
  have hvu : centeredVariance q ≤ (b.sh:ℝ)-(b.rl:ℝ)^2 :=
    sub_le_sub hsh (pow_le_pow_left₀ hr0 hrl 2)
  have hV0 := (QuadraticTangZhang.secondMoment_nonneg ζ).trans hV
  have hcv := reciprocal_moment_B hm a ζ hc hne hV
  unfold endpointSquare; push_cast
  apply le_trans _ (le_max_right _ _); apply le_min
  · exact hcv.trans (mul_le_mul_of_nonneg_left hvu hV0)
  · have hm := mul_le_mul (pow_le_pow_left₀ ha0 hal 2) hvl (le_max_left _ _) (sq_nonneg a)
    have he := norm_sub_real_sq ((a:ℂ)*mean q) 1
    rw [Complex.ofReal_one,norm_sub_rev,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at he
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,one_pow,mul_one] at he
    change _ ≤ 2*a*(mean q).re-a^2*secondMoment q at hH
    change ‖(1:ℂ)-(a:ℂ)*mean q‖^2 ≤ _
    dsimp only [centeredVariance] at hm
    nlinarith only [he,hH,hm]

theorem phase_bound {m : ℕ} (a : ℝ) (q : Fin m → ℂ) (b : Box) (H : ℚ)
    (ha0 : 0 < (b.al:ℝ)) (hr0 : 0 < (b.rl:ℝ)) (hs0 : 0 ≤ (b.sl:ℝ))
    (hb : b.Contains a ‖mean q‖ (secondMoment q))
    (hH : (H:ℝ) ≤ 2*a*(mean q).re-a^2*secondMoment q)
    (hphase : 0 < (H:ℝ)+(b.al:ℝ)^2*(b.sl:ℝ)) :
    ‖meanPhase q-1‖^2 ≤ (phaseSquare b H:ℝ) := by
  rcases hb with ⟨hal,hah,hrl,hrh,hsl,hsh⟩
  have ha := ha0.trans_le hal
  have hr := hr0.trans_le hrl
  have hμ := norm_pos_iff.mp hr
  have hm := mul_le_mul (pow_le_pow_left₀ ha0.le hal 2) hsl hs0 (sq_nonneg a)
  have hRe : 0 < (mean q).re := by
    by_contra! he
    have h := mul_nonpos_of_nonneg_of_nonpos ha.le he
    linarith only [hphase,hH,hm,h]
  have lower : ((H:ℝ)+(b.al:ℝ)^2*(b.sl:ℝ))/(2*(b.ah:ℝ)) ≤ (mean q).re := by
    apply (div_le_iff₀ (mul_pos (by norm_num) (ha.trans_le hah))).2
    nlinarith only [hH,hm,mul_le_mul_of_nonneg_right hah hRe.le]
  have ratio := div_le_div₀ hRe.le lower hr hrh
  have he := norm_sub_real_sq (meanPhase q) 1
  rw [meanPhase_norm q hμ] at he
  have heRe : (meanPhase q).re=(mean q).re/‖mean q‖ := by simp only [meanPhase,Complex.div_ofReal_re]
  rw [heRe] at he
  unfold phaseSquare; push_cast; apply le_trans _ (le_max_right _ _)
  norm_num only [Complex.ofReal_one,one_pow,mul_one] at he
  linarith only [he,ratio]
end SignedCoefficient
end Borcea.FiniteExclusions