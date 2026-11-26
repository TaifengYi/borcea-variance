import Borcea.SeventeenFiniteClosurePhysical
import Borcea.SeventeenFiniteClosureData

namespace Borcea.FiniteExclusions.CentroidCover
open FiniteCells BorceaVariance

/-- Conclude an exponent band directly from an accepted finite register. -/
theorem degreeBound_of_accepted (t : Band) (tree : Tree) (radius : ℚ)
    (verified : accepts t tree ⟨⟨0,radius⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩)
    {m : ℕ} (hl : 2 ≤ t.lo) (hm : t.lo ≤ m) (hmH : m ≤ t.hi) (hmN : m+1 ≤ 350)
    (hV : 0 ≤ t.variance) (hdim : ((m+1:ℕ):ℝ)^3 ≤ (t.variance:ℝ)^17)
    (hlog : (t.logLower:ℝ) ≤ Real.log ((m:ℝ)+1))
    (hrad : finiteRadius1710 (m+1) ≤ radius) {p : ℝ} (hp : 17/10 ≤ p) :
    DegreeBound (m+1) p := by
  intro w i
  apply MarkedBound.mono (p:=17/10) _ (by norm_num) hp
  by_contra hbad
  obtain ⟨z,a,c,ha,hi,hz,hcost,hfar⟩ :=
    normalize_strict_counterexample (by omega : 2 ≤ m+1) (by norm_num : 0 < (17/10:ℝ)) w i hbad
  have far k h := (hfar k h).le
  have hV' : 0 ≤ (t.variance:ℝ) := by exact_mod_cast hV
  have hU := seventeenTenths_ordinary_cap (by omega : 0 < m+1) z c hz hcost.le hV' hdim
  have ratio : (((m+1:ℕ):ℝ)-2)/(((m+1:ℕ):ℝ)-1) ≤ 1 := by
    have : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    push_cast
    apply (div_le_one (by linarith)).2
    linarith
  have hUV := mul_le_of_le_one_left hV' ratio
  obtain ⟨ζ,hζ,hf⟩ := physical_feasibility_of_cap (by omega : 2 ≤ m+1) z i a ha hi hz
    t.variance t.variance hU hUV far
  have fit : t.Envelope a ‖mean (reciprocalFamily a ζ)‖ (secondMoment (reciprocalFamily a ζ))
      (factorMean (reciprocalFamily a ζ) a 1) :=
    physical_centroidEnvelope hl hm hmH hlog z i a ha hi c hz hcost hfar ζ hζ t.variance hU hUV
  have har := (seventeenTenths_finite_radius (by omega : 3 ≤ m+1) hmN z i a hi c hz hcost far).le.trans
    (Rat.cast_le.mpr hrad)
  have hr : ‖mean (reciprocalFamily a ζ)‖ ≤ 1 := by
    have h := hf.mean_square.trans hf.second_le_one
    nlinarith [sq_nonneg (‖mean (reciprocalFamily a ζ)‖-1)]
  apply excludes t tree fit _ verified
  simpa only [Cell.Contains,Interval.Contains,Rat.cast_zero,Rat.cast_one] using
    (show (0 ≤ a ∧ a ≤ (radius:ℝ)) ∧
      (0 ≤ ‖mean (reciprocalFamily a ζ)‖ ∧ ‖mean (reciprocalFamily a ζ)‖ ≤ 1) ∧
      (0 ≤ secondMoment (reciprocalFamily a ζ) ∧ secondMoment (reciprocalFamily a ζ) ≤ 1) ∧
      (0 ≤ (0:ℝ) ∧ (0:ℝ) ≤ 1) from
      ⟨⟨ha,har⟩,⟨norm_nonneg _,hr⟩,⟨QuadraticTangZhang.secondMoment_nonneg _,hf.second_le_one⟩,
        le_rfl,zero_le_one⟩)

/-- A shared certificate proves the full marked inequality at every center throughout
degrees 291 through 299 and at every exponent at least seventeen tenths. -/
theorem degrees291to299_bound {n : ℕ} (hn : 291 ≤ n) (hn1 : n ≤ 299) {p : ℝ} (hp : 17/10 ≤ p) :
    DegreeBound n p := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  apply degreeBound_of_accepted degrees291to299 degrees291to299Tree (63/20) degrees291to299_accepted
    (by decide) (by change 290 ≤ m; omega) (by change m ≤ 298; omega) (by omega)
    (by norm_num [degrees291to299]) _ _ _ hp
  · have hdim := pow_le_pow_left₀ (Nat.cast_nonneg (m+1)) (show ((m+1:ℕ):ℝ) ≤ 299 by exact_mod_cast hn1) 3
    apply hdim.trans
    norm_num [degrees291to299]
  · have h291 : (291:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast hn
    apply le_trans _ (Real.log_le_log (by norm_num : (0:ℝ)<291) h291)
    have hx := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (291/256:ℝ))
    rw [show (291:ℝ)=2^8*(291/256) by norm_num,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num [degrees291to299] at hx ⊢
    linarith [Real.log_two_gt_d9]
  · simp [finiteRadius1710,show ¬m+1≤20 by omega,show ¬m+1≤32 by omega,show ¬m+1≤60 by omega,
      show ¬m+1≤100 by omega,show ¬m+1≤140 by omega]

end Borcea.FiniteExclusions.CentroidCover
