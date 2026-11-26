import Borcea.SeventeenMeshCover
import Borcea.SeventeenWeightedPhysical

namespace Borcea.FiniteExclusions.SharpLog.Mesh
open BorceaVariance CentroidCover SignedCover FiniteCells

theorem normalized {R : Register} (support : Weighted.Supports R) : Normalized (accepts R) := by
  intro P t tree radius verified m hL hm hmH hlog z i a ha hmax hi c hz cost hf U hU hUV hP
  obtain ⟨ζ,hζ,feas⟩ := physical_feasibility_of_cap (by omega : 2≤m+1) z i a ha hi hz
    U t.variance hU hUV (fun w hw => (hf w hw).le)
  have hd : (rootPoly z).derivative.eval (z i) ≠ 0 := by
    intro he
    have h := hf _ he
    rw [dist_self] at h
    linarith
  have h17 : ∑j, ‖z j-c‖^(17/10:ℝ) < (m+1:ℕ) := by simpa only [dist_eq_norm] using cost
  have reg (b : Box) (hb : b.Contains a ‖mean (reciprocalFamily a ζ)‖ (secondMoment (reciprocalFamily a ζ)))
      (hu : b.ah≤R.upper b.ah) :
      0≤R.cap b.ah ∧ Real.log ‖(rootPoly z).derivative.eval (z i)‖≤(m:ℝ)*R.cap b.ah+R.offset b.ah := by
    simpa only [Nat.add_sub_cancel] using support (by omega : 2≤m+1) z i a ha hi c hz h17.le hd b.ah hb.2.1 hu
  have e := physical_strengthened R t hL hm hmH hlog z i a ha hi c hz cost hf ζ hζ U hU hUV hP reg
  have hmarked := marked_product_le_twice z i c hz h17.le
  rw [hi,Complex.norm_real,Real.norm_of_nonneg ha] at hmarked
  have base := Weighted.of_strengthened R P t hL hm hmH z i a ha hi hd ζ hζ hP hmarked e
  obtain ⟨hcent,far,hV⟩ := FiniteBeta.critical_data (by omega : 2≤m+1)
    z i a hi hz (fun w hw => (hf w hw).le) ζ hζ U t.variance hU hUV
  let q := reciprocalFamily a ζ
  have qu (j : Fin m) : ‖q j‖≤1 := by
    dsimp [q,reciprocalFamily]; rw [norm_inv]; exact inv_le_one_of_one_le₀ (far j)
  have hLp : 0<t.lo := by omega
  have hmpos : 0<m := by omega
  have hs0 := QuadraticTangZhang.secondMoment_nonneg q
  have ext : Extra R P t a ‖mean q‖ (secondMoment q) (factorMean q a 1) := by
    refine ⟨base,?_⟩
    intro b hb bal brl bsl D guardD
    have bet := FiniteBeta.physical_beta_box (by omega : 2≤m+1) z i a ha hi hz
      (fun w hw => (hf w hw).le) ζ hζ U t.variance hU hUV b ⟨bal,brl,bsl⟩ hb
    change (b.betaH t.variance:ℝ)≤2*a*(mean q).re-a^2*secondMoment q ∧
      ((b.al^2*b.sl:ℚ):ℝ)≤a^2*secondMoment q at bet
    have bh : (lowerRe R t b D:ℝ) ≤ ‖mean q‖ ∧
        (betaGap R t b D:ℝ)≤2*a*(mean q).re-a^2*secondMoment q := by
      by_cases hD : D=0
      · simp only [lowerRe,betaGap,if_pos hD,Rat.cast_zero]
        exact ⟨norm_nonneg _,bet.1⟩
      obtain ⟨hu,hdec,hexp⟩ := guardD.resolve_left hD
      obtain ⟨npos,cap⟩ := reg b hb hu
      have diff : Real.log ‖(rootPoly z).derivative.eval (z i)‖-Real.log ((m:ℝ)+1)≤(logDiffWith R t b:ℝ) := by
        dsimp only [logDiffWith]; push_cast
        have hmle : (m:ℝ)≤t.hi := by exact_mod_cast hmH
        have nc : 0≤(R.cap b.ah:ℝ) := by exact_mod_cast npos
        linarith only [cap,hlog,mul_le_mul_of_nonneg_right hmle nc]
      have sumdiff := (physical_critical_log_sum z i hi ζ hζ far).symm.le.trans diff
      have crude := critical_log_cell hLp hm z i ha hb.1 hb.2.1 hi ζ hζ hcent far hV
        le_rfl hb.2.2.2.2.2 diff
      have dbase := (Rat.cast_le (K:=ℝ)).mpr hdec
      have dxp := (Rat.cast_le (K:=ℝ)).mpr hexp
      simp only [slack,Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_max,Rat.cast_mul,Rat.cast_pow,
        Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] at dbase dxp
      have sharp := critical_jensen_radius_cell hLp hm a ζ hcent far hb.1 hb.2.2.2.2.1
        hb.2.2.2.2.2 sumdiff dbase dxp
      have low : (lowerRe R t b D:ℝ)≤(mean q).re := by
        unfold lowerRe; rw [if_neg hD,Rat.cast_max,max_le_iff]
        constructor
        · simpa only [realFloor,criticalLogFloor,Rat.cast_sub,Rat.cast_div,Rat.cast_add,Rat.cast_mul,
            Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one,Rat.cast_max,Rat.cast_zero] using crude.1
        · simpa only [jensenRadiusCoeff,Rat.cast_sub,Rat.cast_div,Rat.cast_add,Rat.cast_mul,
            Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one,Rat.cast_max,Rat.cast_zero] using sharp
      refine ⟨low.trans (Complex.re_le_norm _),?_⟩
      simp only [betaGap,if_neg hD,Rat.cast_max,max_le_iff]
      refine ⟨bet.1,?_⟩
      let F := (lowerRe R t b D:ℝ)
      have term : min ((b.al:ℝ)*F) ((b.ah:ℝ)*F) ≤ a*F := by
        rcases le_total 0 F with sign|sign
        · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hb.1 sign)
        · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hb.2.1 sign)
      push_cast
      change 2*min ((b.al:ℝ)*F) ((b.ah:ℝ)*F)-(b.ah:ℝ)^2*b.sh ≤ _
      nlinarith only [term,mul_le_mul_of_nonneg_left low ha,
        mul_le_mul (pow_le_pow_left₀ ha hb.2.1 2) hb.2.2.2.2.2 hs0 (sq_nonneg (b.ah:ℝ))]
    have fk := factorMean_sq_le_beta hmpos q a 1
    simp only [beta,one_pow,mul_one] at fk
    refine ⟨bh.1,by linarith only [fk,bh.2],?_⟩
    intro K K0 K1 hk goodI
    have prod := le_min hP (hmarked.trans (mul_le_mul_of_nonneg_left hb.2.1 (by norm_num : (0:ℝ)≤2)))
    exact physical_score t b hL hm hmH z i ha hi ζ hζ hd qu (mul_nonneg (sq_nonneg _) bsl)
      bet.2 bh.2 (by exact_mod_cast K0) (by exact_mod_cast K1) hk hb feas.second_le_one prod goodI
  have hr : ‖mean (reciprocalFamily a ζ)‖ ≤ 1 := by
    have h := feas.mean_square.trans feas.second_le_one
    nlinarith [sq_nonneg (‖mean (reciprocalFamily a ζ)‖-1)]
  apply Mesh.excludes t tree ext _ verified
  simpa only [Cell.Contains,Interval.Contains,Rat.cast_zero,Rat.cast_one] using
    (show (0≤a ∧ a≤(radius:ℝ)) ∧ (0≤‖mean (reciprocalFamily a ζ)‖ ∧ ‖mean (reciprocalFamily a ζ)‖≤1) ∧
      (0≤secondMoment (reciprocalFamily a ζ) ∧ secondMoment (reciprocalFamily a ζ)≤1) ∧
      (0≤(0:ℝ) ∧ (0:ℝ)≤1) from
      ⟨⟨ha,hmax⟩,⟨norm_nonneg _,hr⟩,⟨QuadraticTangZhang.secondMoment_nonneg _,feas.second_le_one⟩,
        le_rfl,zero_le_one⟩)


end Borcea.FiniteExclusions.SharpLog.Mesh
