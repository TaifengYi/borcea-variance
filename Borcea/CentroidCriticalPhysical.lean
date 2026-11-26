import Borcea.CentroidCriticalCover

namespace Borcea.FiniteExclusions.CriticalCover
open BorceaVariance CentroidCover SignedCover FiniteCells SharpLog

def Supports (F : Floor) : Prop := ∀ {m : ℕ}, 0<m → m≤299 →
  ∀ (z : Fin (m+1)→ℂ) (i : Fin (m+1)) (a : ℝ), 0≤a → z i=(a:ℂ) →
  ∀ c : ℂ, ∑j,z j=0 → (∑j, ‖z j-c‖^(17/10:ℝ)≤(m+1:ℕ)) →
  ∀ ζ : Fin m→ℂ, ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots →
  (∀ j, 1≤‖(a:ℂ)-ζ j‖) → ∀ b : Box,
  b.Contains a ‖mean (reciprocalFamily a ζ)‖ (secondMoment (reciprocalFamily a ζ)) →
  ‖mean (reciprocalFamily a ζ)‖≤1 →
    (F b:ℝ)≤(mean (reciprocalFamily a ζ)).re

def LocalFloor {m : ℕ} (F : Floor) (z : Fin (m+1)→ℂ) (a : ℝ) : Prop :=
  ∀ (ζ : Fin m→ℂ), ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots →
    (∀j, 1≤‖(a:ℂ)-ζ j‖) → ∀ b : Box,
    b.Contains a ‖mean (reciprocalFamily a ζ)‖ (secondMoment (reciprocalFamily a ζ)) →
    ‖mean (reciprocalFamily a ζ)‖≤1 → (F b:ℝ)≤(mean (reciprocalFamily a ζ)).re

theorem physical_extra {R : Register} (support : Weighted.Supports R) {F : Floor} {P : ℚ}
    (t : Band) {m : ℕ} (hL : 2≤t.lo) (hm : t.lo≤m) (hmH : m≤t.hi)
    (hlog : (t.logLower:ℝ)≤Real.log ((m:ℝ)+1)) (z : Fin (m+1)→ℂ) (i : Fin (m+1))
    (a : ℝ) (ha : 0≤a) (hi : z i=(a:ℂ)) (c : ℂ) (hz : ∑ j,z j=0)
    (cost : ∑ j,dist (z j) c^(17/10:ℝ)<(m+1:ℕ))
    (hf : ∀ w, (rootPoly z).derivative.eval w=0 → 1<dist (z i) w)
    (U : ℝ) (hU : (∑ j,‖z j‖^2)/((m+1:ℕ):ℝ)≤U)
    (hUV : (((m+1:ℕ):ℝ)-2)/(((m+1:ℕ):ℝ)-1)*U ≤ (t.variance:ℝ))
    (hP : ∏ j, ‖z j‖ ≤ (P:ℝ)) (floors : LocalFloor F z a) :
    ∃ (ζ : Fin m→ℂ), ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots ∧
      ∑j,ζ j=0 ∧ ‖mean (reciprocalFamily a ζ)‖≤1 ∧ secondMoment (reciprocalFamily a ζ)≤1 ∧
      Extra F R P t a ‖mean (reciprocalFamily a ζ)‖ (secondMoment (reciprocalFamily a ζ))
        (factorMean (reciprocalFamily a ζ) a 1) ∧
      ∀ b : Box, b.Contains a ‖mean (reciprocalFamily a ζ)‖ (secondMoment (reciprocalFamily a ζ)) →
        (0≤b.al ∧ 0≤b.rl ∧ 0≤b.sl) →
        (curvature F t b:ℝ)≤2*a*(mean (reciprocalFamily a ζ)).re-a^2*secondMoment (reciprocalFamily a ζ) := by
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
  have ext := Weighted.of_strengthened R P t hL hm hmH z i a ha hi hd ζ hζ hP hmarked e
  let q := reciprocalFamily a ζ
  have deg : 0<m := by omega
  obtain ⟨hcent,hfar,hvar⟩ := FiniteBeta.critical_data (by omega : 2≤m+1) z i a hi hz
    (fun w h => (hf w h).le) ζ hζ U t.variance hU hUV
  have fl (b : Box) (hb : b.Contains a ‖mean q‖ (secondMoment q)) : (F b:ℝ)≤(mean q).re :=
    floors ζ hζ hfar b hb (by
      have h := feas.mean_square.trans feas.second_le_one
      nlinarith [sq_nonneg (‖mean q‖-1)])
  have moments (b : Box) (hb : b.Contains a ‖mean q‖ (secondMoment q))
      (dom : 0≤b.al ∧ 0≤b.rl ∧ 0≤b.sl) :
      (curvature F t b:ℝ)≤2*a*(mean q).re-a^2*secondMoment q ∧ (down b.betaAA:ℝ)≤a^2*secondMoment q := by
    have hbase := FiniteBeta.physical_beta_box (by omega : 2≤m+1) z i a ha hi hz
      (fun w h => (hf w h).le) ζ hζ U t.variance hU hUV b dom hb
    refine ⟨(Rat.cast_le.mpr (down_le _)).trans ?_,(Rat.cast_le.mpr (down_le _)).trans hbase.2⟩
    simp only [Rat.cast_max,max_le_iff,Rat.cast_sub,Rat.cast_mul,Rat.cast_min,
      Rat.cast_ofNat,Rat.cast_pow]
    refine ⟨hbase.1,?_⟩
    have lov : min ((b.al:ℝ)*(F b:ℝ)) ((b.ah:ℝ)*(F b:ℝ)) ≤ a*(F b:ℝ) := by
      rcases le_total 0 (F b:ℝ) with h|h
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hb.1 h)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hb.2.1 h)
    have aa := mul_le_mul (pow_le_pow_left₀ ha hb.2.1 2) hb.2.2.2.2.2
      (QuadraticTangZhang.secondMoment_nonneg q) (sq_nonneg (b.ah:ℝ))
    linarith only [lov,mul_le_mul_of_nonneg_left (fl b hb) ha,aa]
  have proof : Extra F R P t a ‖mean q‖ (secondMoment q) (factorMean q a 1) := by
    refine ⟨ext,fun b hb => (fl b hb).trans (Complex.re_le_norm _),?_,?_⟩
    · intro b hb dom
      have bound := factorMean_sq_le_beta deg q a 1
      simp only [beta,one_pow,mul_one] at bound
      linarith only [bound,(moments b hb dom).1]
    · intro b hb dom K hK hK1 hk hH hI
      have hprod := le_min hP (hmarked.trans (mul_le_mul_of_nonneg_left hb.2.1 (by norm_num : (0:ℝ)≤2)))
      have hr : Real.sqrt (secondMoment q)≤(upperRoot b.sh:ℝ) := (Real.sqrt_le_left
        (by exact_mod_cast (upperRoot_spec b.sh).1)).mpr (hb.2.2.2.2.2.trans
          (by exact_mod_cast (upperRoot_spec b.sh).2))
      have aa0 : 0≤b.betaAA := mul_nonneg (sq_nonneg _) dom.2.2
      have fl0 : 0≤⌊4096*b.betaAA⌋ := Int.floor_nonneg.mpr (mul_nonneg (by norm_num) aa0)
      have aa : 0≤down b.betaAA := div_nonneg (by exact_mod_cast fl0) (by norm_num)
      rw [integral_eq] at hI
      have test := band_quadratic_test deg hm hmH z i ha hb.2.1 hi hd ζ hζ hfar hprod
        (by exact_mod_cast hK : 0≤(K:ℝ)) (by exact_mod_cast hK1.le) hk
        hb.2.2.2.1 hb.2.2.2.2.2 feas.second_le_one hr (down b.betaAA) (curvature F t b) aa hH
        (moments b hb dom).1 (moments b hb dom).2 hI
      simpa only [quadScore,Weighted.joint,integral_eq,Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,
        Rat.cast_min,Rat.cast_one,Rat.cast_ofNat,Rat.cast_sub,Rat.cast_natCast,mul_assoc] using test
  have hr : ‖mean (reciprocalFamily a ζ)‖ ≤ 1 := by
    have h := feas.mean_square.trans feas.second_le_one
    nlinarith [sq_nonneg (‖mean (reciprocalFamily a ζ)‖-1)]
  exact ⟨ζ,hζ,hcent,hr,feas.second_le_one,proof,fun b hb dom => (moments b hb dom).1⟩

theorem normalized {R : Register} (support : Weighted.Supports R) {F : Floor} (floors : Supports F) :
    Normalized (check F R) := by
  intro P t tree radius verified m hL hm hmH hlog z i a ha hmax hi c hz cost hf U hU hUV hP
  obtain ⟨range,verified⟩ := Bool.and_eq_true_iff.mp verified
  have lowdeg : t.hi≤299 := of_decide_eq_true range
  have h17 : ∑j, ‖z j-c‖^(17/10:ℝ) < (m+1:ℕ) := by simpa only [dist_eq_norm] using cost
  obtain ⟨ζ,hζ,hcent,hr,hs,proof,curv⟩ := physical_extra support t hL hm hmH hlog z i a ha hi c hz cost hf U hU hUV hP
    (floors (by omega) (hmH.trans lowdeg) z i a ha hi c hz h17.le)
  apply excludes proof tree _ verified
  simpa only [Cell.Contains,Interval.Contains,Rat.cast_zero,Rat.cast_one] using
    (show (0≤a ∧ a≤(radius:ℝ)) ∧ (0≤‖mean (reciprocalFamily a ζ)‖ ∧ ‖mean (reciprocalFamily a ζ)‖≤1) ∧
      (0≤secondMoment (reciprocalFamily a ζ) ∧ secondMoment (reciprocalFamily a ζ)≤1) ∧
      (0≤(0:ℝ) ∧ (0:ℝ)≤1) from
      ⟨⟨ha,hmax⟩,⟨norm_nonneg _,hr⟩,⟨QuadraticTangZhang.secondMoment_nonneg _,hs⟩,
        le_rfl,zero_le_one⟩)


end Borcea.FiniteExclusions.CriticalCover
