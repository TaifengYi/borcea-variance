import Borcea.SeventeenWeightedCover

namespace Borcea.FiniteExclusions.SharpLog.Weighted
open BorceaVariance CentroidCover SignedCover FiniteCells

def Supports (R : Register) : Prop := ∀ {n : ℕ}, 2≤n →
  ∀ (z : Fin n → ℂ) (i : Fin n) (a : ℝ), 0≤a → z i=(a:ℂ) →
    ∀ c : ℂ, ∑j,z j=0 → (∑j,‖z j-c‖^(17/10:ℝ)≤n) → (rootPoly z).derivative.eval (z i)≠0 →
      ∀ u : ℚ, a≤(u:ℝ) → u≤R.upper u →
        0≤R.cap u ∧ Real.log ‖(rootPoly z).derivative.eval (z i)‖≤(↑(n-1):ℝ)*R.cap u+R.offset u

theorem fine_supports : Supports register := by
  intro n hn z i a ha hi c hz hcost hd u hau hu
  refine ⟨cap_nonneg _,?_⟩
  have h := physical_log_cap hn z i a ha hi c hz hcost hd (index u) (hau.trans (Rat.cast_le.mpr hu))
  simpa only [register,Rat.cast_div,Rat.cast_ofNat] using h

theorem of_strengthened {m : ℕ} (R : Register) (P : ℚ) (t : Band)
    (hL : 2≤t.lo) (hm : t.lo≤m) (hmH : m≤t.hi) (z : Fin (m+1)→ℂ) (i : Fin (m+1))
    (a : ℝ) (ha : 0≤a) (hi : z i=(a:ℂ)) (hd : (rootPoly z).derivative.eval (z i)≠0)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hP : ∏ j, ‖z j‖ ≤ (P:ℝ)) (hmarked : ∏ j, ‖z j‖ ≤ 2*a)
    (e : Strengthened R P t a ‖mean (reciprocalFamily a ζ)‖
      (secondMoment (reciprocalFamily a ζ)) (factorMean (reciprocalFamily a ζ) a 1)) :
    Extra R P t a ‖mean (reciprocalFamily a ζ)‖ (secondMoment (reciprocalFamily a ζ))
      (factorMean (reciprocalFamily a ζ) a 1) := by
  refine ⟨e,?_⟩
  intro b hb K K0 K1 hk hg
  have hprod := le_min hP (hmarked.trans (mul_le_mul_of_nonneg_left hb.2.1 (by norm_num : (0:ℝ)≤2)))
  have p := degree_band_weighted_primitive hL hm hmH z i ha hb.2.1 hi hd ζ hζ
    (by exact_mod_cast K0) (by exact_mod_cast K1) hk hprod e.signedExtra.base.feasible.second_le_one hb.2.2.2.1 hb.2.2.2.2.2
    (by dsimp [gamma] at hg; exact_mod_cast hg)
  simpa only [weightedValue,joint,gamma,Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,
    Rat.cast_min,Rat.cast_one,Rat.cast_ofNat,Rat.cast_sub,Rat.cast_natCast] using p

theorem normalized {R : Register} (support : Supports R) : Normalized (accepts R) := by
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
  have ext := of_strengthened R P t hL hm hmH z i a ha hi hd ζ hζ hP hmarked e
  have hr : ‖mean (reciprocalFamily a ζ)‖ ≤ 1 := by
    have h := feas.mean_square.trans feas.second_le_one
    nlinarith [sq_nonneg (‖mean (reciprocalFamily a ζ)‖-1)]
  apply excludes t tree ext _ verified
  simpa only [Cell.Contains,Interval.Contains,Rat.cast_zero,Rat.cast_one] using
    (show (0≤a ∧ a≤(radius:ℝ)) ∧ (0≤‖mean (reciprocalFamily a ζ)‖ ∧ ‖mean (reciprocalFamily a ζ)‖≤1) ∧
      (0≤secondMoment (reciprocalFamily a ζ) ∧ secondMoment (reciprocalFamily a ζ)≤1) ∧
      (0≤(0:ℝ) ∧ (0:ℝ)≤1) from
      ⟨⟨ha,hmax⟩,⟨norm_nonneg _,hr⟩,⟨QuadraticTangZhang.secondMoment_nonneg _,feas.second_le_one⟩,
        le_rfl,zero_le_one⟩)


end Borcea.FiniteExclusions.SharpLog.Weighted
