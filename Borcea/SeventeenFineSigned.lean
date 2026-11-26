import Borcea.SeventeenFineLogRegister
import Borcea.CentroidSignedPhysical

namespace Borcea.FiniteExclusions.SharpLog
open BorceaVariance CentroidCover SignedCover FiniteCells

def index (x : ℚ) : Fin 512 :=
  ⟨min ((1024*x).ceil.toNat-1) 511,lt_of_le_of_lt (min_le_right _ _) (by decide)⟩

def register : SignedCover.Register :=
  ⟨fun x => upper (index x),fun x => (row (index x)).cap,fun _ => 13/20⟩

theorem normalized_fine_cover {P : ℚ} (t : Band) (tree : Tree) (radius : ℚ)
    (verified : SignedCover.acceptsWith register P t tree ⟨⟨0,radius⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true)
    {m : ℕ} (hL : 2 ≤ t.lo) (hm : t.lo≤m) (hmH : m≤t.hi)
    (hlog : (t.logLower:ℝ)≤Real.log ((m:ℝ)+1)) (z : Fin (m+1) → ℂ) (i : Fin (m+1))
    (a : ℝ) (ha : 0≤a) (hmax : a≤(radius:ℝ)) (hi : z i=(a:ℂ)) (c : ℂ) (hz : ∑ j,z j=0)
    (cost : ∑ j,dist (z j) c^(17/10:ℝ)<(m+1:ℕ))
    (hf : ∀ w, (rootPoly z).derivative.eval w=0 → 1<dist (z i) w)
    (U : ℝ) (hU : (∑ j,‖z j‖^2)/((m+1:ℕ):ℝ)≤U)
    (hUV : (((m+1:ℕ):ℝ)-2)/(((m+1:ℕ):ℝ)-1)*U ≤ (t.variance:ℝ))
    (hP : ∏ j, ‖z j‖ ≤ (P:ℝ)) : False := by
  obtain ⟨ζ,hζ,feas⟩ := physical_feasibility_of_cap (by omega : 2≤m+1) z i a ha hi hz
    U t.variance hU hUV (fun w hw => (hf w hw).le)
  have hd : (rootPoly z).derivative.eval (z i) ≠ 0 := by
    intro hr
    have h := hf _ hr
    rw [dist_self] at h
    linarith
  have reg (b : Box) (hb : b.Contains a ‖mean (reciprocalFamily a ζ)‖ (secondMoment (reciprocalFamily a ζ)))
      (hu : b.ah≤register.upper b.ah) :
      0≤register.cap b.ah ∧ Real.log ‖(rootPoly z).derivative.eval (z i)‖≤
        (m:ℝ)*register.cap b.ah+register.offset b.ah := by
    refine ⟨cap_nonneg _,?_⟩
    have h := physical_log_cap (by omega : 2≤m+1) z i a ha hi c hz
      (by simpa only [dist_eq_norm] using cost.le) hd (index b.ah)
      (hb.2.1.trans (Rat.cast_le.mpr hu))
    simpa only [register,Nat.add_sub_cancel,Rat.cast_div,Rat.cast_ofNat] using h
  have ext := physical_signedCoverWith register t hL hm hmH hlog z i a ha hi c hz cost hf ζ hζ U hU hUV hP reg
  have hr : ‖mean (reciprocalFamily a ζ)‖ ≤ 1 := by
    have h := feas.mean_square.trans feas.second_le_one
    nlinarith [sq_nonneg (‖mean (reciprocalFamily a ζ)‖-1)]
  apply SignedCover.excludes t tree ext _ verified
  simpa only [Cell.Contains,Interval.Contains,Rat.cast_zero,Rat.cast_one] using
    (show (0≤a ∧ a≤(radius:ℝ)) ∧ (0≤‖mean (reciprocalFamily a ζ)‖ ∧ ‖mean (reciprocalFamily a ζ)‖≤1) ∧
      (0≤secondMoment (reciprocalFamily a ζ) ∧ secondMoment (reciprocalFamily a ζ)≤1) ∧
      (0≤(0:ℝ) ∧ (0:ℝ)≤1) from
      ⟨⟨ha,hmax⟩,⟨norm_nonneg _,hr⟩,⟨QuadraticTangZhang.secondMoment_nonneg _,feas.second_le_one⟩,
        le_rfl,zero_le_one⟩)


end Borcea.FiniteExclusions.SharpLog
