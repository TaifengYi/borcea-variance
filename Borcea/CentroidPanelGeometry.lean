import Borcea.CentroidPanelPhysical
import Borcea.LowDegreeRealFloors

namespace Borcea.FiniteExclusions.Panel
open BorceaVariance SharpLog FiniteCells SignedCover CentroidCover CriticalCover Polynomial

def geometricNumerator (V : ℚ) (b : Box) : ℚ :=
  max (b.al^2+b.rl^2-max 0 (b.ah^2+V-1)*(1-b.sl))
    (1+b.al^2*b.rl^2-V*(b.sh-b.rl^2))

def geometricFloor (V : ℚ) (b : Box) : ℚ :=
  if 0≤b.al ∧ 0≤b.rl ∧ 0<b.ah ∧ 0<geometricNumerator V b then geometricNumerator V b/(2*b.ah)
  else -1

def withGeometry (F : Floor) (t : Band) (b : Box) : ℚ := max (F b) (geometricFloor t.variance b)

theorem geometricFloor_sound {m : ℕ} (hm : 0<m) (w : LowDegreeCover.Configuration m) (b : Box)
    (hb : b.Contains w.a ‖mean w.q‖ (secondMoment w.q)) (hr : ‖mean w.q‖≤1)
    (V : ℚ) (hV : secondMoment w.critical≤(V:ℝ)) : (geometricFloor V b:ℝ)≤(mean w.q).re := by
  unfold geometricFloor
  split_ifs with guard
  · obtain ⟨bal,brl,bah,num⟩ := guard
    let c : Cell := ⟨⟨b.al,b.ah⟩,⟨b.rl,b.rh⟩,⟨b.sl,b.sh⟩,⟨0,1⟩⟩
    have hc : w.inCell c := by
      simp only [LowDegreeCover.Configuration.inCell,Cell.Contains,FiniteCells.Interval.Contains,c,Rat.cast_zero,Rat.cast_one]
      exact ⟨⟨hb.1,hb.2.1⟩,⟨hb.2.2.1,hb.2.2.2.1⟩,⟨hb.2.2.2.2.1,hb.2.2.2.2.2⟩,
        (show 0≤∏j,‖w.z j‖ by positivity),w.product_le⟩
    have hn : (0:ℝ)<geometricNumerator V b := by exact_mod_cast num
    have hp : (0:ℝ)<b.ah := by exact_mod_cast bah
    have hrpos : (0:ℝ)<((geometricNumerator V b/(2*b.ah):ℚ):ℝ) := by push_cast; positivity
    apply w.realFloor_geometric hm c hc hV (by exact_mod_cast bal) (by exact_mod_cast brl) hp hrpos
    change _ ≤ (b.al:ℝ)^2+(b.rl:ℝ)^2-max 0 ((b.ah:ℝ)^2+V-1)*(1-(b.sl:ℝ)) ∨
      _ ≤ 1+(b.al:ℝ)^2*(b.rl:ℝ)^2-(V:ℝ)*((b.sh:ℝ)-(b.rl:ℝ)^2)
    rw [←le_max_iff]
    change 2*(b.ah:ℝ)*((geometricNumerator V b/(2*b.ah):ℚ):ℝ) ≤ _
    rw [Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat]
    have cancelled : 2*(b.ah:ℝ)*((geometricNumerator V b:ℝ)/(2*(b.ah:ℝ)))=(geometricNumerator V b:ℝ) := by
      field_simp [hp.ne']
    rw [cancelled]
    simp [geometricNumerator]
  · have h := Complex.abs_re_le_norm (mean w.q)
    push_cast
    linarith only [neg_abs_le ((mean w.q).re),h,hr]

theorem geometry_supportsWith {F : ℚ → Band → Floor} (floors : SupportsWith F) :
    SupportsWith (fun P t => withGeometry (F P t) t) := by
  intro P t m hl hm hmH hh p1 hlog z i a ha hi c hz cost hf U hU hUV hP ζ hζ hfar b hb hr
  have original := floors P t hl hm hmH hh p1 hlog z i a ha hi c hz cost hf U hU hUV hP ζ hζ hfar b hb hr
  have hd : (rootPoly z).derivative.eval (z i)≠0 := by
    intro he
    have h := hf _ he
    rw [dist_self] at h
    linarith
  have far (j : Fin m) : 1<‖(a:ℂ)-ζ j‖ := by
    have mem : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa [hi,dist_eq_norm] using hf _ (isRoot_of_mem_roots mem)
  obtain ⟨hcent,_,hV⟩ := FiniteBeta.critical_data (by omega :2≤m+1) z i a hi hz
    (fun w hw => (hf w hw).le) ζ hζ U t.variance hU hUV
  let w : LowDegreeCover.Configuration m := ⟨z,i,a,ha,hi,hd,ζ,hζ,hcent,far,hP.trans (by exact_mod_cast p1)⟩
  exact (by simpa [withGeometry] using max_le original (geometricFloor_sound (by omega) w b hb hr t.variance hV))

theorem geometry_normalized {R : Register} (support : Weighted.Supports R) {F : Floor} (floors : CriticalCover.Supports F) :
    Normalized (fun P t => Panel.check (withGeometry F t) R P t) := by
  apply normalizedWith (F:=fun _ t => withGeometry F t) support
  apply geometry_supportsWith (F:=fun _ _ => F)
  intro P t m hl hm hmH hh p1 hlog z i a ha hi c hz cost hf U hU hUV hP
  have h17 : ∑j, ‖z j-c‖^(17/10:ℝ) < (m+1:ℕ) := by simpa only [dist_eq_norm] using cost
  exact floors (by omega) (hmH.trans hh) z i a ha hi c hz h17.le

end Borcea.FiniteExclusions.Panel
