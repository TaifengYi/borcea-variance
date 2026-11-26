import Borcea.RangeBridgeBank
import Borcea.CentroidWideOffsets
import Borcea.UniformBoxBounds

namespace Borcea.FiniteExclusions.MiddleScatter
open BorceaVariance CentroidCover FiniteCells CriticalCover SharpLog LowDegreeCover Polynomial

/-- Two terms of the odd logarithmic series give a rational upper bound
on the logarithm of a reciprocal second moment at most one. -/
def logUpper (s : ℚ) : ℚ :=
  let x := (1-s)/(1+s)
  (-2)*(x+x^3/3)

theorem logUpper_sound {s : ℚ} (hs : 0<s) (hs1 : s≤1) : Real.log (s:ℝ)≤(logUpper s:ℝ) := by
  let y : ℝ := s
  let x := (1-y)/(1+y)
  have y0 : 0<y := Rat.cast_pos.mpr hs
  have y1 : y≤1 := by dsimp [y]; exact_mod_cast hs1
  have pos : 0<1+y := by linarith
  have x0 : 0≤x := div_nonneg (sub_nonneg.mpr y1) pos.le
  have x1 : x<1 := by apply (div_lt_one pos).mpr; linarith
  have eq : (1+x)/(1-x)=y⁻¹ := by dsimp only [x]; field_simp [y0.ne',pos.ne']; ring
  have h := Real.sum_range_le_log_div x0 x1 2
  rw [eq,Real.log_inv] at h
  norm_num [Finset.sum_range_succ] at h
  change Real.log y ≤ _
  unfold logUpper
  push_cast
  change Real.log y ≤ -2*(x+x^3/3)
  linarith

def wideJ (t : Band) (b : Box) : ℚ :=
  max 0 (WideLog.markedRegister.cap b.ah+
    (WideLog.markedRegister.offset b.ah-t.logLower)/t.lo)

def floor (t : Band) (b : Box) : ℚ :=
  if t.lo=t.hi ∧ 0<t.variance ∧ b.ah≤WideLog.markedRegister.upper b.ah ∧
      0<b.sh ∧ b.sh≤1 then
    let J := wideJ t b
    let D := 2*b.sh*max 0 (logUpper b.sh+2*J)
    max (realFloor b t.variance J) (UniformBoxes.scatterFloor b t.variance D)
  else -1

def withScatter (F : ℚ→Band→Floor) (P : ℚ) (t : Band) (b : Box) : ℚ :=
  max (F P t b) (floor t b)

theorem supportsWith {F : ℚ→Band→Floor} (support : Panel.SupportsWith F) :
    Panel.SupportsWith (withScatter F) := by
  intro P t m ht hl hh hN p1 hlog z i a ha hi c hz hc hf U hU hUV hP ζ hζ hfar b hb hr
  have base := support P t ht hl hh hN p1 hlog z i a ha hi c hz hc hf U hU hUV hP ζ hζ hfar b hb hr
  simp only [withScatter,Rat.cast_max]
  apply max_le base
  unfold floor
  split_ifs with good
  · obtain ⟨same,v0,inside,sh0,sh1⟩ := good
    have me : t.lo=m := by omega
    have mp : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
    have hd : (rootPoly z).derivative.eval (z i)≠0 := by
      intro he
      have dis := hf _ he
      rw [dist_self] at dis
      linarith
    have far (j : Fin m) : 1<‖(a:ℂ)-ζ j‖ := by
      have mem : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ]; simp
      simpa [hi,dist_eq_norm] using hf _ (isRoot_of_mem_roots mem)
    obtain ⟨hcent,_,hV⟩ := FiniteBeta.critical_data (by omega :2≤m+1) z i a hi hz
      (fun w hw => (hf w hw).le) ζ hζ U t.variance hU hUV
    let w : Configuration m := ⟨z,i,a,ha,hi,hd,ζ,hζ,hcent,far,hP.trans (by exact_mod_cast p1)⟩
    have hc' : ∑j, ‖z j-c‖^(17/10:ℝ)≤(m+1:ℕ) := by simpa only [dist_eq_norm] using hc.le
    have ext := (WideLog.marked_supports (by omega : 2≤m+1) z i a ha hi c hz hc' hd b.ah hb.2.1 inside).2
    simp only [Nat.add_sub_cancel] at ext
    have lg := physical_critical_log_sum z i hi ζ hζ hfar
    have js : w.meanLog≤(wideJ t b:ℝ) := by
      unfold wideJ
      push_cast
      apply le_trans _ (le_max_right _ _)
      rw [me]
      change _/(m:ℝ)≤_
      rw [div_le_iff₀ mp,add_mul,div_mul_cancel₀ _ mp.ne']
      linarith only [ext,lg,hlog]
    have cap := w.scatter_upper (by omega) hb.2.2.2.2.2 (logUpper_sound sh0 sh1) js
    let D := 2*b.sh*max 0 (logUpper b.sh+2*wideJ t b)
    have upper : ReciprocalLoss.scatter w.q ≤ (m:ℝ)*(D:ℝ) := by
      apply cap.trans
      unfold D
      push_cast
      gcongr
      exact le_max_right _ _
    let cell : Cell := ⟨⟨b.al,b.ah⟩,⟨b.rl,b.rh⟩,⟨b.sl,b.sh⟩,⟨0,1⟩⟩
    have mem : w.inCell cell := by
      simp only [Configuration.inCell,Cell.Contains,Interval.Contains,cell,Rat.cast_zero,Rat.cast_one]
      exact ⟨⟨hb.1,hb.2.1⟩,⟨hb.2.2.1,hb.2.2.2.1⟩,⟨hb.2.2.2.2.1,hb.2.2.2.2.2⟩,
        (show 0≤∏j,‖w.z j‖ by positivity),w.product_le⟩
    push_cast
    exact max_le (realFloor_sound (by omega) w cell mem hV js)
      (UniformBoxes.scatterFloor_sound (by omega) w b hb v0 hV upper)
  · push_cast
    linarith only [neg_abs_le ((mean (reciprocalFamily a ζ)).re),Complex.abs_re_le_norm (mean (reciprocalFamily a ζ)),hr]

end Borcea.FiniteExclusions.MiddleScatter
