import Borcea.LowDegreeGeneralInputs
import Borcea.SmallSupportTables
import Borcea.LowDegreeSignedLeaf
import Borcea.LowDegreeSupportPath
import Borcea.LowDegreeTraceInputs
import Borcea.LowDegreeMarkedCell
import Borcea.LowDegreeStableGeometry
import Borcea.LowDegreeNormalization
import Borcea.SmallGeometricFloor
import Borcea.SmallQuadrature
import Borcea.LowDegreeSecondaryTrace

namespace Borcea.LowDegreeCover
open BorceaVariance FiniteCells FiniteExclusions

def smallMark (m : ℕ) (b : Cell) (u : ℚ) : Bool :=
  markedMassOK m b u && decide (0≤b.m.lo ∧ productPowerCap m u < b.m.lo^11)

def smallJensen? {m : ℕ} (tbl : DegreeTables (m+1)) (id : ℕ) (b : Cell) (U : ℚ) : Option ℚ :=
  let Y := ((m:ℚ)+1)/m*(U+b.a.hi^2)
  let row := tbl.logs id
  if 0<Y ∧ Y≤row.x then some (row.cap/2-tbl.logN/m) else none

theorem smallJensen_sound {m : ℕ} (hm : 0<m) (tbl : DegreeTables (m+1)) (id : ℕ)
    (w : Configuration m) (hz : ∑ j,w.z j=0) (b : Cell) (hw : w.inCell b)
    {U J : ℚ} (hU : w.energy≤(U:ℝ)) (h : smallJensen? tbl id b U=some J) :
    w.meanLog≤(J:ℝ) := by
  dsimp only [smallJensen?] at h
  split at h
  · rename_i cond
    obtain ⟨hp,hy⟩ := cond
    cases h
    have p := Rat.cast_pos (K:=ℝ) |>.mpr hp
    have lg := Support.logUpper_sound (tbl.logs id).valid p (Rat.cast_le.mpr hy)
    push_cast at p lg
    have base := w.meanLog_jensen hm hz hU hw.1.2 p
    have hn := tbl.logN_sound (by omega : 0<m+1)
    push_cast at hn ⊢
    linarith only [lg,base,div_le_div_of_nonneg_right hn (Nat.cast_nonneg (α:=ℝ) m)]
  · contradiction

def smallChecks {m : ℕ} (tbl : SmallTables (m+1)) (ord : OrdinaryTable (m+1))
    (crit : CriticalBank) (extra : ℕ → Cell → ℚ → ℚ → Bool) (endpoint : Cell → ℚ) (h : Hint) (b : Cell) : Bool :=
  let code := h.rule
  let N := (h.code / 32) % 128
  let energy := tbl.energy ((h.code / 4096) % 1024)
  let extraIndex := h.code / 4398046511104
  if code=22 then smallMark m b (tbl.masses extraIndex) else
    let U := energy.cap
    let V := varianceBound m b.box U
    if energy.mass≤b.m.lo ∧ 0≤b.a.lo then
      if code=17 then extra N b U V else
        match smallJensen? tbl.toDegreeTables ((h.code / 4194304) % 1048576) b U with
        | none => false
        | some J =>
          let logS := (tbl.logs (extraIndex%1024)).cap
          let pow := tbl.powers (extraIndex/1024%4096)
          let path := tbl.paths (extraIndex/4194304%1048576)
          let post := extraIndex/4398046511104
          let f := tbl.factors (post%4096)
          let sec := tbl.masses (post/4096)
          let improve := fun R => improveRadial m b (improveGeometric b V R)
          let next := fun id R => match ordinaryTraceCap? ord id pow tbl.logN b (improve R) with
            | some v => some v
            | none => secondaryTrace? ord id sec tbl.logN b (improve R)
          let st := supportPath m next crit b V J path
          let R := improve st.R
          if code=14 then
            decide (0≤b.box.al ∧ 0≤b.box.rl) &&
            smallQuadrature m N b V (phaseFloor b.box V R) f (endpoint b)
          else signedLeaf m b code N U V st.J logS R
    else false

def SmallCovered (m : ℕ) (b : Cell) := ∀ w : Configuration m, (∑ j,w.z j=0) →
    variance (17/10) w.z<1 → 1≤w.energy →
    ∀ c : ℂ, (∑ j,‖w.z j-c‖^(17/10:ℝ)≤(m+1:ℕ)) → w.inCell b → False

theorem SmallCovered.join {m : ℕ} (b : Cell) (axis : Axis)
    (l : SmallCovered m (b.halve Interval.left axis))
    (r : SmallCovered m (b.halve Interval.right axis)) : SmallCovered m b := by
  intro w hz hv hf c hc hw
  rcases Cell.cover hw axis with hl | hr
  · exact l w hz hv hf c hc hl
  · exact r w hz hv hf c hc hr

theorem SmallCovered.checkedJoin {m : ℕ} (b : Cell) (axis : Axis) {l r : Cell}
    (hl : SmallCovered m l) (hr : SmallCovered m r)
    (el : b.halve Interval.left axis=l) (er : b.halve Interval.right axis=r) : SmallCovered m b :=
  SmallCovered.join b axis (el.symm ▸ hl) (er.symm ▸ hr)

theorem SmallCovered.of_checks {m : ℕ} (hm : 4≤m) (hn : m+1≤23)
    (tbl : SmallTables (m+1)) (ord : OrdinaryTable (m+1)) (crit : CriticalBank)
    (extra : ℕ → Cell → ℚ → ℚ → Bool)
    (safe : ∀ (w : Configuration m), (∑ j,w.z j=0) → ∀ b, w.inCell b → 1≤w.energy →
      ∀ {U V : ℚ}, w.energy≤(U:ℝ) → secondMoment w.critical≤(V:ℝ) → ∀ k, extra k b U V=false)
    (endpoint : Cell → ℚ)
    (ep : ∀ (w : Configuration m) (b : Cell), w.inCell b → (∑j,w.z j=0) →
      ∀ c : ℂ, (∑j,‖w.z j-c‖^(17/10:ℝ)≤(m+1:ℕ)) → ∀ I : ℚ,
      (∫t in (0:ℝ)..1,t*directMajorant w.q w.a t)≤(I:ℝ) →
      1≤(endpoint b:ℝ)+(b.box.ah:ℝ)^2*(I:ℝ))
    (tree : Tree) (b : Cell) (ok : checks (smallChecks tbl ord crit extra endpoint) tree b=true) :
    SmallCovered m b := by
  intro w hz hv hfloor c hc hw
  apply excludes _ tree ok hw
  intro h box pass within
  dsimp only [smallChecks] at pass
  split at pass
  · obtain ⟨mass,rest⟩ := Bool.and_eq_true_iff.mp pass
    obtain ⟨low,bad⟩ := of_decide_eq_true rest
    exact w.markedReject_sound (by omega) hz c hc box within _ mass low bad
  · split at pass
    · rename_i cond
      obtain ⟨hmass,ha⟩ := cond
      let row := tbl.energy (h.code/4096%1024)
      have hmass' : (row.mass:ℝ) ≤ ∏ j,‖w.z j‖ := (Rat.cast_le.mpr hmass).trans within.2.2.2.1
      have mom := MomentCertificate.seventeenTenths_sharpBudget w.z c hz hc
      have caps := VarianceScan.ordinaryCap_sound (by omega : 5≤m+1) hn w.z hz hv
      have slab := VarianceScan.slabCap_sound (by omega : 0<m+1) w.z hmass' mom caps
      have hU := slab.trans (Rat.cast_le.mpr row.valid)
      push_cast at hU
      have hV := w.varianceBound_sound (by omega) hz box within ha hU
      split at pass
      · exact Bool.noConfusion (pass.symm.trans (safe w hz box within hfloor hU hV _))
      · split at pass
        · contradiction
        · rename_i J hJ
          have jensen := smallJensen_sound (by omega) tbl.toDegreeTables _ w hz box within hU hJ
          have hlog := tbl.toDegreeTables.logN_sound (by omega : 0<m+1)
          push_cast at hlog
          let key := h.code/4398046511104
          let pow := tbl.powers (key/1024%4096)
          let sec := tbl.masses ((key/4398046511104)/4096)
          let V := varianceBound m box.box row.cap
          let improve := fun R => improveRadial m box (improveGeometric box V R)
          have improveOk (R : ℚ) (hr : (R:ℝ)≤(mean w.q).re) : (improve R:ℝ)≤(mean w.q).re :=
            improveRadial_sound (by omega) w box within (improveGeometric_sound (by omega) w box within hV hr)
          let next := fun id R => match ordinaryTraceCap? ord id pow tbl.logN box (improve R) with
            | some v => some v
            | none => secondaryTrace? ord id sec tbl.logN box (improve R)
          have nextOk (id : ℕ) (R j : ℚ) (hr : (R:ℝ)≤(mean w.q).re) (hit : next id R=some j) :
              w.meanLog≤(j:ℝ) := by
            dsimp only [next] at hit
            split at hit
            · rename_i q hq
              cases hit
              exact ordinaryTraceCap_sound hm hn ord id pow tbl.logN w hz c hc box within (improveOk _ hr) hlog hq
            · exact secondaryTrace_sound hm hn ord id sec tbl.logN w hz c hc box within (improveOk _ hr) hlog hit
          have state := supportPath_sound (by omega : 0<m) (by omega : m≤299)
            next crit w hz c hc box within hfloor nextOk hV jensen (tbl.paths (key/4194304%1048576))
          have realBound := improveOk _ state.2
          split at pass
          · have both := Bool.and_eq_true_iff.mp pass
            obtain ⟨al,rl⟩ := of_decide_eq_true both.1
            have H := phaseFloor_sound (by omega) w box within hV realBound al rl
            exact Bool.noConfusion (both.2.symm.trans (smallQuadrature_sound (by omega) w hz c hc
              box within hfloor hV H _ _ _ (ep w box within hz c hc)))
          · exact Bool.noConfusion (pass.symm.trans
              (signedLeaf_sound (by omega) w box _ _ within (w.mark_sq hz hU) hV state.1 realBound))
    · contradiction

theorem SmallCovered.degreeBound {m : ℕ} (hm : 2≤m) (hn : m+1≤350) (cover : SmallCovered m inner)
    {p : ℝ} (hp : 17/10≤p) : DegreeBound (m+1) p := by
  apply degreeBound_of_inner_energy hm hn _ hp
  rintro w hz hv hfloor ⟨c,hc⟩ hw
  exact cover w hz hv hfloor c hc hw

end Borcea.LowDegreeCover
