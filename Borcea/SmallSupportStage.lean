import Borcea.SmallFiniteChecks

namespace Borcea.LowDegreeCover.Staged

open BorceaVariance FiniteCells FiniteExclusions

private def improve (m : ℕ) (b : Cell) (V R : ℚ) : ℚ :=
  improveRadial m b (improveGeometric b V R)

private def ordinary {m : ℕ} (tbl : SmallTables (m+1)) (ord : OrdinaryTable (m+1))
    (key : ℕ) (b : Cell) (V : ℚ) (id : ℕ) (R : ℚ) : Option ℚ :=
  let lo := improve m b V R
  match ordinaryTraceCap? ord id (tbl.powers (key/1024%4096)) tbl.logN b lo with
  | some v => some v
  | none => secondaryTrace? ord id (tbl.masses (key/4398046511104/4096)) tbl.logN b lo

/-- The variance and signed quadratic coefficient used by the panel proof. -/
structure Bounds where
  variance : ℚ
  curvature : ℚ
  deriving Repr

structure FullBounds extends Bounds where
  energy : ℚ
  logCap : ℚ
  realFloor : ℚ
  deriving Repr

def fullBounds? {m : ℕ} (tbl : SmallTables (m+1)) (ord : OrdinaryTable (m+1))
    (crit : CriticalBank) (h : Hint) (b : Cell) : Option FullBounds :=
  let row := tbl.energy (h.code/4096%1024)
  if row.mass ≤ b.m.lo ∧ 0 ≤ b.box.al ∧ 0 ≤ b.box.rl then
    (smallJensen? tbl.toDegreeTables (h.code/4194304%1048576) b row.cap).map fun J =>
      let V := varianceBound m b.box row.cap
      let key := h.code/4398046511104
      let st := supportPath m (ordinary tbl ord key b V) crit b V J (tbl.paths (key/4194304%1048576))
      let R := improve m b V st.R
      ⟨⟨V,phaseFloor b.box V R⟩,row.cap,st.J,R⟩
  else none

def bounds? {m : ℕ} (tbl : SmallTables (m+1)) (ord : OrdinaryTable (m+1))
    (crit : CriticalBank) (h : Hint) (b : Cell) : Option Bounds :=
  (fullBounds? tbl ord crit h b).map FullBounds.toBounds

def support {m : ℕ} (tbl : SmallTables (m+1)) (ord : OrdinaryTable (m+1))
    (crit : CriticalBank) (h : Hint) (b : Cell) (V H : ℚ) : Bool :=
  match bounds? tbl ord crit h b with
  | some v => decide (v.variance ≤ V ∧ H ≤ v.curvature)
  | none => false

theorem fullBounds_sound {m : ℕ} (hm : 4≤m) (hn : m+1≤23) (tbl : SmallTables (m+1))
    (ord : OrdinaryTable (m+1)) (crit : CriticalBank) (h : Hint) (b : Cell) {v : FullBounds}
    (ok : fullBounds? tbl ord crit h b=some v) (w : Configuration m)
    (hz : ∑j,w.z j=0) (hv : variance (17/10) w.z<1) (low : 1≤w.energy)
    (center : ℂ) (hc : ∑j,‖w.z j-center‖^(17/10:ℝ)≤(m+1:ℕ)) (hw : w.inCell b) :
    secondMoment w.critical ≤ (v.variance:ℝ) ∧
      (v.curvature:ℝ) ≤ 2*w.a*(mean w.q).re-w.a^2*secondMoment w.q ∧
      w.energy ≤ (v.energy:ℝ) ∧ w.meanLog ≤ (v.logCap:ℝ) ∧ (v.realFloor:ℝ)≤(mean w.q).re := by
  let row := tbl.energy (h.code/4096%1024)
  let V₀ := varianceBound m b.box row.cap
  let key := h.code/4398046511104
  by_cases dom : row.mass ≤ b.m.lo ∧ 0 ≤ b.box.al ∧ 0 ≤ b.box.rl
  · obtain ⟨hMass,ha,hr⟩ := dom
    have mass : (row.mass:ℝ) ≤ ∏ j,‖w.z j‖ := (Rat.cast_le.mpr hMass).trans hw.2.2.2.1
    have mom := MomentCertificate.seventeenTenths_sharpBudget w.z center hz hc
    have cap := VarianceScan.ordinaryCap_sound (by omega : 5≤m+1) hn w.z hz hv
    have hU := (VarianceScan.slabCap_sound (by omega : 0<m+1) w.z mass mom cap).trans
      (Rat.cast_le.mpr row.valid)
    push_cast at hU
    have hV : secondMoment w.critical ≤ (V₀:ℝ) := w.varianceBound_sound (by omega) hz b hw ha hU
    cases hj : smallJensen? tbl.toDegreeTables (h.code/4194304%1048576) b row.cap with
    | none =>
      dsimp only [row] at hj hMass
      simp [fullBounds?,hMass,ha,hr,hj] at ok
    | some J =>
      have jensen := smallJensen_sound (by omega) tbl.toDegreeTables _ w hz b hw hU hj
      have lg := tbl.toDegreeTables.logN_sound (by omega : 0<m+1)
      push_cast at lg
      have imp (R : ℚ) (hr' : (R:ℝ)≤(mean w.q).re) : (improve m b V₀ R:ℝ)≤(mean w.q).re :=
        improveRadial_sound (by omega) w b hw (improveGeometric_sound (by omega) w b hw hV hr')
      have phys (id : ℕ) (R j : ℚ) (hr' : (R:ℝ)≤(mean w.q).re)
          (hit : ordinary tbl ord key b V₀ id R=some j) : w.meanLog≤(j:ℝ) := by
        dsimp only [ordinary] at hit
        split at hit
        · rename_i v hv'
          cases hit
          exact ordinaryTraceCap_sound hm hn ord id _ tbl.logN w hz center hc b hw (imp _ hr') lg hv'
        · exact secondaryTrace_sound hm hn ord id _ tbl.logN w hz center hc b hw (imp _ hr') lg hit
      have state := supportPath_sound (by omega : 0<m) (by omega : m≤299)
        (ordinary tbl ord key b V₀) crit w hz center hc b hw low phys hV jensen
        (tbl.paths (key/4194304%1048576))
      have hH := phaseFloor_sound (by omega) w b hw hV (imp _ state.2) ha hr
      have guardOk : (tbl.energy (h.code/4096%1024)).mass ≤ b.m.lo ∧ 0 ≤ b.box.al ∧ 0 ≤ b.box.rl :=
        ⟨hMass,ha,hr⟩
      dsimp only [row] at hj
      simp [fullBounds?,guardOk,hj] at ok
      subst v
      exact ⟨hV,hH,hU,state.1,imp _ state.2⟩
  · have bad : ¬((tbl.energy (h.code/4096%1024)).mass ≤ b.m.lo ∧ 0 ≤ b.box.al ∧ 0 ≤ b.box.rl) := dom
    simp [fullBounds?,bad] at ok

theorem support_sound {m : ℕ} (hm : 4≤m) (hn : m+1≤23) (tbl : SmallTables (m+1))
    (ord : OrdinaryTable (m+1)) (crit : CriticalBank) (h : Hint) (b : Cell) (V H : ℚ)
    (ok : support tbl ord crit h b V H = true) (w : Configuration m)
    (hz : ∑j,w.z j=0) (hv : variance (17/10) w.z<1) (low : 1≤w.energy)
    (center : ℂ) (hc : ∑j,‖w.z j-center‖^(17/10:ℝ)≤(m+1:ℕ)) (hw : w.inCell b) :
    secondMoment w.critical ≤ (V:ℝ) ∧
      (H:ℝ) ≤ 2*w.a*(mean w.q).re-w.a^2*secondMoment w.q := by
  cases eq : fullBounds? tbl ord crit h b with
  | none => simp [support,bounds?,eq] at ok
  | some v =>
    have phys := fullBounds_sound hm hn tbl ord crit h b eq w hz hv low center hc hw
    simp [support,bounds?,eq] at ok
    exact ⟨phys.1.trans (Rat.cast_le.mpr ok.1),(Rat.cast_le.mpr ok.2).trans phys.2.1⟩

end Borcea.LowDegreeCover.Staged
