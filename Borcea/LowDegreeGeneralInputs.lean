import Borcea.LowDegreeGeneralTables
import Borcea.LowDegreeScalarExtended
import Borcea.LowDegreeEnergy
import Borcea.LowDegreeJensen
import Borcea.OrdinaryTablePhysical

namespace Borcea.LowDegreeCover
open BorceaVariance FiniteCells FiniteExclusions

def panelId (h : Hint) := h.code/32%128
def degreeEnergyId (h : Hint) := h.code/4096%1024
def degreeSLogId (h : Hint) := h.code/4194304%1024
def degreeSourceId (h : Hint) := h.code/4294967296

def ordinaryLogCap? {m : ℕ} (tbl : DegreeTables (m+1)) (T : OrdinaryTable (m+1))
    (h : Hint) (b : Cell) (U : ℚ) : Option ℚ :=
  let key := degreeSourceId h
  let Y := ((m:ℚ)+1)/m*(U+b.a.hi^2)
  if key%2=0 then
    let row := tbl.logs (key/2)
    if 0<Y ∧ Y≤row.x then some (row.cap/2-tbl.logN/m) else none
  else
    let row := tbl.powers (key/2%1024)
    (T.lookup (key/2048)).bind fun p =>
      if p.mark.lo≤b.a.lo ∧ b.a.hi≤p.mark.hi ∧ 0≤row.x ∧ row.x≤b.a.lo ∧ p.ell=0 then
        some (p.C+p.c*b.a.hi/m+p.k*b.r.hi/2+p.L*((m:ℚ)+1-row.lower)/m-tbl.logN/m)
      else none

theorem ordinaryLogCap_sound {m : ℕ} (hm : 4≤m) (hn : m+1≤23)
    (tbl : DegreeTables (m+1)) (T : OrdinaryTable (m+1)) (h : Hint) (b : Cell) (w : Configuration m)
    (hz : ∑j,w.z j=0) (c : ℂ) (hc : ∑j,‖w.z j-c‖^(17/10:ℝ)≤(m+1:ℕ))
    (hw : w.inCell b) (U J : ℚ) (hu : (∑ j, ‖w.z j‖^2)/((m:ℝ)+1) ≤ U)
    (hit : ordinaryLogCap? tbl T h b U = some J) : w.meanLog ≤ J := by
  have hnlog := tbl.logN_sound (by omega : 0<m+1)
  push_cast at hnlog
  have hm0 : 0<m := by omega
  have hln := div_le_div_of_nonneg_right hnlog (Nat.cast_nonneg m : 0≤(m:ℝ))
  dsimp only [ordinaryLogCap?] at hit
  split at hit
  · split at hit
    · rename_i ok
      obtain ⟨hpos,harg⟩ := ok
      cases hit
      have hpos' := (Rat.cast_lt (K:=ℝ)).mpr hpos
      push_cast at hpos'
      have hjen := w.meanLog_jensen hm0 hz hu hw.1.2 hpos'
      have hy := Support.logUpper_sound (tbl.logs (degreeSourceId h/2)).valid
        (x:=(((m:ℚ)+1)/(m:ℚ)*(U+b.a.hi^2):ℚ)) (Rat.cast_pos.mpr hpos)
        ((Rat.cast_le (K:=ℝ)).mpr harg)
      push_cast at hy ⊢
      linarith only [hy,hln,hjen]
    · contradiction
  · rw [Option.bind_eq_some_iff] at hit
    obtain ⟨p,hp,hit⟩ := hit
    split at hit
    · rename_i ok
      obtain ⟨hlo,hhi,hx,hbound,hzero⟩ := ok
      cases hit
      have powb := (tbl.powers (degreeSourceId h/2%1024)).sound hx hbound
      have power := powb.trans (Real.rpow_le_rpow (Rat.cast_nonneg.mpr (hx.trans hbound)) hw.1.1 (by norm_num))
      have hs := T.meanLog hm hn hp w hz c hc b hw hlo hhi power (β:=(mean w.q).re) le_rfl (W:=0) (Or.inl hzero)
      push_cast
      simp only [mul_zero,add_zero] at hs
      linarith only [hs,hln]
    · contradiction

def degreeChecks {m : ℕ} (tbl : DegreeTables (m+1)) (T : OrdinaryTable (m+1))
    (h : Hint) (b : Cell) : Bool :=
  let row := tbl.energy (degreeEnergyId h)
  let U := row.cap
  let V := varianceBound m b.box U
  if row.mass≤b.m.lo ∧ 0≤b.a.lo then
    match ordinaryLogCap? tbl T h b U with
    | none => false
    | some J => extendedLeaf m b h.rule (panelId h) U V J (tbl.logs (degreeSLogId h)).cap
  else false

def DegreeCovered (m : ℕ) (b : Cell) :=
  ∀ w : Configuration m, (∑j,w.z j=0) → variance (17/10) w.z<1 →
  ∀ c : ℂ, (∑j,‖w.z j-c‖^(17/10:ℝ)≤(m+1:ℕ)) → w.inCell b → False

theorem degreeChecks_sound {m : ℕ} (hm : 4≤m) (hn : m+1≤23)
    (tbl : DegreeTables (m+1)) (T : OrdinaryTable (m+1)) (w : Configuration m) (hz : ∑j,w.z j=0)
    (hv : variance (17/10) w.z<1) (c : ℂ) (hc : ∑j,‖w.z j-c‖^(17/10:ℝ)≤(m+1:ℕ))
    {h : Hint} {b : Cell} (hw : w.inCell b) : degreeChecks tbl T h b = false := by
  dsimp only [degreeChecks]
  split
  · rename_i ok
    obtain ⟨hmass,ha⟩ := ok
    let row := tbl.energy (degreeEnergyId h)
    have hU0 := VarianceScan.ordinaryCap_sound (by omega : 5≤m+1) hn w.z hz hv
    have hmass' : (row.mass:ℝ) ≤ ∏j,‖w.z j‖ := (Rat.cast_le.mpr hmass).trans hw.2.2.2.1
    have mom := MomentCertificate.seventeenTenths_sharpBudget w.z c hz hc
    have hs := VarianceScan.slabCap_sound (by omega : 0<m+1) w.z hmass' mom hU0
    have hu := hs.trans (Rat.cast_le.mpr row.valid)
    push_cast at hu
    split
    · rfl
    · rename_i J hJ
      apply extendedLeaf_sound (by omega) w b h.rule (panelId h) hw
      · exact w.mark_sq hz hu
      · exact w.varianceBound_sound (by omega) hz b hw ha hu
      · exact ordinaryLogCap_sound hm hn tbl T h b w hz c hc hw row.cap J hu hJ
  · rfl

theorem DegreeCovered.of_checks {m : ℕ} (hm : 4≤m) (hn : m+1≤23)
    (tbl : DegreeTables (m+1)) (T : OrdinaryTable (m+1)) (tree : Tree) (b : Cell)
    (ok : checks (degreeChecks tbl T) tree b = true) : DegreeCovered m b := by
  intro w hz hv c hc hw
  apply excludes _ tree ok hw
  intro h box hp hx
  exact Bool.noConfusion (hp.symm.trans (degreeChecks_sound hm hn tbl T w hz hv c hc hx))

theorem DegreeCovered.join {m : ℕ} (b : Cell) (axis : Axis) (l : DegreeCovered m (b.halve Interval.left axis))
    (r : DegreeCovered m (b.halve Interval.right axis)) : DegreeCovered m b := by
  intro w hz hv c hc hw
  rcases Cell.cover hw axis with hl | hr
  · exact l w hz hv c hc hl
  · exact r w hz hv c hc hr

end Borcea.LowDegreeCover
