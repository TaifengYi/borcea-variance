import Borcea.LowDegreeScalarChecker
import Borcea.LowDegreeEnergy
import Borcea.LowDegreeWitnesses
import Borcea.LowDegreeJensen
import Borcea.OrdinaryDegree5Physical

namespace Borcea.LowDegreeCover

open BorceaVariance FiniteCells FiniteExclusions

def energyId (h : Hint) := h.code/32%128
def sLogId (h : Hint) := h.code/4096%128
def sourceId (h : Hint) := h.code/524288

def logCap? (tbl : ScalarTables) (h : Hint) (b : Cell) (U : ℚ) : Option ℚ :=
  let key := sourceId h
  let Y := 5/4*(U+b.a.hi^2)
  if key%2=0 then
    let row := tbl.logs (key/2)
    if 0<Y ∧ Y≤row.x then some (row.cap/2-logFiveLower/4) else none
  else
    let row := tbl.powers (key/2%256)
    (Degree5Local.ordinary (key/512)).bind fun p =>
      if p.mark.lo≤b.a.lo ∧ b.a.hi≤p.mark.hi ∧ 0≤row.x ∧ row.x≤b.a.lo ∧ 0≤p.L then
        some (p.C+p.c*b.a.hi/4+p.k*b.r.hi/2+p.L*(5-row.lower)/4-logFiveLower/4)
      else none

theorem logCap_sound (tbl : ScalarTables) (h : Hint) (b : Cell) (w : Configuration 4)
    (hz : ∑j,w.z j=0) (c : ℂ) (hc : ∑j,‖w.z j-c‖^(17/10:ℝ)≤5)
    (hw : w.inCell b) (U J : ℚ) (hu : (∑ j, ‖w.z j‖^2)/5 ≤ U)
    (hit : logCap? tbl h b U = some J) : w.meanLog ≤ J := by
  dsimp only [logCap?] at hit
  split at hit
  · split at hit
    · rename_i ok
      obtain ⟨hpos,harg⟩ := ok
      cases hit
      have hu' : (∑ j, ‖w.z j‖^2)/((↑(4:ℕ):ℝ)+1) ≤ (U:ℝ) := by norm_num; exact hu
      have hy0 := (Rat.cast_lt (K:=ℝ)).mpr hpos
      push_cast at hy0
      have hjen := w.meanLog_jensen (by decide) hz hu' hw.1.2 (by
        norm_num only [Nat.cast_ofNat,show (4:ℝ)+1=5 by norm_num]
        exact hy0)
      have hy := Support.logUpper_sound (tbl.logs (sourceId h/2)).valid
        (x:=((5/4:ℚ)*(U+b.a.hi^2):ℚ)) (by exact_mod_cast hpos) (by exact_mod_cast harg)
      norm_num only [Nat.cast_ofNat,show (4:ℝ)+1=5 by norm_num] at hjen
      push_cast at hy ⊢
      linarith only [hjen,hy,logFiveLower_sound]
    · contradiction
  · rw [Option.bind_eq_some_iff] at hit
    obtain ⟨p,hp,hit⟩ := hit
    split at hit
    · rename_i ok
      obtain ⟨hlo,hhi,hx,hbound,hL⟩ := ok
      cases hit
      have hs := Degree5Local.meanLog_ordinary hp w hz c hc b hw hlo hhi (hx.trans hbound)
      have hpow := (tbl.powers (sourceId h/2%256)).sound hx hbound
      have hterm := mul_le_mul_of_nonneg_left (sub_le_sub_left hpow (5:ℝ)) (Rat.cast_nonneg.mpr hL)
      push_cast
      linarith only [hs,hterm,logFiveLower_sound]
    · contradiction

def scalarChecks (tbl : ScalarTables) (h : Hint) (b : Cell) : Bool :=
  let row := tbl.energy (energyId h)
  let U := row.cap
  let V := varianceBound 4 b.box U
  if row.mass≤b.m.lo ∧ 0≤b.a.lo then
    match logCap? tbl h b U with
    | none => false
    | some J =>
      scalarLeaf 4 b h.rule U V J (tbl.logs (sLogId h)).cap
  else false

theorem scalarChecks_sound (tbl : ScalarTables) (w : Configuration 4) (hz : ∑j,w.z j=0)
    (hv : variance (17/10) w.z<1) (c : ℂ) (hc : ∑j,‖w.z j-c‖^(17/10:ℝ)≤5)
    {h : Hint} {b : Cell} (hw : w.inCell b) : scalarChecks tbl h b = false := by
  dsimp only [scalarChecks]
  split
  · rename_i ok
    obtain ⟨hm,ha⟩ := ok
    let row := tbl.energy (energyId h)
    have hU0 := VarianceScan.ordinaryCap_sound (n:=5) (by decide) (by decide) w.z hz hv
    have hmass : (row.mass:ℝ) ≤ ∏j,‖w.z j‖ := (Rat.cast_le.mpr hm).trans hw.2.2.2.1
    have hmom := MomentCertificate.seventeenTenths_sharpBudget w.z c hz hc
    have hs := VarianceScan.slabCap_sound (by decide : 0<5) w.z hmass hmom hU0
    have hU : (∑j,‖w.z j‖^2)/5 ≤ (row.cap:ℝ) := hs.trans (Rat.cast_le.mpr row.valid)
    have hU' : (∑j,‖w.z j‖^2)/((↑(4:ℕ):ℝ)+1) ≤ (row.cap:ℝ) := by norm_num; exact hU
    split
    · rfl
    · rename_i J hJ
      apply scalarLeaf_sound (by decide) w b h.rule hw
      · exact w.mark_sq hz hU'
      · exact w.varianceBound_sound (by decide) hz b hw ha hU'
      · exact logCap_sound tbl h b w hz c hc hw row.cap J hU hJ
  · rfl

def Covered (b : Cell) :=
  ∀ w : Configuration 4, (∑j,w.z j=0) → variance (17/10) w.z<1 →
  ∀ c : ℂ, (∑j,‖w.z j-c‖^(17/10:ℝ)≤5) → w.inCell b → False

theorem Covered.of_checks (tbl : ScalarTables) (tree : Tree) (b : Cell)
    (ok : checks (scalarChecks tbl) tree b = true) : Covered b := by
  intro w hz hv c hc hw
  apply excludes _ tree ok hw
  intro h box hp hx
  exact Bool.noConfusion (hp.symm.trans (scalarChecks_sound tbl w hz hv c hc hx))

theorem Covered.join (b : Cell) (axis : Axis) (l : Covered (b.halve Interval.left axis))
    (r : Covered (b.halve Interval.right axis)) : Covered b := by
  intro w hz hv c hc hw
  rcases Cell.cover hw axis with hl | hr
  · exact l w hz hv c hc hl
  · exact r w hz hv c hc hr

end Borcea.LowDegreeCover
