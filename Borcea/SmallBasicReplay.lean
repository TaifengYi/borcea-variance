import Borcea.SmallSupportStage

namespace Borcea.LowDegreeCover.ScalarStage
open BorceaVariance FiniteExclusions FiniteCells SignedCoefficient

def basicRule (r : ℕ) : Prop := r=1 ∨ r=2 ∨ r=4 ∨ r=5 ∨ r=15 ∨ r=17
instance (r : ℕ) : Decidable (basicRule r) := by unfold basicRule; infer_instance

def basicTest (m rule N : ℕ) (b : Cell) (U V : ℚ) : Bool :=
  if rule=1 then decide (0≤b.box.al ∧ b.box.al^2>(m:ℚ)*U) || b.box.rejects V
  else if rule=2 then decide (b.box.ah^2+V<1 ∨ b.box.sh*(b.box.ah^2+V)<1)
  else if rule=4 ∨ rule=5 then b.box.rejects V
  else if rule=15 then b.box.radialRejects m
  else if rule=17 then rule17 m N b U V
  else false

/-- These rules use only the energy and variance certificates. -/
def basic {m : ℕ} (tbl : SmallTables (m+1)) (h : Hint) (b : Cell) : Bool :=
  let row := tbl.energy (h.code/4096%1024)
  let V := varianceBound m b.box row.cap
  decide (row.mass≤b.m.lo ∧ 0≤b.box.al) && basicTest m h.rule (h.code/32%128) b row.cap V

private theorem basicTest_sound {m : ℕ} (hm : 7≤m+1) (w : Configuration m) (hz : ∑j,w.z j=0)
    (low : 1≤w.energy) (b : Cell) (within : w.inCell b) {U V : ℚ}
    (hU : w.energy≤(U:ℝ)) (hV : secondMoment w.critical≤(V:ℝ)) (rule N : ℕ) :
    basicTest m rule N b U V=false := by
  have hm0 : 0<m := by omega
  have hb := Cell.box_contains within
  have hf := box_sound (feasible_of_critical_family hm0 w.a w.nonneg w.critical w.centered
    (fun j => (w.far j).le) hV) hb
  unfold basicTest
  split
  · rw [hf,Bool.or_false]
    apply decide_eq_false
    rintro ⟨al,tooLarge⟩
    have ha := pow_le_pow_left₀ (Rat.cast_nonneg.mpr al : 0≤(b.box.al:ℝ)) hb.1 2
    exact (ha.trans (w.mark_sq hz hU)).not_gt (by exact_mod_cast tooLarge)
  split
  · apply decide_eq_false
    obtain ⟨ra,rb⟩ := w.inverse_radius hm0 b within hV
    rintro (a|b)
    · exact ra.not_gt (by exact_mod_cast a)
    · exact rb.not_gt (by exact_mod_cast b)
  split
  · exact hf
  split
  · exact radial_box_sound hm0 w.a w.nonneg w.critical w.centered (fun j => (w.far j).le) _ hb
  split
  · exact rule17_sound hm w hz b within low hU hV N
  · rfl

theorem basic_sound {m : ℕ} (hm : 7≤m+1) (hn : m+1≤23) (tbl : SmallTables (m+1))
    (h : Hint) (b : Cell) (ok : basic tbl h b=true) : SmallCovered m b := by
  intro w hz hv low c hc within
  unfold basic at ok
  dsimp only at ok
  obtain ⟨guard,hit⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hmass,al⟩ := of_decide_eq_true guard
  let row := tbl.energy (h.code/4096%1024)
  have mass : (row.mass:ℝ)≤∏j,‖w.z j‖ := (Rat.cast_le.mpr hmass).trans within.2.2.2.1
  have mom := MomentCertificate.seventeenTenths_sharpBudget w.z c hz hc
  have cap := VarianceScan.ordinaryCap_sound (by omega : 5≤m+1) hn w.z hz hv
  have hU := (VarianceScan.slabCap_sound (by omega : 0<m+1) w.z mass mom cap).trans
    (Rat.cast_le.mpr row.valid)
  push_cast at hU
  have hV := w.varianceBound_sound (by omega) hz b within al hU
  exact Bool.noConfusion (hit.symm.trans (basicTest_sound hm w hz low b within hU hV _ _))

end Borcea.LowDegreeCover.ScalarStage
