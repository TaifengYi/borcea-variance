import Borcea.LowDegreeCriticalRow
import Borcea.LowDegreeCriticalBudget
import Borcea.LowDegreeCoefficientBounds

namespace Borcea.LowDegreeCover
open BorceaVariance FiniteCells FiniteExclusions CriticalRayCertificate

abbrev CriticalBank := ℕ → Option {v : Witness // v.valid=true}

/-- The ordinary and critical bounds refined in the native two-moment loop. -/
structure SupportState where
  J : ℚ
  R : ℚ
  deriving Repr

def startSupport (b : Cell) (V J : ℚ) : SupportState := ⟨J,realFloor b.box V J⟩

def criticalFloor? (m : ℕ) (bank : CriticalBank) (id : ℕ) (b : Cell) (J : ℚ) : Option ℚ :=
  (bank id).bind fun v =>
    let r := v.val.row
    let secondary := decide (exponent r=41/25)
    if exponent r=(if secondary then 41/25 else 11/7) ∧ r.A≤b.a.lo ∧ b.a.hi≤r.B ∧ r.B≤4 then
      some (r.cellFloor b (criticalBudget m secondary) J)
    else none

/-- Even tokens call an ordinary support row. Odd tokens call a critical row. -/
def supportStep (m : ℕ) (ordinary : ℕ → ℚ → Option ℚ) (critical : CriticalBank)
    (b : Cell) (V : ℚ) (state : SupportState) (token : ℕ) : SupportState :=
  if token%2=0 then
    match ordinary (token/2) state.R with
    | none => state
    | some cap =>
      let J := min state.J cap
      ⟨J,max state.R (realFloor b.box V J)⟩
  else
    match criticalFloor? m critical (token/2) b state.J with
    | none => state
    | some R => ⟨state.J,max state.R R⟩

def supportPath (m : ℕ) (ordinary : ℕ → ℚ → Option ℚ) (critical : CriticalBank)
    (b : Cell) (V J : ℚ) (tokens : List ℕ) : SupportState :=
  tokens.foldl (supportStep m ordinary critical b V) (startSupport b V J)

theorem criticalFloor_sound {m : ℕ} (hm : 0<m) (hM : m≤299) (bank : CriticalBank) (id : ℕ)
    (w : Configuration m) (hz : ∑ j,w.z j=0) (c : ℂ)
    (hc : ∑ j,‖w.z j-c‖^(17/10:ℝ)≤(m+1:ℕ)) (b : Cell) (hw : w.inCell b)
    (hU : 1≤(∑ j,‖w.z j‖^2)/((m:ℝ)+1)) {J R : ℚ} (hJ : w.meanLog≤J)
    (h : criticalFloor? m bank id b J=some R) : (R:ℝ)≤(mean w.q).re := by
  unfold criticalFloor? at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨v,_,h⟩ := h
  let sec := decide (exponent v.val.row=41/25)
  by_cases ok : exponent v.val.row=(if sec then 41/25 else 11/7) ∧
      v.val.row.A≤b.a.lo ∧ b.a.hi≤v.val.row.B ∧ v.val.row.B≤4
  · change (if _ then some (v.val.row.cellFloor b (criticalBudget m sec) J) else none)=some R at h
    rw [if_pos ok,Option.some.injEq] at h
    obtain ⟨ht,hal,hah,hR⟩ := ok
    subst R
    exact v.val.cellFloor_sound v.property hm hM w hz c hc b hw ht hal hah hR
      (criticalBudget_sound hm hU _) hJ
  · change (if _ then some (v.val.row.cellFloor b (criticalBudget m sec) J) else none)=some R at h
    rw [if_neg ok] at h
    contradiction

theorem supportPath_sound {m : ℕ} (hm : 0<m) (hM : m≤299)
    (ordinary : ℕ → ℚ → Option ℚ) (critical : CriticalBank) (w : Configuration m)
    (hz : ∑ j,w.z j=0) (c : ℂ) (hc : ∑ j,‖w.z j-c‖^(17/10:ℝ)≤(m+1:ℕ))
    (b : Cell) (hw : w.inCell b) (hU : 1≤(∑ j,‖w.z j‖^2)/((m:ℝ)+1))
    (ord : ∀ id (R J : ℚ), (R:ℝ)≤(mean w.q).re → ordinary id R=some J → w.meanLog≤J)
    {V J : ℚ} (hV : secondMoment w.critical≤V) (hJ : w.meanLog≤J) (tokens : List ℕ) :
    let st := supportPath m ordinary critical b V J tokens
    w.meanLog≤st.J ∧ (st.R:ℝ)≤(mean w.q).re := by
  let Valid (s : SupportState) := w.meanLog≤s.J ∧ (s.R:ℝ)≤(mean w.q).re
  have one (state : SupportState) (token : ℕ) (hv : Valid state) :
      Valid (supportStep m ordinary critical b V state token) := by
    unfold supportStep
    split
    · split
      · exact hv
      · rename_i cap hcap
        have hj : w.meanLog≤((min state.J cap:ℚ):ℝ) := by
          rw [Rat.cast_min]; exact le_min hv.1 (ord _ _ _ hv.2 hcap)
        exact ⟨hj,by
          dsimp only
          rw [Rat.cast_max]
          exact max_le hv.2 (realFloor_sound hm w b hw hV hj)⟩
    · split
      · exact hv
      · rename_i R hR
        exact ⟨hv.1,by
          dsimp only
          rw [Rat.cast_max]
          exact max_le hv.2 (criticalFloor_sound hm hM critical _ w hz c hc b hw hU hv.1 hR)⟩
  have fold (xs : List ℕ) (s : SupportState) (hs : Valid s) :
      Valid (xs.foldl (supportStep m ordinary critical b V) s) := by
    induction xs generalizing s with
    | nil => exact hs
    | cons h t ih => exact ih _ (one s h hs)
  exact fold tokens _ ⟨hJ,realFloor_sound hm w b hw hV hJ⟩

end Borcea.LowDegreeCover
