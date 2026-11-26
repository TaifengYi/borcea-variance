import Borcea.SmallSupportStage
import Borcea.SmallRootCheck

namespace Borcea.LowDegreeCover.ScalarStage
open BorceaVariance FiniteExclusions FiniteCells SignedCoefficient

structure Witness where
  hint : Hint
  V : ℚ
  H : ℚ
  R : ℚ
  D : ℚ
  phaseError : ℚ

def signedScore (m : ℕ) (b : Box) (M D e : ℚ) : ℚ :=
  let v := b.sh-b.rl^2
  M*b.rh*upperRoot b.sh^m+D^(m+1)+b.ah^2*m/2*v*error m b D e+
    b.ah*b.rh*tail m b D-b.al^2*kernel m b*quadraticLower m b

def tests (m : ℕ) (b : Cell) (u : Staged.FullBounds) (v : Witness) : Bool :=
  if v.hint.rule=7 ∨ v.hint.rule=8 then decide (v.R≤u.realFloor ∧ b.box.rh<v.R) else
    decide (u.variance≤v.V ∧ v.H≤u.curvature ∧ 0≤b.box.al ∧ 0≤b.box.rl ∧
      rootWitness (endpointSquare b.box v.V v.H) v.D=true) &&
    if v.hint.rule=11 then
      decide (coefficientScore m b.box.ah b.box.rh b.box.sh b.m.hi
        (b.box.sh-b.box.rl^2) v.D < 1)
    else decide (v.hint.rule=16 ∧ rootWitness (phaseSquare b.box v.H) v.phaseError=true ∧
      0<b.box.al ∧ 0<b.box.rl ∧ 0≤b.box.sl ∧ b.box.ah*b.box.rh≤1 ∧ 0<v.H+b.box.al^2*b.box.sl ∧
      0≤quadraticLower m b.box ∧ signedScore m b.box b.m.hi v.D v.phaseError < 1)

def check {m : ℕ} (tbl : SmallTables (m+1)) (ord : OrdinaryTable (m+1)) (crit : CriticalBank)
    (v : Witness) (b : Cell) : Bool :=
  match Staged.fullBounds? tbl ord crit v.hint b with
  | some u => tests m b u v
  | none => false

theorem sound {m : ℕ} (hm : 7≤m+1) (hn : m+1≤23)
    (tbl : SmallTables (m+1)) (ord : OrdinaryTable (m+1)) (crit : CriticalBank)
    (v : Witness) (b : Cell) (ok : check tbl ord crit v b=true) : SmallCovered m b := by
  intro w hz hv low c hc within
  unfold check at ok
  split at ok
  · rename_i u hit
    obtain ⟨variance,curvature,_,_,realPart⟩ :=
      Staged.fullBounds_sound (by omega) hn tbl ord crit v.hint b hit w hz hv low c hc within
    unfold tests at ok
    split at ok
    · obtain ⟨floor,tooLarge⟩ := of_decide_eq_true ok
      have R := (Rat.cast_le.mpr floor).trans (realPart.trans
        ((Complex.re_le_norm _).trans (Cell.box_contains within).2.2.2.1))
      exact (Rat.cast_lt.mpr tooLarge).not_ge R
    · obtain ⟨guard,score⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨V,H,al,rl,rootD⟩ := of_decide_eq_true guard
      have D := rootWitness_sound rootD
      have hV := variance.trans (Rat.cast_le.mpr V)
      have hH := (Rat.cast_le.mpr H).trans curvature
      split at score
      · have lower := coefficientAt_sound (by omega) w b within hV hH al rl
        rw [coefficientAt,D] at lower
        exact (of_decide_eq_true score).not_ge lower
      · obtain ⟨_,rootPhase,al',rl',sl,product,pos,q,tooSmall⟩ := of_decide_eq_true score
        have phase := rootWitness_sound rootPhase
        have lower := signed_coefficient_box_sound (by omega) w.z w.mark w.atMark w.simple
          w.critical w.enumeration w.centered w.far (Cell.box_contains within) within.2.2.2.2 hV hH
        have pass : b.box.rejectsSignedCoefficient m b.m.hi v.V v.H=true := by
          apply decide_eq_true
          refine ⟨al',rl',sl,product,pos,q,?_⟩
          simpa only [SignedCoefficient.score,D,phase,signedScore] using tooSmall
        exact Bool.noConfusion (pass.symm.trans lower)
  · contradiction

def scaled (n : ℕ) : ℚ := (n:ℚ)/2^40
def signedScaled (n : ℕ) : ℚ := if n%2=0 then scaled (n/2) else -scaled (n/2+1)
def encodeInt (z : ℤ) : ℕ := if 0≤z then 2*z.toNat else 2*(-z-1).toNat+1

/-- The low 144 bits store the support table hint. Values at bit 512 and
    higher are reserved for the outer dispatch. -/
def unpack (x : ℕ) : Witness :=
  let word := fun j => (x >>> (144+64*j))%2^64
  ⟨⟨x%2^144⟩,scaled (word 0),signedScaled (word 1),signedScaled (word 2),scaled (word 3),scaled (word 4)⟩

def candidate {m : ℕ} (tbl : SmallTables (m+1)) (ord : OrdinaryTable (m+1))
    (crit : CriticalBank) (h : Hint) (b : Cell) : Option ℕ := Id.run do
  unless h.rule=7 || h.rule=8 || h.rule=11 || h.rule=16 do return none
  let some u := Staged.fullBounds? tbl ord crit h b | return none
  let V := ⌈u.variance*2^40⌉₊
  let H := encodeInt ⌊u.curvature*(2^40:ℚ)⌋
  let R := encodeInt ⌊u.realFloor*(2^40:ℚ)⌋
  let D := if h.rule=11 || h.rule=16 then
    ⌈upperRoot (endpointSquare b.box (scaled V) (signedScaled H))*2^40⌉₊ else 0
  let e := if h.rule=16 then ⌈upperRoot (phaseSquare b.box (signedScaled H))*2^40⌉₊ else 0
  if h.code<2^144 && [V,H,R,D,e].all (·<2^64) then
    let out := 2^512+h.code+(V<<<144)+(H<<<208)+(R<<<272)+(D<<<336)+(e<<<400)
    if tests m b u (unpack out) then return some out
  return none

end Borcea.LowDegreeCover.ScalarStage
