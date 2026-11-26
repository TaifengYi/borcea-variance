import Borcea.CriticalRayCertificate

namespace Borcea.FiniteExclusions.CriticalRayCertificate

/-- A dyadic logarithm floor checked once for every radial node shared by
the degree register. -/
structure LogTicket where
  b : ℚ
  e : ℕ
  val : ℚ
  verified : 2^e≤b ∧ val≤logLower b e

def LogTicket.default : LogTicket := ⟨1,0,0,by decide +kernel⟩

inductive SharedCover
  | leaf (ticket w : ℕ)
  | fork (left right : SharedCover)

private def lowerAt (r : Row) (sg b d ell : ℚ) (w : ℕ) : ℚ :=
  let k := sg/b
  let l := -r.c₂/b^2
  let R := distance r (sg*b)
  let v := r.L*exponent r/R*direction r (sg*b)*sg*b
  let P := -k-2*l+r.h-r.c₁*sg*b+min (v*powerLow w) (v*powerHigh w)
  k-r.c₁*sg*b+l+r.L*powerLow w+r.h*ell+min 0 (P*d-(|k|+3*|l|+r.h/2)*d^2)

def SharedCover.check (tabs : ℕ → LogTicket) (r : Row) (sg b c : ℚ) : SharedCover → Bool
  | .leaf j w =>
    let y := distance r (sg*b)
    decide ((tabs j).b=b ∧ (powerLow w)^r.den≤y^r.num ∧ y^r.num≤(powerHigh w)^r.den ∧
      r.C≤lowerAt r sg b ((c-b)/b) (tabs j).val w)
  | .fork l q => l.check tabs r sg b ((b+c)/2) && q.check tabs r sg ((b+c)/2) c

def SharedCover.project (tabs : ℕ → LogTicket) : SharedCover → Cover
  | .leaf j w => .leaf (tabs j).e w
  | .fork l q => .fork (l.project tabs) (q.project tabs)

theorem SharedCover.check_sound (tabs : ℕ → LogTicket) (r : Row) (sg : ℚ) (hh : 0≤r.h) (s : SharedCover) :
    ∀ {b c : ℚ}, s.check tabs r sg b c=true → (s.project tabs).valid r sg b c=true := by
  induction s with
  | leaf j w =>
    intro b c hv
    obtain ⟨he,hp,hq,hc⟩ := of_decide_eq_true hv
    apply decide_eq_true
    obtain ⟨hb,hl⟩ := (tabs j).verified
    rw [he] at hb hl
    refine ⟨hb,hp,hq,hc.trans ?_⟩
    dsimp only [lowerAt,lower]; linarith only [mul_le_mul_of_nonneg_left hl hh]
  | fork l q il iq =>
    intro b c h
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨il hl,iq hr⟩

structure SharedWitness where
  literalId : ℕ
  row : Row
  positive : SharedCover
  negative : SharedCover

def SharedWitness.check (tabs : ℕ → LogTicket) (w : SharedWitness) : Bool :=
  decide (w.row.A≤w.row.B ∧ 1≤exponent w.row ∧ 0<w.row.den ∧ 0≤w.row.L ∧ 0≤w.row.h) &&
    w.positive.check tabs w.row 1 1 44 && w.negative.check tabs w.row (-1) 1 44

def SharedWitness.project (tabs : ℕ → LogTicket) (w : SharedWitness) : Witness :=
  ⟨w.literalId,w.row,w.positive.project tabs,w.negative.project tabs⟩

theorem SharedWitness.check_sound (tabs : ℕ → LogTicket) (w : SharedWitness)
    (h : w.check tabs=true) : (w.project tabs).valid=true := by
  obtain ⟨hd,hm⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hp,hs⟩ := Bool.and_eq_true_iff.mp hd
  obtain ⟨_,_,_,_,hh⟩ := of_decide_eq_true hp
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hp,w.positive.check_sound tabs _ _ hh hs⟩,
    w.negative.check_sound tabs _ _ hh hm⟩

end Borcea.FiniteExclusions.CriticalRayCertificate
