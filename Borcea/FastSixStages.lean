import Borcea.FastCover
import Borcea.LowDegreeGeneralInputs

/-! Certificate values for the two most expensive leaves of the sextic
subdivision. Each intermediate rational is checked once before it is used
in the coefficient sum or the quadrature panels. -/
namespace Borcea.LowDegreeCover.FastStages
open FiniteCells FiniteExclusions FastCover ProjectedQuadrature

structure Values where
  V : ℚ
  J : ℚ
  H : ℚ
  D : ℚ
  K : ℚ
  deriving Inhabited

def values (tbl : DegreeTables 6) (T : OrdinaryTable 6) (h : Hint) (b : Cell) : Values :=
  let U := (tbl.energy (degreeEnergyId h)).cap
  let V := varianceBound 5 b.box U
  let J := (ordinaryLogCap? tbl T h b U).getD 0
  let H := phaseFloor b.box V (realFloor b.box V J)
  ⟨V,J,H,if h.rule=11 then upperRoot (SignedCoefficient.endpointSquare b.box V H) else 0,
    if h.rule=14 then kappa V H b.box.sh else 0⟩

def score (N : ℕ) (b : Box) (M H K : ℚ) :=
  K^5+5/6*(M*b.rh*(upperRoot b.sh)^5)+b.ah^2*
    ∑ j ∈ Finset.range N, SexticQuadrature.panel b.sh H (b.al^2*b.sl) K b.ah (grid N j) (grid N (j+1))

def check (tbl : DegreeTables 6) (T : OrdinaryTable 6) (h : Hint) (b : Cell) (v : Values) : Bool :=
  let er := tbl.energy (degreeEnergyId h)
  decide (er.mass ≤ b.m.lo ∧ 0 ≤ b.a.lo ∧ varianceBound 5 b.box er.cap = v.V ∧
    ordinaryLogCap? tbl T h b er.cap = some v.J ∧ phaseFloor b.box v.V (realFloor b.box v.V v.J) = v.H) &&
    if h.rule = 11 then
      decide (upperRoot (SignedCoefficient.endpointSquare b.box v.V v.H) = v.D ∧
        0 ≤ b.box.al ∧ 0 ≤ b.box.rl ∧
        coefficientScore 5 b.box.ah b.box.rh b.box.sh b.m.hi (b.box.sh-b.box.rl^2) v.D < 1)
    else
      decide (h.rule=14 ∧ kappa v.V v.H b.box.sh = v.K ∧
        0 ≤ b.box.al ∧ 0 ≤ b.box.rl ∧ 0 ≤ b.box.sl ∧ 0 < panelId h ∧
        score (panelId h) b.box b.m.hi v.H v.K < 1)

theorem check_sound (tbl : DegreeTables 6) (T : OrdinaryTable 6) (h : Hint) (b : Cell) (v : Values)
    (ok : check tbl T h b v = true) : degreeChecks tbl T h b = true := by
  obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hm,ha,hV,hJ,hH⟩ := of_decide_eq_true hx
  dsimp only [degreeChecks]
  rw [if_pos ⟨hm,ha⟩,hJ]
  rw [hV]
  by_cases hh : h.rule=11
  · rw [if_pos hh] at hy
    obtain ⟨hD,hlo,hr,hlt⟩ := of_decide_eq_true hy
    simp only [hh,extendedLeaf,scalarLeaf,coefficientAt,hH,hD,decide_eq_true_eq]
    exact ⟨hlo,hr,hlt⟩
  · rw [if_neg hh] at hy
    obtain ⟨h14,hK,hlo,hr,hsl,hp,hlt⟩ := of_decide_eq_true hy
    simp only [h14,extendedLeaf,ite_true,SexticQuadrature.fastRejects,Bool.and_eq_true,
      decide_eq_true_eq,SexticQuadrature.fastScore,SexticQuadrature.fastRemainder,hH,hK]
    exact ⟨⟨hlo,hr⟩,hsl,hlo,hp,hlt⟩

inductive Certificates where
  | plain
  | stage (v : Values)
  | join (l r : Certificates)

def verify (tbl : DegreeTables 6) (T : OrdinaryTable 6) : Bank → Certificates → Bool
  | .one e,.plain => degreeChecks tbl T ⟨e.hint⟩ e.region.val
  | .one e,.stage v => check tbl T ⟨e.hint⟩ e.region.val v
  | .join _ l r,.join a b => verify tbl T l a && verify tbl T r b
  | _,_ => false

theorem verify_sound (tbl : DegreeTables 6) (T : OrdinaryTable 6) (bank : Bank) (c : Certificates)
    (h : verify tbl T bank c = true) : bank.test (degreeChecks tbl T) = true := by
  induction bank generalizing c with
  | one e =>
    cases c with
    | plain => exact h
    | stage v => exact check_sound tbl T _ _ _ h
    | join => contradiction
  | join mid l r ihl ihr =>
    cases c with
    | plain | stage => contradiction
    | join a b =>
      obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨ihl _ ha,ihr _ hb⟩

open Lean Elab Term in
elab "fastSixValues% " chunks:str+ : term => do
  let mut entries : Array Expr := #[]
  for chunk in chunks do
    for row in chunk.getString.splitOn " " do
      if row="-" then entries := entries.push (mkConst ``Certificates.plain)
      else
        let qs ← (row.splitOn ",").mapM fun token => do
          match token.splitOn "/" with
          | [s] =>
            let some t := s.toInt? | throwError "bad integer"
            return toExpr (t:ℚ)
          | [s,d] =>
            let some t := s.toInt? | throwError "bad numerator"
            let some den := d.toNat? | throwError "bad denominator"
            return toExpr ((t:ℚ)/(den:ℚ))
          | _ => throwError "bad rational"
        let [v,j,h,d,k] := qs | throwError "expected five cached values"
        entries := entries.push (mkApp (mkConst ``Certificates.stage) (mkApp5 (mkConst ``Values.mk) v j h d k))
  if entries.isEmpty then throwError "empty certificate"
  let rec group (lo hi : ℕ) : TermElabM Expr := do
    if hi-lo ≤ 1 then return entries[lo]!
    let mid := (lo+hi)/2
    return mkApp2 (mkConst ``Certificates.join) (← group lo mid) (← group mid hi)
  group 0 entries.size

end Borcea.LowDegreeCover.FastStages
