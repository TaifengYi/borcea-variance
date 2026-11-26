import Borcea.OrdinaryRead

namespace Borcea.LowDegreeCover.OrdinaryRowLiteral

open Lean Elab Term FiniteCells FiniteExclusions FiniteExclusions.OrdinaryAngular

private def q (x : ℚ) : Expr := mkApp2 (mkConst ``mkRat) (toExpr x.num) (mkNatLit x.den)
private def interval (x : Interval) := mkApp2 (mkConst ``Interval.mk) (q x.lo) (q x.hi)
private def profile (p : TraceProfile) :=
  mkApp4 (mkConst ``TraceProfile.mk)
    (mkAppN (mkConst ``OrdinaryRays.Profile.mk)
      #[mkNatLit p.num,mkNatLit p.den,q p.k,q p.d,q p.L,q p.C,interval p.mark])
    (q p.ell) (q p.budget) (mkNatLit p.others)

private def ray : OrdinaryRays.Certificate → Expr
  | .terminal w => mkApp (mkConst ``OrdinaryRays.Certificate.terminal)
    (mkApp4 (mkConst ``OrdinaryRays.Tangents.mk) (q w.atLog) (q w.logCap) (q w.root) (toExpr w.sign))
  | .split l r => mkApp2 (mkConst ``OrdinaryRays.Certificate.split) (ray l) (ray r)

private def square (s : SquareWitness) := mkApp3 (mkConst ``SquareWitness.mk) (q s.a) (q s.y) (q s.power)
private def g (h : Guard) := mkApp4 (mkConst ``Guard.mk) (q h.node) (q h.aPower) (square h.first) (square h.second)
private def endpoint (e : Endpoint) :=
  mkAppN (mkConst ``Endpoint.mk) #[q e.atLog,q e.logCap,q e.root,q e.alpha,q e.gamma]
private def angle : Arc → Expr
  | .ends l r => mkApp2 (mkConst ``Arc.ends) (endpoint l) (endpoint r)
  | .split l r => mkApp2 (mkConst ``Arc.split) (angle l) (angle r)
private def radial : RadialCover → Expr
  | .empty h => mkApp (mkConst ``RadialCover.empty) (g h)
  | .full a => mkApp (mkConst ``RadialCover.full) (angle a)
  | .guarded h a => mkApp2 (mkConst ``RadialCover.guarded) (g h) (angle a)
  | .split l r => mkApp2 (mkConst ``RadialCover.split) (radial l) (radial r)

/-- Build a typed guard directly from exact scalar literals and certificate trees. -/
elab "ordinaryRow% " dom:ident record:str : term => do
  let d ← elabTerm dom (some (mkConst ``Interval))
  match OrdinaryRead.decode record.getString with
  | .error s => throwError "{s}"
  | .ok (_, .rays p l r) =>
    return mkApp4 (mkConst ``DeferredFastOrdinaryRows.rays) (profile p) d (ray l) (ray r)
  | .ok (_, .angular p c) =>
    return mkApp3 (mkConst ``DeferredFastOrdinaryRows.angular) (profile p) d (radial c)

end Borcea.LowDegreeCover.OrdinaryRowLiteral
