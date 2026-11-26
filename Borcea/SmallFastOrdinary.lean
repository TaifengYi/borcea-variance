import Borcea.SmallFastLog
import Borcea.OrdinaryRowData

namespace Borcea.FiniteExclusions
open FiniteCells Support

namespace OrdinaryRays

def fastLeaf (p : Profile) (pos : Bool) (I : Interval) (t : Tangents) : Bool :=
  decide (0<p.den ∧ p.den≤p.num ∧ 0≤p.k ∧ 0≤p.L ∧ 0<I.lo ∧ 0<t.root ∧ 0<t.atLog ∧
    fastLogUpperOK t.atLog t.logCap ∧ rowUpper p pos I t ≤ p.C)

def Certificate.fastAccepts (p : Profile) (pos : Bool) : Certificate → Interval → Bool
  | .terminal w,I => fastLeaf p pos I w
  | .split lo hi,I => lo.fastAccepts p pos I.left && hi.fastAccepts p pos I.right

theorem Certificate.fastAccepts_eq (p : Profile) (pos : Bool) (c : Certificate) (I : Interval) :
    c.fastAccepts p pos I = c.accepts p pos I := by
  induction c generalizing I with
  | terminal w => simp only [fastAccepts, accepts, fastLeaf, leafOK, fastLogUpperOK_eq]
  | split l r hl hr => simp only [fastAccepts, accepts, hl, hr]

theorem Certificate.of_fast {p : Profile} {pos : Bool} {c : Certificate} {I : Interval}
    (h : c.fastAccepts p pos I = true) : c.accepts p pos I = true := by
  rwa [fastAccepts_eq] at h

end OrdinaryRays

namespace OrdinaryAngular

def fastEndpoint (p : TraceProfile) (I : Interval) (v : ℚ) (t : Endpoint) : Bool :=
  decide (0<p.den ∧ p.den≤p.num ∧ p.num≤2*p.den ∧ 0≤p.L ∧
    0<I.lo ∧ 0<t.atLog ∧ 0<t.root ∧ 0≤p.mark.lo ∧ v^2≤1 ∧ t.alpha^2≤1 ∧
    t.gamma^2≤(1-t.alpha^2)*(1-v^2) ∧ fastLogUpperOK t.atLog t.logCap)

def Arc.fastAccepts (p : TraceProfile) (I : Interval) : Arc → ℚ → ℚ → Bool
  | .ends l r,u,b => fastEndpoint p I u l && fastEndpoint p I b r &&
      decide (u<b ∧ b≤1 ∧ 0≤p.ell ∧ endUpper p I u l+errorCap p I u b≤p.C ∧
        endUpper p I b r+errorCap p I u b≤p.C)
  | .split left right,u,b =>
      left.fastAccepts p I u ((u+b)/2) && right.fastAccepts p I ((u+b)/2) b

theorem Arc.fastAccepts_eq (p : TraceProfile) (I : Interval) (a : Arc) (u b : ℚ) :
    a.fastAccepts p I u b = a.accepts p I u b := by
  induction a generalizing u b with
  | ends l r => simp only [fastAccepts, accepts, fastEndpoint, endpointOK, fastLogUpperOK_eq]
  | split left right hl hr => simp only [fastAccepts, accepts, hl, hr]

def RadialCover.fastAccepts (p : TraceProfile) : RadialCover → Interval → Bool
  | .empty g,I => guardOK p I g && decide (1≤g.node)
  | .full arc,I => arc.fastAccepts p I (-1) 1
  | .guarded g arc,I => guardOK p I g && arc.fastAccepts p I g.node 1
  | .split lo hi,I => lo.fastAccepts p I.left && hi.fastAccepts p I.right

theorem RadialCover.fastAccepts_eq (p : TraceProfile) (r : RadialCover) (I : Interval) :
    r.fastAccepts p I = r.accepts p I := by
  induction r generalizing I with
  | empty => rfl
  | full | guarded => simp only [fastAccepts, accepts, Arc.fastAccepts_eq]
  | split lo hi hl hr => simp only [fastAccepts, accepts, hl, hr]

theorem RadialCover.of_fast {p : TraceProfile} {r : RadialCover} {I : Interval}
    (h : r.fastAccepts p I = true) : r.accepts p I = true := by
  rwa [fastAccepts_eq] at h

end OrdinaryAngular
end Borcea.FiniteExclusions
