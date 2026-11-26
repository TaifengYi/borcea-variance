import Borcea.OrdinaryAngularChecker

namespace Borcea.LowDegreeCover

open FiniteCells FiniteExclusions FiniteExclusions.OrdinaryAngular

/-- Evidence accompanying each ordinary support row in the finite cover. -/
inductive OrdinaryEvidence (p : TraceProfile) (domain : Interval) : Prop where
  | rays (pos neg : OrdinaryRays.Certificate) (hell : p.ell=0) (hL : 0≤p.L)
      (hd : 0<p.den) (h2 : p.num≤2*p.den)
      (hp : pos.accepts p.toProfile true domain) (hn : neg.accepts p.toProfile false domain)
  | angular (cover : RadialCover) (h : cover.accepts p domain)

structure OrdinaryRow (domain : Interval) where
  p : TraceProfile
  checked : OrdinaryEvidence p domain

end Borcea.LowDegreeCover
