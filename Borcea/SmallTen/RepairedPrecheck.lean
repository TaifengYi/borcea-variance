import Borcea.SmallTen.RepairedCover

open Borcea Borcea.LowDegreeCover Borcea.FiniteExclusions

/- Executable cross-check of the assembled 80092-leaf root. -/
#eval do
  unless Borcea.LowDegreeCover.SmallTen.valid do
    let bad := remaining (smallFiniteChecks SmallTen.tables DeferredOrdinary10.table CriticalRayCertificate.DegreeTen.lookup) SmallTen.root inner
    for (h,b) in bad.take 20 do
      IO.println s!"{h.code} a {b.a.lo} {b.a.hi}, r {b.r.lo} {b.r.hi}, s {b.s.lo} {b.s.hi}, M {b.m.lo} {b.m.hi}"
    throw (IO.userError s!"Degree 10 cover rejected {bad.length} leaves")
  IO.println "Degree 10 root accepted (80092 leaves)"
