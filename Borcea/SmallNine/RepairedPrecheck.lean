import Borcea.SmallNine.RepairedCover

open Borcea Borcea.LowDegreeCover Borcea.FiniteExclusions

/- Executable cross-check of the assembled 84788-leaf root. -/
#eval do
  unless Borcea.LowDegreeCover.SmallNine.valid do
    let bad := remaining (smallFiniteChecks SmallNine.tables DeferredOrdinary9.table CriticalRayCertificate.DegreeNine.lookup) SmallNine.root inner
    for (h,b) in bad.take 20 do
      IO.println s!"{h.code} a {b.a.lo} {b.a.hi}, r {b.r.lo} {b.r.hi}, s {b.s.lo} {b.s.hi}, M {b.m.lo} {b.m.hi}"
    throw (IO.userError s!"Degree 9 cover rejected {bad.length} leaves")
  IO.println "Degree 9 root accepted (84788 leaves)"
