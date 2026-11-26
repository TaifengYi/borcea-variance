import Borcea.SmallEight.RepairedCover

open Borcea Borcea.LowDegreeCover Borcea.FiniteExclusions

/- Executable cross-check of the assembled 81000-leaf root. -/
#eval do
  unless Borcea.LowDegreeCover.SmallEight.valid do
    let bad := remaining (smallFiniteChecks SmallEight.tables Degree8Ordinary.table CriticalRayCertificate.DegreeEight.lookup) SmallEight.root inner
    for (h,b) in bad.take 20 do
      IO.println s!"{h.code} a {b.a.lo} {b.a.hi}, r {b.r.lo} {b.r.hi}, s {b.s.lo} {b.s.hi}, M {b.m.lo} {b.m.hi}"
    throw (IO.userError s!"Degree 8 cover rejected {bad.length} leaves")
  IO.println "Degree 8 root accepted (81000 leaves)"
