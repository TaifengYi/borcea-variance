import Borcea.SmallSeven.RepairedCover

/- Executable cross-check of the assembled 78,500-leaf root. -/
#eval do
  unless Borcea.LowDegreeCover.SmallSeven.Repaired.valid do
    throw (IO.userError "Degree-seven cover rejected")
  IO.println "Degree-seven root accepted (78,500 leaves)"
