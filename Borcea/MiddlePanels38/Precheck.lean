import Borcea.MiddlePanels38.Stage0
import Borcea.MiddlePanels38.Stage1
import Borcea.MiddlePanels38.Stage2
import Borcea.MiddlePanels38.Stage3
import Borcea.MiddlePanels38.Stage4
import Borcea.MiddlePanels38.Stage5

namespace Borcea.LowDegreeCover.MiddlePanels.Degree38.Check
open FiniteExclusions FiniteCells UniformBoxes FastCover
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def ordinaryOK := ∀ i : Fin ordinary.size, ordinary[i].valid=true
def logsOK := ∀ i : Fin logs.size, Support.logUpperOK logs[i].x logs[i].cap=true
instance : Decidable ordinaryOK := by unfold ordinaryOK; infer_instance
instance : Decidable logsOK := by unfold logsOK; infer_instance
#eval do
  if hp : 0<ordinary.size then
    if lp : 0<logs.size then
      if good : ordinaryOK then
        if lg : logsOK then
          let O := ordBank ordinary hp good
          let L := logBank logs lp lg
          for s in #[Stage0.stage,Stage1.stage,Stage2.stage,Stage3.stage,Stage4.stage,Stage5.stage] do
            let mut failed := 0
            let count := if s.lo=(0/65536) then 1472 else if s.lo=(32768/65536) then 160 else if s.lo=(16384/65536) then 158 else if s.lo=(8192/65536) then 185 else if s.lo=(4096/65536) then 189 else 204
            for i in [:count] do
              let entry := s.boxes.get i
              if !(leaf (s.degree-1) s.ordinary s.critical s.logN O L s.witnesses ⟨entry.hint⟩ entry.region.val) then
                if failed < 3 then IO.println s!"bad box {i}"
                failed := failed+1
            IO.println s!"{s.degree} {s.lo} boxes {count} failed {failed}, geometry {s.geometry}, guards {s.guards U₀}"
        else IO.println "invalid log table"
      else IO.println "invalid ordinary table"

end Borcea.LowDegreeCover.MiddlePanels.Degree38.Check
