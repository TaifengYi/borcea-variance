import Borcea.MiddlePanels33.Stage0
import Borcea.MiddlePanels33.Stage1
import Borcea.MiddlePanels33.Stage2
import Borcea.MiddlePanels33.Stage3
import Borcea.MiddlePanels33.Stage4
import Borcea.MiddlePanels33.Stage5

namespace Borcea.LowDegreeCover.MiddlePanels.Degree33.Check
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
          let list : Array Stage := #[Stage0.stage,Stage1.stage,Stage2.stage,Stage3.stage,Stage4.stage,Stage5.stage]
          for item in list do
            let s : Stage := item
            let mut failed := 0
            let count := if s.lo=(0/65536) then 1596 else if s.lo=(32768/65536) then 194 else if s.lo=(16384/65536) then 180 else if s.lo=(8192/65536) then 202 else if s.lo=(4096/65536) then 209 else 224
            for i in [:count] do
              let entry := s.boxes.get i
              if !(leaf (s.degree-1) s.ordinary s.critical s.logN O L s.witnesses ⟨entry.hint⟩ entry.region.val) then
                if failed < 3 then IO.println s!"bad box {i}"
                failed := failed+1
            IO.println s!"{s.degree} {s.lo} boxes {count} failed {failed}, geometry {s.geometry}, guards {s.guards U₀}"
        else
          for i in [:logs.size] do
            if h : i<logs.size then
              let z := logs[i]'h
              if !Support.logUpperOK z.x z.cap then IO.println s!"invalid log {i}: {z.x}, {z.cap}"
      else
        for i in [:ordinary.size] do
          if h : i<ordinary.size then
            if !(ordinary[i]'h).valid then IO.println s!"invalid ordinary {i}"

end Borcea.LowDegreeCover.MiddlePanels.Degree33.Check
