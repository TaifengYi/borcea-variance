import Borcea.EndpointExteriorDriftBoxes

namespace Borcea.ExteriorDriftBoxes

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def lowTree : Split :=
  (.ratio 40 (.mass 40 (.mass 20 .leaf (.ratio 30 (.mass 30 .leaf (.ratio 25 .leaf (.mass 35 .leaf .leaf))) (.mass 30 .leaf (.ratio 35 (.mass 35 .leaf (.ratio 32 .leaf .leaf)) .leaf)))) (.ratio 30 .leaf (.mass 60 (.mass 50 (.ratio 35 .leaf (.mass 45 (.ratio 37 .leaf (.mass 42 .leaf (.mass 43 .leaf .leaf))) .leaf)) .leaf) .leaf))) (.mass 40 .leaf (.mass 60 (.ratio 50 (.mass 50 (.mass 45 .leaf (.ratio 45 (.mass 47 .leaf (.ratio 42 .leaf .leaf)) .leaf)) (.ratio 45 .leaf (.mass 55 .leaf .leaf))) (.mass 50 .leaf .leaf)) (.ratio 50 .leaf (.mass 70 .leaf .leaf)))))

theorem low_passes : passes ⟨21,60,0,80,15⟩ lowTree=true := by decide +kernel

def middleTree : Split :=
  (.ratio 105 (.mass 100 (.mass 50 (.mass 25 .leaf .leaf) (.ratio 82 (.mass 75 (.mass 62 .leaf (.ratio 71 (.mass 68 .leaf .leaf) .leaf)) (.ratio 71 .leaf (.mass 87 .leaf .leaf))) (.mass 75 .leaf .leaf))) (.ratio 82 .leaf (.mass 150 (.mass 125 .leaf .leaf) .leaf))) (.mass 100 (.mass 50 .leaf (.mass 75 .leaf .leaf)) (.mass 150 (.ratio 127 (.mass 125 .leaf .leaf) (.mass 125 .leaf .leaf)) .leaf)))

theorem middle_passes : passes ⟨60,150,0,200,12⟩ middleTree=true := by decide +kernel

def highTree : Split :=
  (.ratio 250 (.mass 233 (.mass 116 (.mass 58 .leaf (.ratio 200 (.mass 87 .leaf .leaf) .leaf)) (.ratio 200 (.mass 174 (.mass 145 .leaf .leaf) (.ratio 175 (.mass 203 .leaf .leaf) (.mass 203 .leaf .leaf))) (.mass 174 (.mass 145 .leaf .leaf) (.mass 203 .leaf .leaf)))) (.ratio 200 .leaf (.mass 350 (.mass 291 (.ratio 225 .leaf (.mass 262 .leaf .leaf)) .leaf) .leaf))) (.mass 233 (.mass 116 .leaf (.mass 174 .leaf (.ratio 300 (.mass 203 .leaf .leaf) .leaf))) (.mass 350 (.mass 291 (.ratio 300 (.mass 262 .leaf .leaf) (.mass 262 .leaf .leaf)) (.ratio 300 (.mass 320 .leaf .leaf) (.mass 320 .leaf .leaf))) (.ratio 300 .leaf (.mass 408 (.mass 379 .leaf .leaf) .leaf)))))

theorem high_passes : passes ⟨150,350,0,467,10⟩ highTree=true := by decide +kernel

end Borcea.ExteriorDriftBoxes
