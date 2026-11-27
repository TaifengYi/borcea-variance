import Borcea.EndpointOuterWindowData

namespace Borcea.OuterWindow

set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem outerWindowLeaf402 : Covered (16/3) (21/50) (12897/64) (7499/32) 0 (2/75) :=
  single (16/3) (21/50) ⟨(12897/64),(7499/32),0,(2/75),(857777/1000000),(38119/500),(21/50),(1/4)⟩ (by decide +kernel)

theorem outerWindowLeaf404 : Covered (16/3) (21/50) (7499/32) (17099/64) 0 (2/75) :=
  single (16/3) (21/50) ⟨(7499/32),(17099/64),0,(2/75),(857777/1000000),(85811/1000),(21/50),(1/4)⟩ (by decide +kernel)

theorem outerWindowLeaf405 : Covered (16/3) (21/50) (17099/64) 300 0 (2/75) :=
  single (16/3) (21/50) ⟨(17099/64),300,0,(2/75),(857777/1000000),(95321/1000),(21/50),(1/4)⟩ (by decide +kernel)

end Borcea.OuterWindow
