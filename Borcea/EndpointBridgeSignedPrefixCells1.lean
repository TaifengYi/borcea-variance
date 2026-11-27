import Borcea.EndpointBridgeSignedPrefixGrid

namespace Borcea.CompactFock.SignedPrefix

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem box1 : Covered (105/1000) ⟨(14400/1000),(16800/1000)⟩ ⟨164/1000,3/4⟩ :=
  splitR (457/1000)
  (splitR (310/1000)
    (splitR (237/1000)
      (splitR (200/1000)
        (splitX (15600/1000)
          (single _ _ _ 16 6 (100/1000) (by decide +kernel))
          (single _ _ _ 64 27 (100/1000) (by decide +kernel)))
        (single _ _ _ 128 55 (100/1000) (by decide +kernel)))
      (single _ _ _ 128 57 (75/1000) (by decide +kernel)))
    (single _ _ _ 128 59 (75/1000) (by decide +kernel)))
  (single _ _ _ 32 14 (75/1000) (by decide +kernel))

end Borcea.CompactFock.SignedPrefix
