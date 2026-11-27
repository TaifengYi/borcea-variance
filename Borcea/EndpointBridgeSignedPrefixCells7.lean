import Borcea.EndpointBridgeSignedPrefixGrid

namespace Borcea.CompactFock.SignedPrefix

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem box7 : Covered (105/1000) ⟨35,45⟩ ⟨164/1000,3/4⟩ :=
  splitR (457/1000)
  (splitR (310/1000)
    (splitR (237/1000)
      (splitX 40
        (single _ _ _ 96 80 (50/1000) (by decide +kernel))
        (single _ _ _ 64 56 (50/1000) (by decide +kernel)))
      (splitX 40
        (single _ _ _ 96 71 (50/1000) (by decide +kernel))
        (single _ _ _ 64 49 (50/1000) (by decide +kernel))))
    (splitR (383/1000)
      (splitX 40
        (splitR (346/1000)
          (single _ _ _ 96 69 (50/1000) (by decide +kernel))
          (single _ _ _ 96 67 (50/1000) (by decide +kernel)))
        (single _ _ _ 96 69 (50/1000) (by decide +kernel)))
      (splitX 40
        (splitR (420/1000)
          (splitX (37500/1000)
            (single _ _ _ 96 64 (50/1000) (by decide +kernel))
            (single _ _ _ 64 43 (50/1000) (by decide +kernel)))
          (splitX (37500/1000)
            (single _ _ _ 96 63 (50/1000) (by decide +kernel))
            (single _ _ _ 96 64 (50/1000) (by decide +kernel))))
        (splitR (420/1000)
          (single _ _ _ 96 67 (50/1000) (by decide +kernel))
          (splitX (42500/1000)
            (single _ _ _ 96 65 (50/1000) (by decide +kernel))
            (single _ _ _ 96 65 (50/1000) (by decide +kernel)))))))
  (splitR (603/1000)
    (splitR (530/1000)
      (splitX 40
        (single _ _ _ 128 86 (50/1000) (by decide +kernel))
        (single _ _ _ 96 66 (50/1000) (by decide +kernel)))
      (single _ _ _ 32 23 (50/1000) (by decide +kernel)))
    (single _ _ _ 16 12 (50/1000) (by decide +kernel)))

end Borcea.CompactFock.SignedPrefix
