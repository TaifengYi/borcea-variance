import Borcea.EndpointBridgeSignedPrefixGrid

namespace Borcea.CompactFock.SignedPrefix

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem box8 : Covered (105/1000) ⟨45,(66500/1000)⟩ ⟨164/1000,3/4⟩ :=
  splitR (457/1000)
  (splitR (310/1000)
    (splitR (237/1000)
      (splitX (55750/1000)
        (single _ _ _ 64 60 (50/1000) (by decide +kernel))
        (single _ _ _ 32 31 (50/1000) (by decide +kernel)))
      (splitX (55750/1000)
        (single _ _ _ 64 52 (50/1000) (by decide +kernel))
        (single _ _ _ 32 26 (50/1000) (by decide +kernel))))
    (splitR (383/1000)
      (splitX (55750/1000)
        (single _ _ _ 96 72 (50/1000) (by decide +kernel))
        (single _ _ _ 64 49 (50/1000) (by decide +kernel)))
      (splitX (55750/1000)
        (splitR (420/1000)
          (splitX (50375/1000)
            (single _ _ _ 64 45 (50/1000) (by decide +kernel))
            (single _ _ _ 64 46 (50/1000) (by decide +kernel)))
          (splitX (50375/1000)
            (splitR (438/1000)
              (single _ _ _ 96 68 (50/1000) (by decide +kernel))
              (single _ _ _ 128 89 (50/1000) (by decide +kernel)))
            (single _ _ _ 128 91 (50/1000) (by decide +kernel))))
        (splitR (420/1000)
          (single _ _ _ 96 72 (50/1000) (by decide +kernel))
          (splitX (61125/1000)
            (single _ _ _ 128 92 (50/1000) (by decide +kernel))
            (single _ _ _ 128 94 (50/1000) (by decide +kernel)))))))
  (splitR (603/1000)
    (splitR (530/1000)
      (splitX (55750/1000)
        (splitR (493/1000)
          (splitX (50375/1000)
            (single _ _ _ 64 45 (50/1000) (by decide +kernel))
            (single _ _ _ 64 46 (50/1000) (by decide +kernel)))
          (single _ _ _ 32 23 (50/1000) (by decide +kernel)))
        (single _ _ _ 128 95 (50/1000) (by decide +kernel)))
      (single _ _ _ 32 25 (50/1000) (by decide +kernel)))
    (single _ _ _ 16 13 (50/1000) (by decide +kernel)))

end Borcea.CompactFock.SignedPrefix
