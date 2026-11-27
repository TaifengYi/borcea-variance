import Borcea.EndpointBridgeSignedPrefixGrid

namespace Borcea.CompactFock.SignedPrefix

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem box5 : Covered (105/1000) ⟨24,28⟩ ⟨164/1000,3/4⟩ :=
  splitR (457/1000)
  (splitR (310/1000)
    (splitR (237/1000)
      (splitR (200/1000)
        (splitX 26
          (splitR (182/1000)
            (splitX 25
              (splitR (173/1000)
                (splitX (24500/1000)
                  (single _ _ _ 128 86 (75/1000) (by decide +kernel))
                  (single _ _ _ 96 65 (75/1000) (by decide +kernel)))
                (splitX (24500/1000)
                  (single _ _ _ 96 63 (75/1000) (by decide +kernel))
                  (single _ _ _ 96 64 (75/1000) (by decide +kernel))))
              (splitR (173/1000)
                (single _ _ _ 128 91 (75/1000) (by decide +kernel))
                (single _ _ _ 128 90 (75/1000) (by decide +kernel))))
            (splitX 25
              (splitR (191/1000)
                (splitX (24500/1000)
                  (single _ _ _ 96 62 (75/1000) (by decide +kernel))
                  (single _ _ _ 96 64 (75/1000) (by decide +kernel)))
                (single _ _ _ 128 84 (75/1000) (by decide +kernel)))
              (single _ _ _ 128 87 (75/1000) (by decide +kernel))))
          (splitR (182/1000)
            (splitX 27
              (single _ _ _ 128 94 (75/1000) (by decide +kernel))
              (single _ _ _ 96 73 (75/1000) (by decide +kernel)))
            (splitX 27
              (single _ _ _ 96 67 (75/1000) (by decide +kernel))
              (single _ _ _ 96 70 (75/1000) (by decide +kernel)))))
        (splitX 26
          (splitR (218/1000)
            (splitX 25
              (single _ _ _ 128 82 (75/1000) (by decide +kernel))
              (single _ _ _ 96 64 (75/1000) (by decide +kernel)))
            (splitX 25
              (single _ _ _ 128 81 (75/1000) (by decide +kernel))
              (single _ _ _ 96 62 (75/1000) (by decide +kernel))))
          (splitR (218/1000)
            (splitX 27
              (single _ _ _ 96 66 (75/1000) (by decide +kernel))
              (single _ _ _ 64 45 (75/1000) (by decide +kernel)))
            (single _ _ _ 128 88 (50/1000) (by decide +kernel)))))
      (splitR (273/1000)
        (splitX 26
          (splitR (255/1000)
            (splitX 25
              (single _ _ _ 96 60 (75/1000) (by decide +kernel))
              (single _ _ _ 96 62 (75/1000) (by decide +kernel)))
            (splitX 25
              (single _ _ _ 96 59 (75/1000) (by decide +kernel))
              (single _ _ _ 96 61 (50/1000) (by decide +kernel))))
          (splitR (255/1000)
            (single _ _ _ 128 86 (50/1000) (by decide +kernel))
            (single _ _ _ 128 84 (50/1000) (by decide +kernel))))
        (splitX 26
          (splitR (291/1000)
            (splitX 25
              (single _ _ _ 96 59 (75/1000) (by decide +kernel))
              (single _ _ _ 96 60 (50/1000) (by decide +kernel)))
            (splitX 25
              (single _ _ _ 96 58 (50/1000) (by decide +kernel))
              (single _ _ _ 64 39 (50/1000) (by decide +kernel))))
          (single _ _ _ 128 82 (50/1000) (by decide +kernel)))))
    (splitR (383/1000)
      (splitR (346/1000)
        (splitX 26
          (splitR (328/1000)
            (single _ _ _ 128 78 (50/1000) (by decide +kernel))
            (single _ _ _ 128 78 (50/1000) (by decide +kernel)))
          (single _ _ _ 128 80 (50/1000) (by decide +kernel)))
        (splitX 26
          (splitR (364/1000)
            (single _ _ _ 128 77 (50/1000) (by decide +kernel))
            (single _ _ _ 128 76 (50/1000) (by decide +kernel)))
          (single _ _ _ 128 79 (50/1000) (by decide +kernel))))
      (splitR (420/1000)
        (splitX 26
          (splitR (401/1000)
            (single _ _ _ 128 76 (50/1000) (by decide +kernel))
            (single _ _ _ 128 76 (50/1000) (by decide +kernel)))
          (single _ _ _ 128 78 (50/1000) (by decide +kernel)))
        (splitX 26
          (splitR (438/1000)
            (single _ _ _ 128 75 (50/1000) (by decide +kernel))
            (single _ _ _ 128 75 (50/1000) (by decide +kernel)))
          (splitR (438/1000)
            (single _ _ _ 128 77 (50/1000) (by decide +kernel))
            (single _ _ _ 128 77 (50/1000) (by decide +kernel)))))))
  (splitR (603/1000)
    (splitR (530/1000)
      (splitR (493/1000)
        (splitX 26
          (single _ _ _ 96 56 (50/1000) (by decide +kernel))
          (single _ _ _ 96 58 (50/1000) (by decide +kernel)))
        (single _ _ _ 64 40 (50/1000) (by decide +kernel)))
      (single _ _ _ 32 21 (50/1000) (by decide +kernel)))
    (single _ _ _ 16 11 (50/1000) (by decide +kernel)))

end Borcea.CompactFock.SignedPrefix
