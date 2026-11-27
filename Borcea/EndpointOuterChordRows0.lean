import Borcea.EndpointOuterChordGrid

namespace Borcea.OuterChord
set_option maxRecDepth 120000
set_option maxHeartbeats 0

private abbrev b1 : Box := ⟨⟨1.325,1.353907⟩,⟨(1/6),0.172396⟩,9.72,5.467⟩
private theorem p1_16 : sumCost b1 256 16 ≤ 302817 :=
  append_part (k:=0) (j:=16) (v:=0) (w:=302817) (by decide +kernel) (by decide +kernel)
private theorem p1_32 : sumCost b1 256 32 ≤ 641004 :=
  append_part (k:=16) (j:=16) (v:=302817) (w:=338187) p1_16 (by decide +kernel)
private theorem p1_48 : sumCost b1 256 48 ≤ 808464 :=
  append_part (k:=32) (j:=16) (v:=641004) (w:=167460) p1_32 (by decide +kernel)
private theorem p1_64 : sumCost b1 256 64 ≤ 859931 :=
  append_part (k:=48) (j:=16) (v:=808464) (w:=51467) p1_48 (by decide +kernel)
private theorem p1_80 : sumCost b1 256 80 ≤ 874201 :=
  append_part (k:=64) (j:=16) (v:=859931) (w:=14270) p1_64 (by decide +kernel)
private theorem p1_96 : sumCost b1 256 96 ≤ 877780 :=
  append_part (k:=80) (j:=16) (v:=874201) (w:=3579) p1_80 (by decide +kernel)
private theorem p1_112 : sumCost b1 256 112 ≤ 878595 :=
  append_part (k:=96) (j:=16) (v:=877780) (w:=815) p1_96 (by decide +kernel)
private theorem p1_128 : sumCost b1 256 128 ≤ 878768 :=
  append_part (k:=112) (j:=16) (v:=878595) (w:=173) p1_112 (by decide +kernel)
private theorem p1_144 : sumCost b1 256 144 ≤ 878809 :=
  append_part (k:=128) (j:=16) (v:=878768) (w:=41) p1_128 (by decide +kernel)
private theorem p1_160 : sumCost b1 256 160 ≤ 878827 :=
  append_part (k:=144) (j:=16) (v:=878809) (w:=18) p1_144 (by decide +kernel)
private theorem p1_176 : sumCost b1 256 176 ≤ 878845 :=
  append_part (k:=160) (j:=16) (v:=878827) (w:=18) p1_160 (by decide +kernel)
private theorem p1_192 : sumCost b1 256 192 ≤ 878863 :=
  append_part (k:=176) (j:=16) (v:=878845) (w:=18) p1_176 (by decide +kernel)
private theorem p1_208 : sumCost b1 256 208 ≤ 878881 :=
  append_part (k:=192) (j:=16) (v:=878863) (w:=18) p1_192 (by decide +kernel)
private theorem p1_224 : sumCost b1 256 224 ≤ 878899 :=
  append_part (k:=208) (j:=16) (v:=878881) (w:=18) p1_208 (by decide +kernel)
private theorem p1_240 : sumCost b1 256 240 ≤ 878917 :=
  append_part (k:=224) (j:=16) (v:=878899) (w:=18) p1_224 (by decide +kernel)
private theorem p1_256 : sumCost b1 256 256 ≤ 878935 :=
  append_part (k:=240) (j:=16) (v:=878917) (w:=18) p1_240 (by decide +kernel)
private theorem p1_257 : sumCost b1 256 257 ≤ 878979 :=
  append_part (k:=256) (j:=1) (v:=878935) (w:=44) p1_256 (by decide +kernel)
theorem outerChord1 : Covered 1.325 1.353907 (1/6) 0.172396 :=
  single _ _ _ _ 9.72 5.467 256 (by decide +kernel) (by decide) (lt_of_le_of_lt p1_257 (by decide))

private abbrev b2 : Box := ⟨⟨1.325,1.353907⟩,⟨0.172396,0.178125⟩,9.629,5.467⟩
private theorem p2_16 : sumCost b2 256 16 ≤ 294456 :=
  append_part (k:=0) (j:=16) (v:=0) (w:=294456) (by decide +kernel) (by decide +kernel)
private theorem p2_32 : sumCost b2 256 32 ≤ 611722 :=
  append_part (k:=16) (j:=16) (v:=294456) (w:=317266) p2_16 (by decide +kernel)
private theorem p2_48 : sumCost b2 256 48 ≤ 775917 :=
  append_part (k:=32) (j:=16) (v:=611722) (w:=164195) p2_32 (by decide +kernel)
private theorem p2_64 : sumCost b2 256 64 ≤ 827815 :=
  append_part (k:=48) (j:=16) (v:=775917) (w:=51898) p2_48 (by decide +kernel)
private theorem p2_80 : sumCost b2 256 80 ≤ 842784 :=
  append_part (k:=64) (j:=16) (v:=827815) (w:=14969) p2_64 (by decide +kernel)
private theorem p2_96 : sumCost b2 256 96 ≤ 846717 :=
  append_part (k:=80) (j:=16) (v:=842784) (w:=3933) p2_80 (by decide +kernel)
private theorem p2_112 : sumCost b2 256 112 ≤ 847663 :=
  append_part (k:=96) (j:=16) (v:=846717) (w:=946) p2_96 (by decide +kernel)
private theorem p2_128 : sumCost b2 256 128 ≤ 847874 :=
  append_part (k:=112) (j:=16) (v:=847663) (w:=211) p2_112 (by decide +kernel)
private theorem p2_144 : sumCost b2 256 144 ≤ 847924 :=
  append_part (k:=128) (j:=16) (v:=847874) (w:=50) p2_128 (by decide +kernel)
private theorem p2_160 : sumCost b2 256 160 ≤ 847942 :=
  append_part (k:=144) (j:=16) (v:=847924) (w:=18) p2_144 (by decide +kernel)
private theorem p2_176 : sumCost b2 256 176 ≤ 847960 :=
  append_part (k:=160) (j:=16) (v:=847942) (w:=18) p2_160 (by decide +kernel)
private theorem p2_192 : sumCost b2 256 192 ≤ 847978 :=
  append_part (k:=176) (j:=16) (v:=847960) (w:=18) p2_176 (by decide +kernel)
private theorem p2_208 : sumCost b2 256 208 ≤ 847996 :=
  append_part (k:=192) (j:=16) (v:=847978) (w:=18) p2_192 (by decide +kernel)
private theorem p2_224 : sumCost b2 256 224 ≤ 848014 :=
  append_part (k:=208) (j:=16) (v:=847996) (w:=18) p2_208 (by decide +kernel)
private theorem p2_240 : sumCost b2 256 240 ≤ 848032 :=
  append_part (k:=224) (j:=16) (v:=848014) (w:=18) p2_224 (by decide +kernel)
private theorem p2_256 : sumCost b2 256 256 ≤ 848050 :=
  append_part (k:=240) (j:=16) (v:=848032) (w:=18) p2_240 (by decide +kernel)
private theorem p2_257 : sumCost b2 256 257 ≤ 848094 :=
  append_part (k:=256) (j:=1) (v:=848050) (w:=44) p2_256 (by decide +kernel)
theorem outerChord2 : Covered 1.325 1.353907 0.172396 0.178125 :=
  single _ _ _ _ 9.629 5.467 256 (by decide +kernel) (by decide) (lt_of_le_of_lt p2_257 (by decide))

private abbrev b3 : Box := ⟨⟨1.353907,1.382813⟩,⟨(1/6),0.178125⟩,9.71,4.973⟩
private theorem p3_16 : sumCost b3 256 16 ≤ 295765 :=
  append_part (k:=0) (j:=16) (v:=0) (w:=295765) (by decide +kernel) (by decide +kernel)
private theorem p3_32 : sumCost b3 256 32 ≤ 615427 :=
  append_part (k:=16) (j:=16) (v:=295765) (w:=319662) p3_16 (by decide +kernel)
private theorem p3_48 : sumCost b3 256 48 ≤ 776358 :=
  append_part (k:=32) (j:=16) (v:=615427) (w:=160931) p3_32 (by decide +kernel)
private theorem p3_64 : sumCost b3 256 64 ≤ 826250 :=
  append_part (k:=48) (j:=16) (v:=776358) (w:=49892) p3_48 (by decide +kernel)
private theorem p3_80 : sumCost b3 256 80 ≤ 840331 :=
  append_part (k:=64) (j:=16) (v:=826250) (w:=14081) p3_64 (by decide +kernel)
private theorem p3_96 : sumCost b3 256 96 ≤ 843950 :=
  append_part (k:=80) (j:=16) (v:=840331) (w:=3619) p3_80 (by decide +kernel)
private theorem p3_112 : sumCost b3 256 112 ≤ 844800 :=
  append_part (k:=96) (j:=16) (v:=843950) (w:=850) p3_96 (by decide +kernel)
private theorem p3_128 : sumCost b3 256 128 ≤ 844988 :=
  append_part (k:=112) (j:=16) (v:=844800) (w:=188) p3_112 (by decide +kernel)
private theorem p3_144 : sumCost b3 256 144 ≤ 845033 :=
  append_part (k:=128) (j:=16) (v:=844988) (w:=45) p3_128 (by decide +kernel)
private theorem p3_160 : sumCost b3 256 160 ≤ 845051 :=
  append_part (k:=144) (j:=16) (v:=845033) (w:=18) p3_144 (by decide +kernel)
private theorem p3_176 : sumCost b3 256 176 ≤ 845069 :=
  append_part (k:=160) (j:=16) (v:=845051) (w:=18) p3_160 (by decide +kernel)
private theorem p3_192 : sumCost b3 256 192 ≤ 845087 :=
  append_part (k:=176) (j:=16) (v:=845069) (w:=18) p3_176 (by decide +kernel)
private theorem p3_208 : sumCost b3 256 208 ≤ 845105 :=
  append_part (k:=192) (j:=16) (v:=845087) (w:=18) p3_192 (by decide +kernel)
private theorem p3_224 : sumCost b3 256 224 ≤ 845123 :=
  append_part (k:=208) (j:=16) (v:=845105) (w:=18) p3_208 (by decide +kernel)
private theorem p3_240 : sumCost b3 256 240 ≤ 845141 :=
  append_part (k:=224) (j:=16) (v:=845123) (w:=18) p3_224 (by decide +kernel)
private theorem p3_256 : sumCost b3 256 256 ≤ 845159 :=
  append_part (k:=240) (j:=16) (v:=845141) (w:=18) p3_240 (by decide +kernel)
private theorem p3_257 : sumCost b3 256 257 ≤ 845203 :=
  append_part (k:=256) (j:=1) (v:=845159) (w:=44) p3_256 (by decide +kernel)
theorem outerChord3 : Covered 1.353907 1.382813 (1/6) 0.178125 :=
  single _ _ _ _ 9.71 4.973 256 (by decide +kernel) (by decide) (lt_of_le_of_lt p3_257 (by decide))

private abbrev b4 : Box := ⟨⟨1.325,1.353907⟩,⟨0.178125,0.189583⟩,9.455,5.467⟩
private theorem p4_16 : sumCost b4 256 16 ≤ 289547 :=
  append_part (k:=0) (j:=16) (v:=0) (w:=289547) (by decide +kernel) (by decide +kernel)
private theorem p4_32 : sumCost b4 256 32 ≤ 596035 :=
  append_part (k:=16) (j:=16) (v:=289547) (w:=306488) p4_16 (by decide +kernel)
private theorem p4_48 : sumCost b4 256 48 ≤ 768722 :=
  append_part (k:=32) (j:=16) (v:=596035) (w:=172687) p4_32 (by decide +kernel)
private theorem p4_64 : sumCost b4 256 64 ≤ 826913 :=
  append_part (k:=48) (j:=16) (v:=768722) (w:=58191) p4_48 (by decide +kernel)
private theorem p4_80 : sumCost b4 256 80 ≤ 845056 :=
  append_part (k:=64) (j:=16) (v:=826913) (w:=18143) p4_64 (by decide +kernel)
private theorem p4_96 : sumCost b4 256 96 ≤ 850262 :=
  append_part (k:=80) (j:=16) (v:=845056) (w:=5206) p4_80 (by decide +kernel)
private theorem p4_112 : sumCost b4 256 112 ≤ 851635 :=
  append_part (k:=96) (j:=16) (v:=850262) (w:=1373) p4_96 (by decide +kernel)
private theorem p4_128 : sumCost b4 256 128 ≤ 851972 :=
  append_part (k:=112) (j:=16) (v:=851635) (w:=337) p4_112 (by decide +kernel)
private theorem p4_144 : sumCost b4 256 144 ≤ 852053 :=
  append_part (k:=128) (j:=16) (v:=851972) (w:=81) p4_128 (by decide +kernel)
private theorem p4_160 : sumCost b4 256 160 ≤ 852077 :=
  append_part (k:=144) (j:=16) (v:=852053) (w:=24) p4_144 (by decide +kernel)
private theorem p4_176 : sumCost b4 256 176 ≤ 852095 :=
  append_part (k:=160) (j:=16) (v:=852077) (w:=18) p4_160 (by decide +kernel)
private theorem p4_192 : sumCost b4 256 192 ≤ 852113 :=
  append_part (k:=176) (j:=16) (v:=852095) (w:=18) p4_176 (by decide +kernel)
private theorem p4_208 : sumCost b4 256 208 ≤ 852131 :=
  append_part (k:=192) (j:=16) (v:=852113) (w:=18) p4_192 (by decide +kernel)
private theorem p4_224 : sumCost b4 256 224 ≤ 852149 :=
  append_part (k:=208) (j:=16) (v:=852131) (w:=18) p4_208 (by decide +kernel)
private theorem p4_240 : sumCost b4 256 240 ≤ 852167 :=
  append_part (k:=224) (j:=16) (v:=852149) (w:=18) p4_224 (by decide +kernel)
private theorem p4_256 : sumCost b4 256 256 ≤ 852185 :=
  append_part (k:=240) (j:=16) (v:=852167) (w:=18) p4_240 (by decide +kernel)
private theorem p4_257 : sumCost b4 256 257 ≤ 852229 :=
  append_part (k:=256) (j:=1) (v:=852185) (w:=44) p4_256 (by decide +kernel)
theorem outerChord4 : Covered 1.325 1.353907 0.178125 0.189583 :=
  single _ _ _ _ 9.455 5.467 256 (by decide +kernel) (by decide) (lt_of_le_of_lt p4_257 (by decide))

private abbrev b5 : Box := ⟨⟨1.353907,1.382813⟩,⟨0.178125,0.189583⟩,9.539,4.973⟩
private theorem p5_16 : sumCost b5 128 16 ≤ 635024 :=
  append_part (k:=0) (j:=16) (v:=0) (w:=635024) (by decide +kernel) (by decide +kernel)
private theorem p5_32 : sumCost b5 128 32 ≤ 860797 :=
  append_part (k:=16) (j:=16) (v:=635024) (w:=225773) p5_16 (by decide +kernel)
private theorem p5_48 : sumCost b5 128 48 ≤ 882823 :=
  append_part (k:=32) (j:=16) (v:=860797) (w:=22026) p5_32 (by decide +kernel)
private theorem p5_64 : sumCost b5 128 64 ≤ 884392 :=
  append_part (k:=48) (j:=16) (v:=882823) (w:=1569) p5_48 (by decide +kernel)
private theorem p5_80 : sumCost b5 128 80 ≤ 884482 :=
  append_part (k:=64) (j:=16) (v:=884392) (w:=90) p5_64 (by decide +kernel)
private theorem p5_96 : sumCost b5 128 96 ≤ 884500 :=
  append_part (k:=80) (j:=16) (v:=884482) (w:=18) p5_80 (by decide +kernel)
private theorem p5_112 : sumCost b5 128 112 ≤ 884518 :=
  append_part (k:=96) (j:=16) (v:=884500) (w:=18) p5_96 (by decide +kernel)
private theorem p5_128 : sumCost b5 128 128 ≤ 884536 :=
  append_part (k:=112) (j:=16) (v:=884518) (w:=18) p5_112 (by decide +kernel)
private theorem p5_129 : sumCost b5 128 129 ≤ 884580 :=
  append_part (k:=128) (j:=1) (v:=884536) (w:=44) p5_128 (by decide +kernel)
theorem outerChord5 : Covered 1.353907 1.382813 0.178125 0.189583 :=
  single _ _ _ _ 9.539 4.973 128 (by decide +kernel) (by decide) (lt_of_le_of_lt p5_129 (by decide))


end Borcea.OuterChord
