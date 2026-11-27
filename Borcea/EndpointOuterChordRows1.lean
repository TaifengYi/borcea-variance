import Borcea.EndpointOuterChordGrid

namespace Borcea.OuterChord
set_option maxRecDepth 120000
set_option maxHeartbeats 0

private abbrev b6 : Box := ⟨⟨1.382813,1.440625⟩,⟨(1/6),0.178125⟩,9.579,4.611⟩
private theorem p6_16 : sumCost b6 256 16 ≤ 293197 :=
  append_part (k:=0) (j:=16) (v:=0) (w:=293197) (by decide +kernel) (by decide +kernel)
private theorem p6_32 : sumCost b6 256 32 ≤ 606462 :=
  append_part (k:=16) (j:=16) (v:=293197) (w:=313265) p6_16 (by decide +kernel)
private theorem p6_48 : sumCost b6 256 48 ≤ 766419 :=
  append_part (k:=32) (j:=16) (v:=606462) (w:=159957) p6_32 (by decide +kernel)
private theorem p6_64 : sumCost b6 256 64 ≤ 816337 :=
  append_part (k:=48) (j:=16) (v:=766419) (w:=49918) p6_48 (by decide +kernel)
private theorem p6_80 : sumCost b6 256 80 ≤ 830555 :=
  append_part (k:=64) (j:=16) (v:=816337) (w:=14218) p6_64 (by decide +kernel)
private theorem p6_96 : sumCost b6 256 96 ≤ 834246 :=
  append_part (k:=80) (j:=16) (v:=830555) (w:=3691) p6_80 (by decide +kernel)
private theorem p6_112 : sumCost b6 256 112 ≤ 835124 :=
  append_part (k:=96) (j:=16) (v:=834246) (w:=878) p6_96 (by decide +kernel)
private theorem p6_128 : sumCost b6 256 128 ≤ 835322 :=
  append_part (k:=112) (j:=16) (v:=835124) (w:=198) p6_112 (by decide +kernel)
private theorem p6_144 : sumCost b6 256 144 ≤ 835369 :=
  append_part (k:=128) (j:=16) (v:=835322) (w:=47) p6_128 (by decide +kernel)
private theorem p6_160 : sumCost b6 256 160 ≤ 835387 :=
  append_part (k:=144) (j:=16) (v:=835369) (w:=18) p6_144 (by decide +kernel)
private theorem p6_176 : sumCost b6 256 176 ≤ 835405 :=
  append_part (k:=160) (j:=16) (v:=835387) (w:=18) p6_160 (by decide +kernel)
private theorem p6_192 : sumCost b6 256 192 ≤ 835423 :=
  append_part (k:=176) (j:=16) (v:=835405) (w:=18) p6_176 (by decide +kernel)
private theorem p6_208 : sumCost b6 256 208 ≤ 835441 :=
  append_part (k:=192) (j:=16) (v:=835423) (w:=18) p6_192 (by decide +kernel)
private theorem p6_224 : sumCost b6 256 224 ≤ 835459 :=
  append_part (k:=208) (j:=16) (v:=835441) (w:=18) p6_208 (by decide +kernel)
private theorem p6_240 : sumCost b6 256 240 ≤ 835477 :=
  append_part (k:=224) (j:=16) (v:=835459) (w:=18) p6_224 (by decide +kernel)
private theorem p6_256 : sumCost b6 256 256 ≤ 835495 :=
  append_part (k:=240) (j:=16) (v:=835477) (w:=18) p6_240 (by decide +kernel)
private theorem p6_257 : sumCost b6 256 257 ≤ 835539 :=
  append_part (k:=256) (j:=1) (v:=835495) (w:=44) p6_256 (by decide +kernel)
theorem outerChord6 : Covered 1.382813 1.440625 (1/6) 0.178125 :=
  single _ _ _ _ 9.579 4.611 256 (by decide +kernel) (by decide) (lt_of_le_of_lt p6_257 (by decide))

private abbrev b7 : Box := ⟨⟨1.382813,1.440625⟩,⟨0.178125,0.189583⟩,9.412,4.611⟩
private theorem p7_16 : sumCost b7 128 16 ≤ 625410 :=
  append_part (k:=0) (j:=16) (v:=0) (w:=625410) (by decide +kernel) (by decide +kernel)
private theorem p7_32 : sumCost b7 128 32 ≤ 849932 :=
  append_part (k:=16) (j:=16) (v:=625410) (w:=224522) p7_16 (by decide +kernel)
private theorem p7_48 : sumCost b7 128 48 ≤ 872170 :=
  append_part (k:=32) (j:=16) (v:=849932) (w:=22238) p7_32 (by decide +kernel)
private theorem p7_64 : sumCost b7 128 64 ≤ 873790 :=
  append_part (k:=48) (j:=16) (v:=872170) (w:=1620) p7_48 (by decide +kernel)
private theorem p7_80 : sumCost b7 128 80 ≤ 873882 :=
  append_part (k:=64) (j:=16) (v:=873790) (w:=92) p7_64 (by decide +kernel)
private theorem p7_96 : sumCost b7 128 96 ≤ 873900 :=
  append_part (k:=80) (j:=16) (v:=873882) (w:=18) p7_80 (by decide +kernel)
private theorem p7_112 : sumCost b7 128 112 ≤ 873918 :=
  append_part (k:=96) (j:=16) (v:=873900) (w:=18) p7_96 (by decide +kernel)
private theorem p7_128 : sumCost b7 128 128 ≤ 873936 :=
  append_part (k:=112) (j:=16) (v:=873918) (w:=18) p7_112 (by decide +kernel)
private theorem p7_129 : sumCost b7 128 129 ≤ 873980 :=
  append_part (k:=128) (j:=1) (v:=873936) (w:=44) p7_128 (by decide +kernel)
theorem outerChord7 : Covered 1.382813 1.440625 0.178125 0.189583 :=
  single _ _ _ _ 9.412 4.611 128 (by decide +kernel) (by decide) (lt_of_le_of_lt p7_129 (by decide))

private abbrev b8 : Box := ⟨⟨1.325,1.353907⟩,⟨0.189583,0.2125⟩,9.132,5.467⟩
private theorem p8_16 : sumCost b8 256 16 ≤ 280271 :=
  append_part (k:=0) (j:=16) (v:=0) (w:=280271) (by decide +kernel) (by decide +kernel)
private theorem p8_32 : sumCost b8 256 32 ≤ 562397 :=
  append_part (k:=16) (j:=16) (v:=280271) (w:=282126) p8_16 (by decide +kernel)
private theorem p8_48 : sumCost b8 256 48 ≤ 753663 :=
  append_part (k:=32) (j:=16) (v:=562397) (w:=191266) p8_32 (by decide +kernel)
private theorem p8_64 : sumCost b8 256 64 ≤ 826783 :=
  append_part (k:=48) (j:=16) (v:=753663) (w:=73120) p8_48 (by decide +kernel)
private theorem p8_80 : sumCost b8 256 80 ≤ 853330 :=
  append_part (k:=64) (j:=16) (v:=826783) (w:=26547) p8_64 (by decide +kernel)
private theorem p8_96 : sumCost b8 256 96 ≤ 862362 :=
  append_part (k:=80) (j:=16) (v:=853330) (w:=9032) p8_80 (by decide +kernel)
private theorem p8_112 : sumCost b8 256 112 ≤ 865220 :=
  append_part (k:=96) (j:=16) (v:=862362) (w:=2858) p8_96 (by decide +kernel)
private theorem p8_128 : sumCost b8 256 128 ≤ 866059 :=
  append_part (k:=112) (j:=16) (v:=865220) (w:=839) p8_112 (by decide +kernel)
private theorem p8_144 : sumCost b8 256 144 ≤ 866293 :=
  append_part (k:=128) (j:=16) (v:=866059) (w:=234) p8_128 (by decide +kernel)
private theorem p8_160 : sumCost b8 256 160 ≤ 866359 :=
  append_part (k:=144) (j:=16) (v:=866293) (w:=66) p8_144 (by decide +kernel)
private theorem p8_176 : sumCost b8 256 176 ≤ 866382 :=
  append_part (k:=160) (j:=16) (v:=866359) (w:=23) p8_160 (by decide +kernel)
private theorem p8_192 : sumCost b8 256 192 ≤ 866400 :=
  append_part (k:=176) (j:=16) (v:=866382) (w:=18) p8_176 (by decide +kernel)
private theorem p8_208 : sumCost b8 256 208 ≤ 866418 :=
  append_part (k:=192) (j:=16) (v:=866400) (w:=18) p8_192 (by decide +kernel)
private theorem p8_224 : sumCost b8 256 224 ≤ 866436 :=
  append_part (k:=208) (j:=16) (v:=866418) (w:=18) p8_208 (by decide +kernel)
private theorem p8_240 : sumCost b8 256 240 ≤ 866454 :=
  append_part (k:=224) (j:=16) (v:=866436) (w:=18) p8_224 (by decide +kernel)
private theorem p8_256 : sumCost b8 256 256 ≤ 866472 :=
  append_part (k:=240) (j:=16) (v:=866454) (w:=18) p8_240 (by decide +kernel)
private theorem p8_257 : sumCost b8 256 257 ≤ 866516 :=
  append_part (k:=256) (j:=1) (v:=866472) (w:=44) p8_256 (by decide +kernel)
theorem outerChord8 : Covered 1.325 1.353907 0.189583 0.2125 :=
  single _ _ _ _ 9.132 5.467 256 (by decide +kernel) (by decide) (lt_of_le_of_lt p8_257 (by decide))

private abbrev b9 : Box := ⟨⟨1.353907,1.382813⟩,⟨0.189583,0.2125⟩,9.221,4.973⟩
private theorem p9_16 : sumCost b9 256 16 ≤ 269906 :=
  append_part (k:=0) (j:=16) (v:=0) (w:=269906) (by decide +kernel) (by decide +kernel)
private theorem p9_32 : sumCost b9 256 32 ≤ 523629 :=
  append_part (k:=16) (j:=16) (v:=269906) (w:=253723) p9_16 (by decide +kernel)
private theorem p9_48 : sumCost b9 256 48 ≤ 692457 :=
  append_part (k:=32) (j:=16) (v:=523629) (w:=168828) p9_32 (by decide +kernel)
private theorem p9_64 : sumCost b9 256 64 ≤ 755294 :=
  append_part (k:=48) (j:=16) (v:=692457) (w:=62837) p9_48 (by decide +kernel)
private theorem p9_80 : sumCost b9 256 80 ≤ 777601 :=
  append_part (k:=64) (j:=16) (v:=755294) (w:=22307) p9_64 (by decide +kernel)
private theorem p9_96 : sumCost b9 256 96 ≤ 785060 :=
  append_part (k:=80) (j:=16) (v:=777601) (w:=7459) p9_80 (by decide +kernel)
private theorem p9_112 : sumCost b9 256 112 ≤ 787389 :=
  append_part (k:=96) (j:=16) (v:=785060) (w:=2329) p9_96 (by decide +kernel)
private theorem p9_128 : sumCost b9 256 128 ≤ 788068 :=
  append_part (k:=112) (j:=16) (v:=787389) (w:=679) p9_112 (by decide +kernel)
private theorem p9_144 : sumCost b9 256 144 ≤ 788255 :=
  append_part (k:=128) (j:=16) (v:=788068) (w:=187) p9_128 (by decide +kernel)
private theorem p9_160 : sumCost b9 256 160 ≤ 788309 :=
  append_part (k:=144) (j:=16) (v:=788255) (w:=54) p9_144 (by decide +kernel)
private theorem p9_176 : sumCost b9 256 176 ≤ 788329 :=
  append_part (k:=160) (j:=16) (v:=788309) (w:=20) p9_160 (by decide +kernel)
private theorem p9_192 : sumCost b9 256 192 ≤ 788347 :=
  append_part (k:=176) (j:=16) (v:=788329) (w:=18) p9_176 (by decide +kernel)
private theorem p9_208 : sumCost b9 256 208 ≤ 788365 :=
  append_part (k:=192) (j:=16) (v:=788347) (w:=18) p9_192 (by decide +kernel)
private theorem p9_224 : sumCost b9 256 224 ≤ 788383 :=
  append_part (k:=208) (j:=16) (v:=788365) (w:=18) p9_208 (by decide +kernel)
private theorem p9_240 : sumCost b9 256 240 ≤ 788401 :=
  append_part (k:=224) (j:=16) (v:=788383) (w:=18) p9_224 (by decide +kernel)
private theorem p9_256 : sumCost b9 256 256 ≤ 788419 :=
  append_part (k:=240) (j:=16) (v:=788401) (w:=18) p9_240 (by decide +kernel)
private theorem p9_257 : sumCost b9 256 257 ≤ 788463 :=
  append_part (k:=256) (j:=1) (v:=788419) (w:=44) p9_256 (by decide +kernel)
theorem outerChord9 : Covered 1.353907 1.382813 0.189583 0.2125 :=
  single _ _ _ _ 9.221 4.973 256 (by decide +kernel) (by decide) (lt_of_le_of_lt p9_257 (by decide))

private abbrev b10 : Box := ⟨⟨1.382813,1.440625⟩,⟨0.189583,0.2125⟩,9.102,4.611⟩
private theorem p10_16 : sumCost b10 128 16 ≤ 589108 :=
  append_part (k:=0) (j:=16) (v:=0) (w:=589108) (by decide +kernel) (by decide +kernel)
private theorem p10_32 : sumCost b10 128 32 ≤ 843341 :=
  append_part (k:=16) (j:=16) (v:=589108) (w:=254233) p10_16 (by decide +kernel)
private theorem p10_48 : sumCost b10 128 48 ≤ 876675 :=
  append_part (k:=32) (j:=16) (v:=843341) (w:=33334) p10_32 (by decide +kernel)
private theorem p10_64 : sumCost b10 128 64 ≤ 880116 :=
  append_part (k:=48) (j:=16) (v:=876675) (w:=3441) p10_48 (by decide +kernel)
private theorem p10_80 : sumCost b10 128 80 ≤ 880390 :=
  append_part (k:=64) (j:=16) (v:=880116) (w:=274) p10_64 (by decide +kernel)
private theorem p10_96 : sumCost b10 128 96 ≤ 880416 :=
  append_part (k:=80) (j:=16) (v:=880390) (w:=26) p10_80 (by decide +kernel)
private theorem p10_112 : sumCost b10 128 112 ≤ 880434 :=
  append_part (k:=96) (j:=16) (v:=880416) (w:=18) p10_96 (by decide +kernel)
private theorem p10_128 : sumCost b10 128 128 ≤ 880452 :=
  append_part (k:=112) (j:=16) (v:=880434) (w:=18) p10_112 (by decide +kernel)
private theorem p10_129 : sumCost b10 128 129 ≤ 880496 :=
  append_part (k:=128) (j:=1) (v:=880452) (w:=44) p10_128 (by decide +kernel)
theorem outerChord10 : Covered 1.382813 1.440625 0.189583 0.2125 :=
  single _ _ _ _ 9.102 4.611 128 (by decide +kernel) (by decide) (lt_of_le_of_lt p10_129 (by decide))


end Borcea.OuterChord
