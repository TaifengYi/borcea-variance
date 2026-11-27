import Borcea.EndpointOuterChordGrid

namespace Borcea.OuterChord
set_option maxRecDepth 120000
set_option maxHeartbeats 0

private abbrev b26 : Box := ⟨⟨1.440625,1.55625⟩,⟨0.304167,0.35⟩,7.529,4.028⟩
private theorem p26_16 : sumCost b26 256 16 ≤ 172319 :=
  append_part (k:=0) (j:=16) (v:=0) (w:=172319) (by decide +kernel) (by decide +kernel)
private theorem p26_32 : sumCost b26 256 32 ≤ 240270 :=
  append_part (k:=16) (j:=16) (v:=172319) (w:=67951) p26_16 (by decide +kernel)
private theorem p26_48 : sumCost b26 256 48 ≤ 271350 :=
  append_part (k:=32) (j:=16) (v:=240270) (w:=31080) p26_32 (by decide +kernel)
private theorem p26_64 : sumCost b26 256 64 ≤ 304989 :=
  append_part (k:=48) (j:=16) (v:=271350) (w:=33639) p26_48 (by decide +kernel)
private theorem p26_80 : sumCost b26 256 80 ≤ 388280 :=
  append_part (k:=64) (j:=16) (v:=304989) (w:=83291) p26_64 (by decide +kernel)
private theorem p26_96 : sumCost b26 256 96 ≤ 488527 :=
  append_part (k:=80) (j:=16) (v:=388280) (w:=100247) p26_80 (by decide +kernel)
private theorem p26_112 : sumCost b26 256 112 ≤ 578908 :=
  append_part (k:=96) (j:=16) (v:=488527) (w:=90381) p26_96 (by decide +kernel)
private theorem p26_128 : sumCost b26 256 128 ≤ 658646 :=
  append_part (k:=112) (j:=16) (v:=578908) (w:=79738) p26_112 (by decide +kernel)
private theorem p26_144 : sumCost b26 256 144 ≤ 726496 :=
  append_part (k:=128) (j:=16) (v:=658646) (w:=67850) p26_128 (by decide +kernel)
private theorem p26_160 : sumCost b26 256 160 ≤ 781774 :=
  append_part (k:=144) (j:=16) (v:=726496) (w:=55278) p26_144 (by decide +kernel)
private theorem p26_176 : sumCost b26 256 176 ≤ 824424 :=
  append_part (k:=160) (j:=16) (v:=781774) (w:=42650) p26_160 (by decide +kernel)
private theorem p26_192 : sumCost b26 256 192 ≤ 846754 :=
  append_part (k:=176) (j:=16) (v:=824424) (w:=22330) p26_176 (by decide +kernel)
private theorem p26_208 : sumCost b26 256 208 ≤ 853631 :=
  append_part (k:=192) (j:=16) (v:=846754) (w:=6877) p26_192 (by decide +kernel)
private theorem p26_224 : sumCost b26 256 224 ≤ 855306 :=
  append_part (k:=208) (j:=16) (v:=853631) (w:=1675) p26_208 (by decide +kernel)
private theorem p26_240 : sumCost b26 256 240 ≤ 855675 :=
  append_part (k:=224) (j:=16) (v:=855306) (w:=369) p26_224 (by decide +kernel)
private theorem p26_256 : sumCost b26 256 256 ≤ 855754 :=
  append_part (k:=240) (j:=16) (v:=855675) (w:=79) p26_240 (by decide +kernel)
private theorem p26_257 : sumCost b26 256 257 ≤ 857179 :=
  append_part (k:=256) (j:=1) (v:=855754) (w:=1425) p26_256 (by decide +kernel)
theorem outerChord26 : Covered 1.440625 1.55625 0.304167 0.35 :=
  single _ _ _ _ 7.529 4.028 256 (by decide +kernel) (by decide) (lt_of_le_of_lt p26_257 (by decide))

private abbrev b27 : Box := ⟨⟨1.55625,1.671875⟩,⟨(1/6),0.2125⟩,8.936,3.087⟩
private theorem p27_16 : sumCost b27 256 16 ≤ 276824 :=
  append_part (k:=0) (j:=16) (v:=0) (w:=276824) (by decide +kernel) (by decide +kernel)
private theorem p27_32 : sumCost b27 256 32 ≤ 549309 :=
  append_part (k:=16) (j:=16) (v:=276824) (w:=272485) p27_16 (by decide +kernel)
private theorem p27_48 : sumCost b27 256 48 ≤ 724721 :=
  append_part (k:=32) (j:=16) (v:=549309) (w:=175412) p27_32 (by decide +kernel)
private theorem p27_64 : sumCost b27 256 64 ≤ 788832 :=
  append_part (k:=48) (j:=16) (v:=724721) (w:=64111) p27_48 (by decide +kernel)
private theorem p27_80 : sumCost b27 256 80 ≤ 811072 :=
  append_part (k:=64) (j:=16) (v:=788832) (w:=22240) p27_64 (by decide +kernel)
private theorem p27_96 : sumCost b27 256 96 ≤ 818316 :=
  append_part (k:=80) (j:=16) (v:=811072) (w:=7244) p27_80 (by decide +kernel)
private theorem p27_112 : sumCost b27 256 112 ≤ 820517 :=
  append_part (k:=96) (j:=16) (v:=818316) (w:=2201) p27_96 (by decide +kernel)
private theorem p27_128 : sumCost b27 256 128 ≤ 821141 :=
  append_part (k:=112) (j:=16) (v:=820517) (w:=624) p27_112 (by decide +kernel)
private theorem p27_144 : sumCost b27 256 144 ≤ 821310 :=
  append_part (k:=128) (j:=16) (v:=821141) (w:=169) p27_128 (by decide +kernel)
private theorem p27_160 : sumCost b27 256 160 ≤ 821360 :=
  append_part (k:=144) (j:=16) (v:=821310) (w:=50) p27_144 (by decide +kernel)
private theorem p27_176 : sumCost b27 256 176 ≤ 821379 :=
  append_part (k:=160) (j:=16) (v:=821360) (w:=19) p27_160 (by decide +kernel)
private theorem p27_192 : sumCost b27 256 192 ≤ 821397 :=
  append_part (k:=176) (j:=16) (v:=821379) (w:=18) p27_176 (by decide +kernel)
private theorem p27_208 : sumCost b27 256 208 ≤ 821415 :=
  append_part (k:=192) (j:=16) (v:=821397) (w:=18) p27_192 (by decide +kernel)
private theorem p27_224 : sumCost b27 256 224 ≤ 821433 :=
  append_part (k:=208) (j:=16) (v:=821415) (w:=18) p27_208 (by decide +kernel)
private theorem p27_240 : sumCost b27 256 240 ≤ 821451 :=
  append_part (k:=224) (j:=16) (v:=821433) (w:=18) p27_224 (by decide +kernel)
private theorem p27_256 : sumCost b27 256 256 ≤ 821469 :=
  append_part (k:=240) (j:=16) (v:=821451) (w:=18) p27_240 (by decide +kernel)
private theorem p27_257 : sumCost b27 256 257 ≤ 821513 :=
  append_part (k:=256) (j:=1) (v:=821469) (w:=44) p27_256 (by decide +kernel)
theorem outerChord27 : Covered 1.55625 1.671875 (1/6) 0.2125 :=
  single _ _ _ _ 8.936 3.087 256 (by decide +kernel) (by decide) (lt_of_le_of_lt p27_257 (by decide))

private abbrev b28 : Box := ⟨⟨1.671875,1.7875⟩,⟨(1/6),0.2125⟩,8.903,2.482⟩
private theorem p28_16 : sumCost b28 128 16 ≤ 541051 :=
  append_part (k:=0) (j:=16) (v:=0) (w:=541051) (by decide +kernel) (by decide +kernel)
private theorem p28_32 : sumCost b28 128 32 ≤ 748504 :=
  append_part (k:=16) (j:=16) (v:=541051) (w:=207453) p28_16 (by decide +kernel)
private theorem p28_48 : sumCost b28 128 48 ≤ 772716 :=
  append_part (k:=32) (j:=16) (v:=748504) (w:=24212) p28_32 (by decide +kernel)
private theorem p28_64 : sumCost b28 128 64 ≤ 774997 :=
  append_part (k:=48) (j:=16) (v:=772716) (w:=2281) p28_48 (by decide +kernel)
private theorem p28_80 : sumCost b28 128 80 ≤ 775168 :=
  append_part (k:=64) (j:=16) (v:=774997) (w:=171) p28_64 (by decide +kernel)
private theorem p28_96 : sumCost b28 128 96 ≤ 775189 :=
  append_part (k:=80) (j:=16) (v:=775168) (w:=21) p28_80 (by decide +kernel)
private theorem p28_112 : sumCost b28 128 112 ≤ 775207 :=
  append_part (k:=96) (j:=16) (v:=775189) (w:=18) p28_96 (by decide +kernel)
private theorem p28_128 : sumCost b28 128 128 ≤ 775225 :=
  append_part (k:=112) (j:=16) (v:=775207) (w:=18) p28_112 (by decide +kernel)
private theorem p28_129 : sumCost b28 128 129 ≤ 775269 :=
  append_part (k:=128) (j:=1) (v:=775225) (w:=44) p28_128 (by decide +kernel)
theorem outerChord28 : Covered 1.671875 1.7875 (1/6) 0.2125 :=
  single _ _ _ _ 8.903 2.482 128 (by decide +kernel) (by decide) (lt_of_le_of_lt p28_129 (by decide))

private abbrev b29 : Box := ⟨⟨1.55625,1.7875⟩,⟨0.2125,0.258333⟩,7.884,3.221⟩
private theorem p29_16 : sumCost b29 128 16 ≤ 484985 :=
  append_part (k:=0) (j:=16) (v:=0) (w:=484985) (by decide +kernel) (by decide +kernel)
private theorem p29_32 : sumCost b29 128 32 ≤ 777706 :=
  append_part (k:=16) (j:=16) (v:=484985) (w:=292721) p29_16 (by decide +kernel)
private theorem p29_48 : sumCost b29 128 48 ≤ 860784 :=
  append_part (k:=32) (j:=16) (v:=777706) (w:=83078) p29_32 (by decide +kernel)
private theorem p29_64 : sumCost b29 128 64 ≤ 879185 :=
  append_part (k:=48) (j:=16) (v:=860784) (w:=18401) p29_48 (by decide +kernel)
private theorem p29_80 : sumCost b29 128 80 ≤ 882470 :=
  append_part (k:=64) (j:=16) (v:=879185) (w:=3285) p29_64 (by decide +kernel)
private theorem p29_96 : sumCost b29 128 96 ≤ 882942 :=
  append_part (k:=80) (j:=16) (v:=882470) (w:=472) p29_80 (by decide +kernel)
private theorem p29_112 : sumCost b29 128 112 ≤ 882996 :=
  append_part (k:=96) (j:=16) (v:=882942) (w:=54) p29_96 (by decide +kernel)
private theorem p29_128 : sumCost b29 128 128 ≤ 883014 :=
  append_part (k:=112) (j:=16) (v:=882996) (w:=18) p29_112 (by decide +kernel)
private theorem p29_129 : sumCost b29 128 129 ≤ 883058 :=
  append_part (k:=128) (j:=1) (v:=883014) (w:=44) p29_128 (by decide +kernel)
theorem outerChord29 : Covered 1.55625 1.7875 0.2125 0.258333 :=
  single _ _ _ _ 7.884 3.221 128 (by decide +kernel) (by decide) (lt_of_le_of_lt p29_129 (by decide))

private abbrev b30 : Box := ⟨⟨1.55625,1.671875⟩,⟨0.258333,0.35⟩,7.668,3.087⟩
private theorem p30_16 : sumCost b30 256 16 ≤ 190179 :=
  append_part (k:=0) (j:=16) (v:=0) (w:=190179) (by decide +kernel) (by decide +kernel)
private theorem p30_32 : sumCost b30 256 32 ≤ 281837 :=
  append_part (k:=16) (j:=16) (v:=190179) (w:=91658) p30_16 (by decide +kernel)
private theorem p30_48 : sumCost b30 256 48 ≤ 334476 :=
  append_part (k:=32) (j:=16) (v:=281837) (w:=52639) p30_32 (by decide +kernel)
private theorem p30_64 : sumCost b30 256 64 ≤ 406285 :=
  append_part (k:=48) (j:=16) (v:=334476) (w:=71809) p30_48 (by decide +kernel)
private theorem p30_80 : sumCost b30 256 80 ≤ 513111 :=
  append_part (k:=64) (j:=16) (v:=406285) (w:=106826) p30_64 (by decide +kernel)
private theorem p30_96 : sumCost b30 256 96 ≤ 600922 :=
  append_part (k:=80) (j:=16) (v:=513111) (w:=87811) p30_80 (by decide +kernel)
private theorem p30_112 : sumCost b30 256 112 ≤ 673160 :=
  append_part (k:=96) (j:=16) (v:=600922) (w:=72238) p30_96 (by decide +kernel)
private theorem p30_128 : sumCost b30 256 128 ≤ 731394 :=
  append_part (k:=112) (j:=16) (v:=673160) (w:=58234) p30_112 (by decide +kernel)
private theorem p30_144 : sumCost b30 256 144 ≤ 776801 :=
  append_part (k:=128) (j:=16) (v:=731394) (w:=45407) p30_128 (by decide +kernel)
private theorem p30_160 : sumCost b30 256 160 ≤ 810820 :=
  append_part (k:=144) (j:=16) (v:=776801) (w:=34019) p30_144 (by decide +kernel)
private theorem p30_176 : sumCost b30 256 176 ≤ 835242 :=
  append_part (k:=160) (j:=16) (v:=810820) (w:=24422) p30_160 (by decide +kernel)
private theorem p30_192 : sumCost b30 256 192 ≤ 852011 :=
  append_part (k:=176) (j:=16) (v:=835242) (w:=16769) p30_176 (by decide +kernel)
private theorem p30_208 : sumCost b30 256 208 ≤ 860592 :=
  append_part (k:=192) (j:=16) (v:=852011) (w:=8581) p30_192 (by decide +kernel)
private theorem p30_224 : sumCost b30 256 224 ≤ 863210 :=
  append_part (k:=208) (j:=16) (v:=860592) (w:=2618) p30_208 (by decide +kernel)
private theorem p30_240 : sumCost b30 256 240 ≤ 863821 :=
  append_part (k:=224) (j:=16) (v:=863210) (w:=611) p30_224 (by decide +kernel)
private theorem p30_256 : sumCost b30 256 256 ≤ 863957 :=
  append_part (k:=240) (j:=16) (v:=863821) (w:=136) p30_240 (by decide +kernel)
private theorem p30_257 : sumCost b30 256 257 ≤ 866638 :=
  append_part (k:=256) (j:=1) (v:=863957) (w:=2681) p30_256 (by decide +kernel)
theorem outerChord30 : Covered 1.55625 1.671875 0.258333 0.35 :=
  single _ _ _ _ 7.668 3.087 256 (by decide +kernel) (by decide) (lt_of_le_of_lt p30_257 (by decide))


end Borcea.OuterChord
