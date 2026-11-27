import Borcea.EndpointOuterChordGrid

namespace Borcea.OuterChord
set_option maxRecDepth 120000
set_option maxHeartbeats 0

private abbrev b31 : Box := ⟨⟨1.671875,1.7875⟩,⟨0.258333,0.35⟩,7.69,2.482⟩
private theorem p31_16 : sumCost b31 128 16 ≤ 285837 :=
  append_part (k:=0) (j:=16) (v:=0) (w:=285837) (by decide +kernel) (by decide +kernel)
private theorem p31_32 : sumCost b31 128 32 ≤ 359689 :=
  append_part (k:=16) (j:=16) (v:=285837) (w:=73852) p31_16 (by decide +kernel)
private theorem p31_48 : sumCost b31 128 48 ≤ 491265 :=
  append_part (k:=32) (j:=16) (v:=359689) (w:=131576) p31_32 (by decide +kernel)
private theorem p31_64 : sumCost b31 128 64 ≤ 580539 :=
  append_part (k:=48) (j:=16) (v:=491265) (w:=89274) p31_48 (by decide +kernel)
private theorem p31_80 : sumCost b31 128 80 ≤ 634584 :=
  append_part (k:=64) (j:=16) (v:=580539) (w:=54045) p31_64 (by decide +kernel)
private theorem p31_96 : sumCost b31 128 96 ≤ 662819 :=
  append_part (k:=80) (j:=16) (v:=634584) (w:=28235) p31_80 (by decide +kernel)
private theorem p31_112 : sumCost b31 128 112 ≤ 674021 :=
  append_part (k:=96) (j:=16) (v:=662819) (w:=11202) p31_96 (by decide +kernel)
private theorem p31_128 : sumCost b31 128 128 ≤ 675269 :=
  append_part (k:=112) (j:=16) (v:=674021) (w:=1248) p31_112 (by decide +kernel)
private theorem p31_129 : sumCost b31 128 129 ≤ 680084 :=
  append_part (k:=128) (j:=1) (v:=675269) (w:=4815) p31_128 (by decide +kernel)
theorem outerChord31 : Covered 1.671875 1.7875 0.258333 0.35 :=
  single _ _ _ _ 7.69 2.482 128 (by decide +kernel) (by decide) (lt_of_le_of_lt p31_129 (by decide))

private abbrev b32 : Box := ⟨⟨1.7875,2.01875⟩,⟨(1/6),0.2125⟩,8.325,2.145⟩
private theorem p32_16 : sumCost b32 128 16 ≤ 541349 :=
  append_part (k:=0) (j:=16) (v:=0) (w:=541349) (by decide +kernel) (by decide +kernel)
private theorem p32_32 : sumCost b32 128 32 ≤ 773664 :=
  append_part (k:=16) (j:=16) (v:=541349) (w:=232315) p32_16 (by decide +kernel)
private theorem p32_48 : sumCost b32 128 48 ≤ 804658 :=
  append_part (k:=32) (j:=16) (v:=773664) (w:=30994) p32_32 (by decide +kernel)
private theorem p32_64 : sumCost b32 128 64 ≤ 807952 :=
  append_part (k:=48) (j:=16) (v:=804658) (w:=3294) p32_48 (by decide +kernel)
private theorem p32_80 : sumCost b32 128 80 ≤ 808228 :=
  append_part (k:=64) (j:=16) (v:=807952) (w:=276) p32_64 (by decide +kernel)
private theorem p32_96 : sumCost b32 128 96 ≤ 808256 :=
  append_part (k:=80) (j:=16) (v:=808228) (w:=28) p32_80 (by decide +kernel)
private theorem p32_112 : sumCost b32 128 112 ≤ 808274 :=
  append_part (k:=96) (j:=16) (v:=808256) (w:=18) p32_96 (by decide +kernel)
private theorem p32_128 : sumCost b32 128 128 ≤ 808292 :=
  append_part (k:=112) (j:=16) (v:=808274) (w:=18) p32_112 (by decide +kernel)
private theorem p32_129 : sumCost b32 128 129 ≤ 808336 :=
  append_part (k:=128) (j:=1) (v:=808292) (w:=44) p32_128 (by decide +kernel)
theorem outerChord32 : Covered 1.7875 2.01875 (1/6) 0.2125 :=
  single _ _ _ _ 8.325 2.145 128 (by decide +kernel) (by decide) (lt_of_le_of_lt p32_129 (by decide))

private abbrev b33 : Box := ⟨⟨1.7875,2.01875⟩,⟨0.2125,0.258333⟩,7.885,2.145⟩
private theorem p33_16 : sumCost b33 64 16 ≤ 703364 :=
  append_part (k:=0) (j:=16) (v:=0) (w:=703364) (by decide +kernel) (by decide +kernel)
private theorem p33_32 : sumCost b33 64 32 ≤ 765131 :=
  append_part (k:=16) (j:=16) (v:=703364) (w:=61767) p33_16 (by decide +kernel)
private theorem p33_48 : sumCost b33 64 48 ≤ 767334 :=
  append_part (k:=32) (j:=16) (v:=765131) (w:=2203) p33_32 (by decide +kernel)
private theorem p33_64 : sumCost b33 64 64 ≤ 767380 :=
  append_part (k:=48) (j:=16) (v:=767334) (w:=46) p33_48 (by decide +kernel)
private theorem p33_65 : sumCost b33 64 65 ≤ 767424 :=
  append_part (k:=64) (j:=1) (v:=767380) (w:=44) p33_64 (by decide +kernel)
theorem outerChord33 : Covered 1.7875 2.01875 0.2125 0.258333 :=
  single _ _ _ _ 7.885 2.145 64 (by decide +kernel) (by decide) (lt_of_le_of_lt p33_65 (by decide))

private abbrev b34 : Box := ⟨⟨2.01875,2.25⟩,⟨(1/6),0.258333⟩,7.699,1.581⟩
private theorem p34_16 : sumCost b34 128 16 ≤ 491973 :=
  append_part (k:=0) (j:=16) (v:=0) (w:=491973) (by decide +kernel) (by decide +kernel)
private theorem p34_32 : sumCost b34 128 32 ≤ 762210 :=
  append_part (k:=16) (j:=16) (v:=491973) (w:=270237) p34_16 (by decide +kernel)
private theorem p34_48 : sumCost b34 128 48 ≤ 825057 :=
  append_part (k:=32) (j:=16) (v:=762210) (w:=62847) p34_32 (by decide +kernel)
private theorem p34_64 : sumCost b34 128 64 ≤ 836941 :=
  append_part (k:=48) (j:=16) (v:=825057) (w:=11884) p34_48 (by decide +kernel)
private theorem p34_80 : sumCost b34 128 80 ≤ 838786 :=
  append_part (k:=64) (j:=16) (v:=836941) (w:=1845) p34_64 (by decide +kernel)
private theorem p34_96 : sumCost b34 128 96 ≤ 839027 :=
  append_part (k:=80) (j:=16) (v:=838786) (w:=241) p34_80 (by decide +kernel)
private theorem p34_112 : sumCost b34 128 112 ≤ 839062 :=
  append_part (k:=96) (j:=16) (v:=839027) (w:=35) p34_96 (by decide +kernel)
private theorem p34_128 : sumCost b34 128 128 ≤ 839080 :=
  append_part (k:=112) (j:=16) (v:=839062) (w:=18) p34_112 (by decide +kernel)
private theorem p34_129 : sumCost b34 128 129 ≤ 839124 :=
  append_part (k:=128) (j:=1) (v:=839080) (w:=44) p34_128 (by decide +kernel)
theorem outerChord34 : Covered 2.01875 2.25 (1/6) 0.258333 :=
  single _ _ _ _ 7.699 1.581 128 (by decide +kernel) (by decide) (lt_of_le_of_lt p34_129 (by decide))

private abbrev b35 : Box := ⟨⟨1.7875,2.01875⟩,⟨0.258333,0.35⟩,7.181,2.145⟩
private theorem p35_16 : sumCost b35 128 16 ≤ 286819 :=
  append_part (k:=0) (j:=16) (v:=0) (w:=286819) (by decide +kernel) (by decide +kernel)
private theorem p35_32 : sumCost b35 128 32 ≤ 361847 :=
  append_part (k:=16) (j:=16) (v:=286819) (w:=75028) p35_16 (by decide +kernel)
private theorem p35_48 : sumCost b35 128 48 ≤ 525831 :=
  append_part (k:=32) (j:=16) (v:=361847) (w:=163984) p35_32 (by decide +kernel)
private theorem p35_64 : sumCost b35 128 64 ≤ 647671 :=
  append_part (k:=48) (j:=16) (v:=525831) (w:=121840) p35_48 (by decide +kernel)
private theorem p35_80 : sumCost b35 128 80 ≤ 723781 :=
  append_part (k:=64) (j:=16) (v:=647671) (w:=76110) p35_64 (by decide +kernel)
private theorem p35_96 : sumCost b35 128 96 ≤ 764537 :=
  append_part (k:=80) (j:=16) (v:=723781) (w:=40756) p35_80 (by decide +kernel)
private theorem p35_112 : sumCost b35 128 112 ≤ 781261 :=
  append_part (k:=96) (j:=16) (v:=764537) (w:=16724) p35_96 (by decide +kernel)
private theorem p35_128 : sumCost b35 128 128 ≤ 784055 :=
  append_part (k:=112) (j:=16) (v:=781261) (w:=2794) p35_112 (by decide +kernel)
private theorem p35_129 : sumCost b35 128 129 ≤ 797617 :=
  append_part (k:=128) (j:=1) (v:=784055) (w:=13562) p35_128 (by decide +kernel)
theorem outerChord35 : Covered 1.7875 2.01875 0.258333 0.35 :=
  single _ _ _ _ 7.181 2.145 128 (by decide +kernel) (by decide) (lt_of_le_of_lt p35_129 (by decide))


end Borcea.OuterChord
