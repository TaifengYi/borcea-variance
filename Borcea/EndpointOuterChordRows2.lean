import Borcea.EndpointOuterChordGrid

namespace Borcea.OuterChord
set_option maxRecDepth 120000
set_option maxHeartbeats 0

private abbrev b11 : Box := ⟨⟨1.440625,1.498438⟩,⟨(1/6),0.189583⟩,9.496,3.936⟩
private theorem p11_16 : sumCost b11 256 16 ≤ 282304 :=
  append_part (k:=0) (j:=16) (v:=0) (w:=282304) (by decide +kernel) (by decide +kernel)
private theorem p11_32 : sumCost b11 256 32 ≤ 567703 :=
  append_part (k:=16) (j:=16) (v:=282304) (w:=285399) p11_16 (by decide +kernel)
private theorem p11_48 : sumCost b11 256 48 ≤ 720760 :=
  append_part (k:=32) (j:=16) (v:=567703) (w:=153057) p11_32 (by decide +kernel)
private theorem p11_64 : sumCost b11 256 64 ≤ 769923 :=
  append_part (k:=48) (j:=16) (v:=720760) (w:=49163) p11_48 (by decide +kernel)
private theorem p11_80 : sumCost b11 256 80 ≤ 784576 :=
  append_part (k:=64) (j:=16) (v:=769923) (w:=14653) p11_64 (by decide +kernel)
private theorem p11_96 : sumCost b11 256 96 ≤ 788606 :=
  append_part (k:=80) (j:=16) (v:=784576) (w:=4030) p11_80 (by decide +kernel)
private theorem p11_112 : sumCost b11 256 112 ≤ 789630 :=
  append_part (k:=96) (j:=16) (v:=788606) (w:=1024) p11_96 (by decide +kernel)
private theorem p11_128 : sumCost b11 256 128 ≤ 789874 :=
  append_part (k:=112) (j:=16) (v:=789630) (w:=244) p11_112 (by decide +kernel)
private theorem p11_144 : sumCost b11 256 144 ≤ 789933 :=
  append_part (k:=128) (j:=16) (v:=789874) (w:=59) p11_128 (by decide +kernel)
private theorem p11_160 : sumCost b11 256 160 ≤ 789953 :=
  append_part (k:=144) (j:=16) (v:=789933) (w:=20) p11_144 (by decide +kernel)
private theorem p11_176 : sumCost b11 256 176 ≤ 789971 :=
  append_part (k:=160) (j:=16) (v:=789953) (w:=18) p11_160 (by decide +kernel)
private theorem p11_192 : sumCost b11 256 192 ≤ 789989 :=
  append_part (k:=176) (j:=16) (v:=789971) (w:=18) p11_176 (by decide +kernel)
private theorem p11_208 : sumCost b11 256 208 ≤ 790007 :=
  append_part (k:=192) (j:=16) (v:=789989) (w:=18) p11_192 (by decide +kernel)
private theorem p11_224 : sumCost b11 256 224 ≤ 790025 :=
  append_part (k:=208) (j:=16) (v:=790007) (w:=18) p11_208 (by decide +kernel)
private theorem p11_240 : sumCost b11 256 240 ≤ 790043 :=
  append_part (k:=224) (j:=16) (v:=790025) (w:=18) p11_224 (by decide +kernel)
private theorem p11_256 : sumCost b11 256 256 ≤ 790061 :=
  append_part (k:=240) (j:=16) (v:=790043) (w:=18) p11_240 (by decide +kernel)
private theorem p11_257 : sumCost b11 256 257 ≤ 790105 :=
  append_part (k:=256) (j:=1) (v:=790061) (w:=44) p11_256 (by decide +kernel)
theorem outerChord11 : Covered 1.440625 1.498438 (1/6) 0.189583 :=
  single _ _ _ _ 9.496 3.936 256 (by decide +kernel) (by decide) (lt_of_le_of_lt p11_257 (by decide))

private abbrev b12 : Box := ⟨⟨1.498438,1.55625⟩,⟨(1/6),0.189583⟩,9.53,3.423⟩
private theorem p12_16 : sumCost b12 128 16 ≤ 590606 :=
  append_part (k:=0) (j:=16) (v:=0) (w:=590606) (by decide +kernel) (by decide +kernel)
private theorem p12_32 : sumCost b12 128 32 ≤ 781005 :=
  append_part (k:=16) (j:=16) (v:=590606) (w:=190399) p12_16 (by decide +kernel)
private theorem p12_48 : sumCost b12 128 48 ≤ 797875 :=
  append_part (k:=32) (j:=16) (v:=781005) (w:=16870) p12_32 (by decide +kernel)
private theorem p12_64 : sumCost b12 128 64 ≤ 798992 :=
  append_part (k:=48) (j:=16) (v:=797875) (w:=1117) p12_48 (by decide +kernel)
private theorem p12_80 : sumCost b12 128 80 ≤ 799055 :=
  append_part (k:=64) (j:=16) (v:=798992) (w:=63) p12_64 (by decide +kernel)
private theorem p12_96 : sumCost b12 128 96 ≤ 799073 :=
  append_part (k:=80) (j:=16) (v:=799055) (w:=18) p12_80 (by decide +kernel)
private theorem p12_112 : sumCost b12 128 112 ≤ 799091 :=
  append_part (k:=96) (j:=16) (v:=799073) (w:=18) p12_96 (by decide +kernel)
private theorem p12_128 : sumCost b12 128 128 ≤ 799109 :=
  append_part (k:=112) (j:=16) (v:=799091) (w:=18) p12_112 (by decide +kernel)
private theorem p12_129 : sumCost b12 128 129 ≤ 799153 :=
  append_part (k:=128) (j:=1) (v:=799109) (w:=44) p12_128 (by decide +kernel)
theorem outerChord12 : Covered 1.498438 1.55625 (1/6) 0.189583 :=
  single _ _ _ _ 9.53 3.423 128 (by decide +kernel) (by decide) (lt_of_le_of_lt p12_129 (by decide))

private abbrev b13 : Box := ⟨⟨1.440625,1.55625⟩,⟨0.189583,0.2125⟩,8.854,4.028⟩
private theorem p13_16 : sumCost b13 128 16 ≤ 572201 :=
  append_part (k:=0) (j:=16) (v:=0) (w:=572201) (by decide +kernel) (by decide +kernel)
private theorem p13_32 : sumCost b13 128 32 ≤ 824939 :=
  append_part (k:=16) (j:=16) (v:=572201) (w:=252738) p13_16 (by decide +kernel)
private theorem p13_48 : sumCost b13 128 48 ≤ 859339 :=
  append_part (k:=32) (j:=16) (v:=824939) (w:=34400) p13_32 (by decide +kernel)
private theorem p13_64 : sumCost b13 128 64 ≤ 863038 :=
  append_part (k:=48) (j:=16) (v:=859339) (w:=3699) p13_48 (by decide +kernel)
private theorem p13_80 : sumCost b13 128 80 ≤ 863344 :=
  append_part (k:=64) (j:=16) (v:=863038) (w:=306) p13_64 (by decide +kernel)
private theorem p13_96 : sumCost b13 128 96 ≤ 863373 :=
  append_part (k:=80) (j:=16) (v:=863344) (w:=29) p13_80 (by decide +kernel)
private theorem p13_112 : sumCost b13 128 112 ≤ 863391 :=
  append_part (k:=96) (j:=16) (v:=863373) (w:=18) p13_96 (by decide +kernel)
private theorem p13_128 : sumCost b13 128 128 ≤ 863409 :=
  append_part (k:=112) (j:=16) (v:=863391) (w:=18) p13_112 (by decide +kernel)
private theorem p13_129 : sumCost b13 128 129 ≤ 863453 :=
  append_part (k:=128) (j:=1) (v:=863409) (w:=44) p13_128 (by decide +kernel)
theorem outerChord13 : Covered 1.440625 1.55625 0.189583 0.2125 :=
  single _ _ _ _ 8.854 4.028 128 (by decide +kernel) (by decide) (lt_of_le_of_lt p13_129 (by decide))

private abbrev b14 : Box := ⟨⟨1.325,1.382813⟩,⟨0.2125,0.235416⟩,8.647,5.534⟩
private theorem p14_16 : sumCost b14 256 16 ≤ 260689 :=
  append_part (k:=0) (j:=16) (v:=0) (w:=260689) (by decide +kernel) (by decide +kernel)
private theorem p14_32 : sumCost b14 256 32 ≤ 490645 :=
  append_part (k:=16) (j:=16) (v:=260689) (w:=229956) p14_16 (by decide +kernel)
private theorem p14_48 : sumCost b14 256 48 ≤ 681284 :=
  append_part (k:=32) (j:=16) (v:=490645) (w:=190639) p14_32 (by decide +kernel)
private theorem p14_64 : sumCost b14 256 64 ≤ 771209 :=
  append_part (k:=48) (j:=16) (v:=681284) (w:=89925) p14_48 (by decide +kernel)
private theorem p14_80 : sumCost b14 256 80 ≤ 810268 :=
  append_part (k:=64) (j:=16) (v:=771209) (w:=39059) p14_64 (by decide +kernel)
private theorem p14_96 : sumCost b14 256 96 ≤ 826512 :=
  append_part (k:=80) (j:=16) (v:=810268) (w:=16244) p14_80 (by decide +kernel)
private theorem p14_112 : sumCost b14 256 112 ≤ 832881 :=
  append_part (k:=96) (j:=16) (v:=826512) (w:=6369) p14_96 (by decide +kernel)
private theorem p14_128 : sumCost b14 256 128 ≤ 835221 :=
  append_part (k:=112) (j:=16) (v:=832881) (w:=2340) p14_112 (by decide +kernel)
private theorem p14_144 : sumCost b14 256 144 ≤ 836027 :=
  append_part (k:=128) (j:=16) (v:=835221) (w:=806) p14_128 (by decide +kernel)
private theorem p14_160 : sumCost b14 256 160 ≤ 836290 :=
  append_part (k:=144) (j:=16) (v:=836027) (w:=263) p14_144 (by decide +kernel)
private theorem p14_176 : sumCost b14 256 176 ≤ 836375 :=
  append_part (k:=160) (j:=16) (v:=836290) (w:=85) p14_160 (by decide +kernel)
private theorem p14_192 : sumCost b14 256 192 ≤ 836405 :=
  append_part (k:=176) (j:=16) (v:=836375) (w:=30) p14_176 (by decide +kernel)
private theorem p14_208 : sumCost b14 256 208 ≤ 836423 :=
  append_part (k:=192) (j:=16) (v:=836405) (w:=18) p14_192 (by decide +kernel)
private theorem p14_224 : sumCost b14 256 224 ≤ 836441 :=
  append_part (k:=208) (j:=16) (v:=836423) (w:=18) p14_208 (by decide +kernel)
private theorem p14_240 : sumCost b14 256 240 ≤ 836459 :=
  append_part (k:=224) (j:=16) (v:=836441) (w:=18) p14_224 (by decide +kernel)
private theorem p14_256 : sumCost b14 256 256 ≤ 836477 :=
  append_part (k:=240) (j:=16) (v:=836459) (w:=18) p14_240 (by decide +kernel)
private theorem p14_257 : sumCost b14 256 257 ≤ 836521 :=
  append_part (k:=256) (j:=1) (v:=836477) (w:=44) p14_256 (by decide +kernel)
theorem outerChord14 : Covered 1.325 1.382813 0.2125 0.235416 :=
  single _ _ _ _ 8.647 5.534 256 (by decide +kernel) (by decide) (lt_of_le_of_lt p14_257 (by decide))

private abbrev b15 : Box := ⟨⟨1.325,1.382813⟩,⟨0.235416,0.258333⟩,8.384,5.534⟩
private theorem p15_16 : sumCost b15 128 16 ≤ 481749 :=
  append_part (k:=0) (j:=16) (v:=0) (w:=481749) (by decide +kernel) (by decide +kernel)
private theorem p15_32 : sumCost b15 128 32 ≤ 767502 :=
  append_part (k:=16) (j:=16) (v:=481749) (w:=285753) p15_16 (by decide +kernel)
private theorem p15_48 : sumCost b15 128 48 ≤ 849271 :=
  append_part (k:=32) (j:=16) (v:=767502) (w:=81769) p15_32 (by decide +kernel)
private theorem p15_64 : sumCost b15 128 64 ≤ 867812 :=
  append_part (k:=48) (j:=16) (v:=849271) (w:=18541) p15_48 (by decide +kernel)
private theorem p15_80 : sumCost b15 128 80 ≤ 871180 :=
  append_part (k:=64) (j:=16) (v:=867812) (w:=3368) p15_64 (by decide +kernel)
private theorem p15_96 : sumCost b15 128 96 ≤ 871645 :=
  append_part (k:=80) (j:=16) (v:=871180) (w:=465) p15_80 (by decide +kernel)
private theorem p15_112 : sumCost b15 128 112 ≤ 871671 :=
  append_part (k:=96) (j:=16) (v:=871645) (w:=26) p15_96 (by decide +kernel)
private theorem p15_128 : sumCost b15 128 128 ≤ 871689 :=
  append_part (k:=112) (j:=16) (v:=871671) (w:=18) p15_112 (by decide +kernel)
private theorem p15_129 : sumCost b15 128 129 ≤ 871733 :=
  append_part (k:=128) (j:=1) (v:=871689) (w:=44) p15_128 (by decide +kernel)
theorem outerChord15 : Covered 1.325 1.382813 0.235416 0.258333 :=
  single _ _ _ _ 8.384 5.534 128 (by decide +kernel) (by decide) (lt_of_le_of_lt p15_129 (by decide))


end Borcea.OuterChord
