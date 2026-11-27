import Borcea.EndpointOuterChordGrid

namespace Borcea.OuterChord
set_option maxRecDepth 120000
set_option maxHeartbeats 0

private abbrev b21 : Box := ⟨⟨1.325,1.382813⟩,⟨0.304167,0.327084⟩,7.719,5.534⟩
private theorem p21_16 : sumCost b21 256 16 ≤ 187722 :=
  append_part (k:=0) (j:=16) (v:=0) (w:=187722) (by decide +kernel) (by decide +kernel)
private theorem p21_32 : sumCost b21 256 32 ≤ 275861 :=
  append_part (k:=16) (j:=16) (v:=187722) (w:=88139) p21_16 (by decide +kernel)
private theorem p21_48 : sumCost b21 256 48 ≤ 325001 :=
  append_part (k:=32) (j:=16) (v:=275861) (w:=49140) p21_32 (by decide +kernel)
private theorem p21_64 : sumCost b21 256 64 ≤ 390048 :=
  append_part (k:=48) (j:=16) (v:=325001) (w:=65047) p21_48 (by decide +kernel)
private theorem p21_80 : sumCost b21 256 80 ≤ 496423 :=
  append_part (k:=64) (j:=16) (v:=390048) (w:=106375) p21_64 (by decide +kernel)
private theorem p21_96 : sumCost b21 256 96 ≤ 583771 :=
  append_part (k:=80) (j:=16) (v:=496423) (w:=87348) p21_80 (by decide +kernel)
private theorem p21_112 : sumCost b21 256 112 ≤ 653819 :=
  append_part (k:=96) (j:=16) (v:=583771) (w:=70048) p21_96 (by decide +kernel)
private theorem p21_128 : sumCost b21 256 128 ≤ 708246 :=
  append_part (k:=112) (j:=16) (v:=653819) (w:=54427) p21_112 (by decide +kernel)
private theorem p21_144 : sumCost b21 256 144 ≤ 748715 :=
  append_part (k:=128) (j:=16) (v:=708246) (w:=40469) p21_128 (by decide +kernel)
private theorem p21_160 : sumCost b21 256 160 ≤ 777346 :=
  append_part (k:=144) (j:=16) (v:=748715) (w:=28631) p21_144 (by decide +kernel)
private theorem p21_176 : sumCost b21 256 176 ≤ 793536 :=
  append_part (k:=160) (j:=16) (v:=777346) (w:=16190) p21_160 (by decide +kernel)
private theorem p21_192 : sumCost b21 256 192 ≤ 797794 :=
  append_part (k:=176) (j:=16) (v:=793536) (w:=4258) p21_176 (by decide +kernel)
private theorem p21_208 : sumCost b21 256 208 ≤ 798648 :=
  append_part (k:=192) (j:=16) (v:=797794) (w:=854) p21_192 (by decide +kernel)
private theorem p21_224 : sumCost b21 256 224 ≤ 798802 :=
  append_part (k:=208) (j:=16) (v:=798648) (w:=154) p21_208 (by decide +kernel)
private theorem p21_240 : sumCost b21 256 240 ≤ 798833 :=
  append_part (k:=224) (j:=16) (v:=798802) (w:=31) p21_224 (by decide +kernel)
private theorem p21_256 : sumCost b21 256 256 ≤ 798851 :=
  append_part (k:=240) (j:=16) (v:=798833) (w:=18) p21_240 (by decide +kernel)
private theorem p21_257 : sumCost b21 256 257 ≤ 798937 :=
  append_part (k:=256) (j:=1) (v:=798851) (w:=86) p21_256 (by decide +kernel)
theorem outerChord21 : Covered 1.325 1.382813 0.304167 0.327084 :=
  single _ _ _ _ 7.719 5.534 256 (by decide +kernel) (by decide) (lt_of_le_of_lt p21_257 (by decide))

private abbrev b22 : Box := ⟨⟨1.325,1.353907⟩,⟨0.327084,0.35⟩,7.71,5.467⟩
private theorem p22_16 : sumCost b22 256 16 ≤ 169094 :=
  append_part (k:=0) (j:=16) (v:=0) (w:=169094) (by decide +kernel) (by decide +kernel)
private theorem p22_32 : sumCost b22 256 32 ≤ 233215 :=
  append_part (k:=16) (j:=16) (v:=169094) (w:=64121) p22_16 (by decide +kernel)
private theorem p22_48 : sumCost b22 256 48 ≤ 261268 :=
  append_part (k:=32) (j:=16) (v:=233215) (w:=28053) p22_32 (by decide +kernel)
private theorem p22_64 : sumCost b22 256 64 ≤ 290290 :=
  append_part (k:=48) (j:=16) (v:=261268) (w:=29022) p22_48 (by decide +kernel)
private theorem p22_80 : sumCost b22 256 80 ≤ 365622 :=
  append_part (k:=64) (j:=16) (v:=290290) (w:=75332) p22_64 (by decide +kernel)
private theorem p22_96 : sumCost b22 256 96 ≤ 473225 :=
  append_part (k:=80) (j:=16) (v:=365622) (w:=107603) p22_80 (by decide +kernel)
private theorem p22_112 : sumCost b22 256 112 ≤ 574283 :=
  append_part (k:=96) (j:=16) (v:=473225) (w:=101058) p22_96 (by decide +kernel)
private theorem p22_128 : sumCost b22 256 128 ≤ 667206 :=
  append_part (k:=112) (j:=16) (v:=574283) (w:=92923) p22_112 (by decide +kernel)
private theorem p22_144 : sumCost b22 256 144 ≤ 749551 :=
  append_part (k:=128) (j:=16) (v:=667206) (w:=82345) p22_128 (by decide +kernel)
private theorem p22_160 : sumCost b22 256 160 ≤ 819307 :=
  append_part (k:=144) (j:=16) (v:=749551) (w:=69756) p22_144 (by decide +kernel)
private theorem p22_176 : sumCost b22 256 176 ≤ 864095 :=
  append_part (k:=160) (j:=16) (v:=819307) (w:=44788) p22_160 (by decide +kernel)
private theorem p22_192 : sumCost b22 256 192 ≤ 877258 :=
  append_part (k:=176) (j:=16) (v:=864095) (w:=13163) p22_176 (by decide +kernel)
private theorem p22_208 : sumCost b22 256 208 ≤ 880470 :=
  append_part (k:=192) (j:=16) (v:=877258) (w:=3212) p22_192 (by decide +kernel)
private theorem p22_224 : sumCost b22 256 224 ≤ 881162 :=
  append_part (k:=208) (j:=16) (v:=880470) (w:=692) p22_208 (by decide +kernel)
private theorem p22_240 : sumCost b22 256 240 ≤ 881301 :=
  append_part (k:=224) (j:=16) (v:=881162) (w:=139) p22_224 (by decide +kernel)
private theorem p22_256 : sumCost b22 256 256 ≤ 881332 :=
  append_part (k:=240) (j:=16) (v:=881301) (w:=31) p22_240 (by decide +kernel)
private theorem p22_257 : sumCost b22 256 257 ≤ 881753 :=
  append_part (k:=256) (j:=1) (v:=881332) (w:=421) p22_256 (by decide +kernel)
theorem outerChord22 : Covered 1.325 1.353907 0.327084 0.35 :=
  single _ _ _ _ 7.71 5.467 256 (by decide +kernel) (by decide) (lt_of_le_of_lt p22_257 (by decide))

private abbrev b23 : Box := ⟨⟨1.353907,1.382813⟩,⟨0.327084,0.35⟩,7.814,4.973⟩
private theorem p23_16 : sumCost b23 128 16 ≤ 262095 :=
  append_part (k:=0) (j:=16) (v:=0) (w:=262095) (by decide +kernel) (by decide +kernel)
private theorem p23_32 : sumCost b23 128 32 ≤ 311249 :=
  append_part (k:=16) (j:=16) (v:=262095) (w:=49154) p23_16 (by decide +kernel)
private theorem p23_48 : sumCost b23 128 48 ≤ 459435 :=
  append_part (k:=32) (j:=16) (v:=311249) (w:=148186) p23_32 (by decide +kernel)
private theorem p23_64 : sumCost b23 128 64 ≤ 618860 :=
  append_part (k:=48) (j:=16) (v:=459435) (w:=159425) p23_48 (by decide +kernel)
private theorem p23_80 : sumCost b23 128 80 ≤ 743010 :=
  append_part (k:=64) (j:=16) (v:=618860) (w:=124150) p23_64 (by decide +kernel)
private theorem p23_96 : sumCost b23 128 96 ≤ 801009 :=
  append_part (k:=80) (j:=16) (v:=743010) (w:=57999) p23_80 (by decide +kernel)
private theorem p23_112 : sumCost b23 128 112 ≤ 805616 :=
  append_part (k:=96) (j:=16) (v:=801009) (w:=4607) p23_96 (by decide +kernel)
private theorem p23_128 : sumCost b23 128 128 ≤ 805813 :=
  append_part (k:=112) (j:=16) (v:=805616) (w:=197) p23_112 (by decide +kernel)
private theorem p23_129 : sumCost b23 128 129 ≤ 806318 :=
  append_part (k:=128) (j:=1) (v:=805813) (w:=505) p23_128 (by decide +kernel)
theorem outerChord23 : Covered 1.353907 1.382813 0.327084 0.35 :=
  single _ _ _ _ 7.814 4.973 128 (by decide +kernel) (by decide) (lt_of_le_of_lt p23_129 (by decide))

private abbrev b24 : Box := ⟨⟨1.382813,1.440625⟩,⟨0.304167,0.35⟩,7.723,4.611⟩
private theorem p24_16 : sumCost b24 256 16 ≤ 176302 :=
  append_part (k:=0) (j:=16) (v:=0) (w:=176302) (by decide +kernel) (by decide +kernel)
private theorem p24_32 : sumCost b24 256 32 ≤ 249174 :=
  append_part (k:=16) (j:=16) (v:=176302) (w:=72872) p24_16 (by decide +kernel)
private theorem p24_48 : sumCost b24 256 48 ≤ 284332 :=
  append_part (k:=32) (j:=16) (v:=249174) (w:=35158) p24_32 (by decide +kernel)
private theorem p24_64 : sumCost b24 256 64 ≤ 324509 :=
  append_part (k:=48) (j:=16) (v:=284332) (w:=40177) p24_48 (by decide +kernel)
private theorem p24_80 : sumCost b24 256 80 ≤ 417873 :=
  append_part (k:=64) (j:=16) (v:=324509) (w:=93364) p24_64 (by decide +kernel)
private theorem p24_96 : sumCost b24 256 96 ≤ 518426 :=
  append_part (k:=80) (j:=16) (v:=417873) (w:=100553) p24_80 (by decide +kernel)
private theorem p24_112 : sumCost b24 256 112 ≤ 608717 :=
  append_part (k:=96) (j:=16) (v:=518426) (w:=90291) p24_96 (by decide +kernel)
private theorem p24_128 : sumCost b24 256 128 ≤ 688130 :=
  append_part (k:=112) (j:=16) (v:=608717) (w:=79413) p24_112 (by decide +kernel)
private theorem p24_144 : sumCost b24 256 144 ≤ 755526 :=
  append_part (k:=128) (j:=16) (v:=688130) (w:=67396) p24_128 (by decide +kernel)
private theorem p24_160 : sumCost b24 256 160 ≤ 810298 :=
  append_part (k:=144) (j:=16) (v:=755526) (w:=54772) p24_144 (by decide +kernel)
private theorem p24_176 : sumCost b24 256 176 ≤ 851551 :=
  append_part (k:=160) (j:=16) (v:=810298) (w:=41253) p24_160 (by decide +kernel)
private theorem p24_192 : sumCost b24 256 192 ≤ 869095 :=
  append_part (k:=176) (j:=16) (v:=851551) (w:=17544) p24_176 (by decide +kernel)
private theorem p24_208 : sumCost b24 256 208 ≤ 873611 :=
  append_part (k:=192) (j:=16) (v:=869095) (w:=4516) p24_192 (by decide +kernel)
private theorem p24_224 : sumCost b24 256 224 ≤ 874642 :=
  append_part (k:=208) (j:=16) (v:=873611) (w:=1031) p24_208 (by decide +kernel)
private theorem p24_240 : sumCost b24 256 240 ≤ 874856 :=
  append_part (k:=224) (j:=16) (v:=874642) (w:=214) p24_224 (by decide +kernel)
private theorem p24_256 : sumCost b24 256 256 ≤ 874902 :=
  append_part (k:=240) (j:=16) (v:=874856) (w:=46) p24_240 (by decide +kernel)
private theorem p24_257 : sumCost b24 256 257 ≤ 875616 :=
  append_part (k:=256) (j:=1) (v:=874902) (w:=714) p24_256 (by decide +kernel)
theorem outerChord24 : Covered 1.382813 1.440625 0.304167 0.35 :=
  single _ _ _ _ 7.723 4.611 256 (by decide +kernel) (by decide) (lt_of_le_of_lt p24_257 (by decide))

private abbrev b25 : Box := ⟨⟨1.440625,1.55625⟩,⟨0.258333,0.304167⟩,7.903,4.028⟩
private theorem p25_16 : sumCost b25 128 16 ≤ 371910 :=
  append_part (k:=0) (j:=16) (v:=0) (w:=371910) (by decide +kernel) (by decide +kernel)
private theorem p25_32 : sumCost b25 128 32 ≤ 568995 :=
  append_part (k:=16) (j:=16) (v:=371910) (w:=197085) p25_16 (by decide +kernel)
private theorem p25_48 : sumCost b25 128 48 ≤ 697251 :=
  append_part (k:=32) (j:=16) (v:=568995) (w:=128256) p25_32 (by decide +kernel)
private theorem p25_64 : sumCost b25 128 64 ≤ 750159 :=
  append_part (k:=48) (j:=16) (v:=697251) (w:=52908) p25_48 (by decide +kernel)
private theorem p25_80 : sumCost b25 128 80 ≤ 768932 :=
  append_part (k:=64) (j:=16) (v:=750159) (w:=18773) p25_64 (by decide +kernel)
private theorem p25_96 : sumCost b25 128 96 ≤ 774249 :=
  append_part (k:=80) (j:=16) (v:=768932) (w:=5317) p25_80 (by decide +kernel)
private theorem p25_112 : sumCost b25 128 112 ≤ 774809 :=
  append_part (k:=96) (j:=16) (v:=774249) (w:=560) p25_96 (by decide +kernel)
private theorem p25_128 : sumCost b25 128 128 ≤ 774833 :=
  append_part (k:=112) (j:=16) (v:=774809) (w:=24) p25_112 (by decide +kernel)
private theorem p25_129 : sumCost b25 128 129 ≤ 774877 :=
  append_part (k:=128) (j:=1) (v:=774833) (w:=44) p25_128 (by decide +kernel)
theorem outerChord25 : Covered 1.440625 1.55625 0.258333 0.304167 :=
  single _ _ _ _ 7.903 4.028 128 (by decide +kernel) (by decide) (lt_of_le_of_lt p25_129 (by decide))


end Borcea.OuterChord
