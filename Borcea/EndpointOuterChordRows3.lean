import Borcea.EndpointOuterChordGrid

namespace Borcea.OuterChord
set_option maxRecDepth 120000
set_option maxHeartbeats 0

private abbrev b16 : Box := ⟨⟨1.382813,1.440625⟩,⟨0.2125,0.258333⟩,8.564,4.611⟩
private theorem p16_16 : sumCost b16 256 16 ≤ 250099 :=
  append_part (k:=0) (j:=16) (v:=0) (w:=250099) (by decide +kernel) (by decide +kernel)
private theorem p16_32 : sumCost b16 256 32 ≤ 454434 :=
  append_part (k:=16) (j:=16) (v:=250099) (w:=204335) p16_16 (by decide +kernel)
private theorem p16_48 : sumCost b16 256 48 ≤ 632438 :=
  append_part (k:=32) (j:=16) (v:=454434) (w:=178004) p16_32 (by decide +kernel)
private theorem p16_64 : sumCost b16 256 64 ≤ 728964 :=
  append_part (k:=48) (j:=16) (v:=632438) (w:=96526) p16_48 (by decide +kernel)
private theorem p16_80 : sumCost b16 256 80 ≤ 775069 :=
  append_part (k:=64) (j:=16) (v:=728964) (w:=46105) p16_64 (by decide +kernel)
private theorem p16_96 : sumCost b16 256 96 ≤ 796534 :=
  append_part (k:=80) (j:=16) (v:=775069) (w:=21465) p16_80 (by decide +kernel)
private theorem p16_112 : sumCost b16 256 112 ≤ 806082 :=
  append_part (k:=96) (j:=16) (v:=796534) (w:=9548) p16_96 (by decide +kernel)
private theorem p16_128 : sumCost b16 256 128 ≤ 810101 :=
  append_part (k:=112) (j:=16) (v:=806082) (w:=4019) p16_112 (by decide +kernel)
private theorem p16_144 : sumCost b16 256 144 ≤ 811695 :=
  append_part (k:=128) (j:=16) (v:=810101) (w:=1594) p16_128 (by decide +kernel)
private theorem p16_160 : sumCost b16 256 160 ≤ 812296 :=
  append_part (k:=144) (j:=16) (v:=811695) (w:=601) p16_144 (by decide +kernel)
private theorem p16_176 : sumCost b16 256 176 ≤ 812512 :=
  append_part (k:=160) (j:=16) (v:=812296) (w:=216) p16_160 (by decide +kernel)
private theorem p16_192 : sumCost b16 256 192 ≤ 812589 :=
  append_part (k:=176) (j:=16) (v:=812512) (w:=77) p16_176 (by decide +kernel)
private theorem p16_208 : sumCost b16 256 208 ≤ 812614 :=
  append_part (k:=192) (j:=16) (v:=812589) (w:=25) p16_192 (by decide +kernel)
private theorem p16_224 : sumCost b16 256 224 ≤ 812632 :=
  append_part (k:=208) (j:=16) (v:=812614) (w:=18) p16_208 (by decide +kernel)
private theorem p16_240 : sumCost b16 256 240 ≤ 812650 :=
  append_part (k:=224) (j:=16) (v:=812632) (w:=18) p16_224 (by decide +kernel)
private theorem p16_256 : sumCost b16 256 256 ≤ 812668 :=
  append_part (k:=240) (j:=16) (v:=812650) (w:=18) p16_240 (by decide +kernel)
private theorem p16_257 : sumCost b16 256 257 ≤ 812712 :=
  append_part (k:=256) (j:=1) (v:=812668) (w:=44) p16_256 (by decide +kernel)
theorem outerChord16 : Covered 1.382813 1.440625 0.2125 0.258333 :=
  single _ _ _ _ 8.564 4.611 256 (by decide +kernel) (by decide) (lt_of_le_of_lt p16_257 (by decide))

private abbrev b17 : Box := ⟨⟨1.440625,1.55625⟩,⟨0.2125,0.258333⟩,8.338,4.028⟩
private theorem p17_16 : sumCost b17 256 16 ≤ 245612 :=
  append_part (k:=0) (j:=16) (v:=0) (w:=245612) (by decide +kernel) (by decide +kernel)
private theorem p17_32 : sumCost b17 256 32 ≤ 439632 :=
  append_part (k:=16) (j:=16) (v:=245612) (w:=194020) p17_16 (by decide +kernel)
private theorem p17_48 : sumCost b17 256 48 ≤ 609592 :=
  append_part (k:=32) (j:=16) (v:=439632) (w:=169960) p17_32 (by decide +kernel)
private theorem p17_64 : sumCost b17 256 64 ≤ 706293 :=
  append_part (k:=48) (j:=16) (v:=609592) (w:=96701) p17_48 (by decide +kernel)
private theorem p17_80 : sumCost b17 256 80 ≤ 753129 :=
  append_part (k:=64) (j:=16) (v:=706293) (w:=46836) p17_64 (by decide +kernel)
private theorem p17_96 : sumCost b17 256 96 ≤ 775257 :=
  append_part (k:=80) (j:=16) (v:=753129) (w:=22128) p17_80 (by decide +kernel)
private theorem p17_112 : sumCost b17 256 112 ≤ 785254 :=
  append_part (k:=96) (j:=16) (v:=775257) (w:=9997) p17_96 (by decide +kernel)
private theorem p17_128 : sumCost b17 256 128 ≤ 789526 :=
  append_part (k:=112) (j:=16) (v:=785254) (w:=4272) p17_112 (by decide +kernel)
private theorem p17_144 : sumCost b17 256 144 ≤ 791251 :=
  append_part (k:=128) (j:=16) (v:=789526) (w:=1725) p17_128 (by decide +kernel)
private theorem p17_160 : sumCost b17 256 160 ≤ 791910 :=
  append_part (k:=144) (j:=16) (v:=791251) (w:=659) p17_144 (by decide +kernel)
private theorem p17_176 : sumCost b17 256 176 ≤ 792151 :=
  append_part (k:=160) (j:=16) (v:=791910) (w:=241) p17_160 (by decide +kernel)
private theorem p17_192 : sumCost b17 256 192 ≤ 792238 :=
  append_part (k:=176) (j:=16) (v:=792151) (w:=87) p17_176 (by decide +kernel)
private theorem p17_208 : sumCost b17 256 208 ≤ 792269 :=
  append_part (k:=192) (j:=16) (v:=792238) (w:=31) p17_192 (by decide +kernel)
private theorem p17_224 : sumCost b17 256 224 ≤ 792287 :=
  append_part (k:=208) (j:=16) (v:=792269) (w:=18) p17_208 (by decide +kernel)
private theorem p17_240 : sumCost b17 256 240 ≤ 792305 :=
  append_part (k:=224) (j:=16) (v:=792287) (w:=18) p17_224 (by decide +kernel)
private theorem p17_256 : sumCost b17 256 256 ≤ 792323 :=
  append_part (k:=240) (j:=16) (v:=792305) (w:=18) p17_240 (by decide +kernel)
private theorem p17_257 : sumCost b17 256 257 ≤ 792367 :=
  append_part (k:=256) (j:=1) (v:=792323) (w:=44) p17_256 (by decide +kernel)
theorem outerChord17 : Covered 1.440625 1.55625 0.2125 0.258333 :=
  single _ _ _ _ 8.338 4.028 256 (by decide +kernel) (by decide) (lt_of_le_of_lt p17_257 (by decide))

private abbrev b18 : Box := ⟨⟨1.325,1.382813⟩,⟨0.258333,0.28125⟩,8.144,5.534⟩
private theorem p18_16 : sumCost b18 128 16 ≤ 418469 :=
  append_part (k:=0) (j:=16) (v:=0) (w:=418469) (by decide +kernel) (by decide +kernel)
private theorem p18_32 : sumCost b18 128 32 ≤ 666662 :=
  append_part (k:=16) (j:=16) (v:=418469) (w:=248193) p18_16 (by decide +kernel)
private theorem p18_48 : sumCost b18 128 48 ≤ 777661 :=
  append_part (k:=32) (j:=16) (v:=666662) (w:=110999) p18_32 (by decide +kernel)
private theorem p18_64 : sumCost b18 128 64 ≤ 813434 :=
  append_part (k:=48) (j:=16) (v:=777661) (w:=35773) p18_48 (by decide +kernel)
private theorem p18_80 : sumCost b18 128 80 ≤ 822983 :=
  append_part (k:=64) (j:=16) (v:=813434) (w:=9549) p18_64 (by decide +kernel)
private theorem p18_96 : sumCost b18 128 96 ≤ 824779 :=
  append_part (k:=80) (j:=16) (v:=822983) (w:=1796) p18_80 (by decide +kernel)
private theorem p18_112 : sumCost b18 128 112 ≤ 824846 :=
  append_part (k:=96) (j:=16) (v:=824779) (w:=67) p18_96 (by decide +kernel)
private theorem p18_128 : sumCost b18 128 128 ≤ 824864 :=
  append_part (k:=112) (j:=16) (v:=824846) (w:=18) p18_112 (by decide +kernel)
private theorem p18_129 : sumCost b18 128 129 ≤ 824908 :=
  append_part (k:=128) (j:=1) (v:=824864) (w:=44) p18_128 (by decide +kernel)
theorem outerChord18 : Covered 1.325 1.382813 0.258333 0.28125 :=
  single _ _ _ _ 8.144 5.534 128 (by decide +kernel) (by decide) (lt_of_le_of_lt p18_129 (by decide))

private abbrev b19 : Box := ⟨⟨1.325,1.382813⟩,⟨0.28125,0.304167⟩,7.923,5.534⟩
private theorem p19_16 : sumCost b19 128 16 ≤ 368777 :=
  append_part (k:=0) (j:=16) (v:=0) (w:=368777) (by decide +kernel) (by decide +kernel)
private theorem p19_32 : sumCost b19 128 32 ≤ 568866 :=
  append_part (k:=16) (j:=16) (v:=368777) (w:=200089) p19_16 (by decide +kernel)
private theorem p19_48 : sumCost b19 128 48 ≤ 721787 :=
  append_part (k:=32) (j:=16) (v:=568866) (w:=152921) p19_32 (by decide +kernel)
private theorem p19_64 : sumCost b19 128 64 ≤ 791202 :=
  append_part (k:=48) (j:=16) (v:=721787) (w:=69415) p19_48 (by decide +kernel)
private theorem p19_80 : sumCost b19 128 80 ≤ 818053 :=
  append_part (k:=64) (j:=16) (v:=791202) (w:=26851) p19_64 (by decide +kernel)
private theorem p19_96 : sumCost b19 128 96 ≤ 824548 :=
  append_part (k:=80) (j:=16) (v:=818053) (w:=6495) p19_80 (by decide +kernel)
private theorem p19_112 : sumCost b19 128 112 ≤ 824797 :=
  append_part (k:=96) (j:=16) (v:=824548) (w:=249) p19_96 (by decide +kernel)
private theorem p19_128 : sumCost b19 128 128 ≤ 824815 :=
  append_part (k:=112) (j:=16) (v:=824797) (w:=18) p19_112 (by decide +kernel)
private theorem p19_129 : sumCost b19 128 129 ≤ 824859 :=
  append_part (k:=128) (j:=1) (v:=824815) (w:=44) p19_128 (by decide +kernel)
theorem outerChord19 : Covered 1.325 1.382813 0.28125 0.304167 :=
  single _ _ _ _ 7.923 5.534 128 (by decide +kernel) (by decide) (lt_of_le_of_lt p19_129 (by decide))

private abbrev b20 : Box := ⟨⟨1.382813,1.440625⟩,⟨0.258333,0.304167⟩,8.111,4.611⟩
private theorem p20_16 : sumCost b20 128 16 ≤ 384342 :=
  append_part (k:=0) (j:=16) (v:=0) (w:=384342) (by decide +kernel) (by decide +kernel)
private theorem p20_32 : sumCost b20 128 32 ≤ 597286 :=
  append_part (k:=16) (j:=16) (v:=384342) (w:=212944) p20_16 (by decide +kernel)
private theorem p20_48 : sumCost b20 128 48 ≤ 724647 :=
  append_part (k:=32) (j:=16) (v:=597286) (w:=127361) p20_32 (by decide +kernel)
private theorem p20_64 : sumCost b20 128 64 ≤ 776202 :=
  append_part (k:=48) (j:=16) (v:=724647) (w:=51555) p20_48 (by decide +kernel)
private theorem p20_80 : sumCost b20 128 80 ≤ 794160 :=
  append_part (k:=64) (j:=16) (v:=776202) (w:=17958) p20_64 (by decide +kernel)
private theorem p20_96 : sumCost b20 128 96 ≤ 799024 :=
  append_part (k:=80) (j:=16) (v:=794160) (w:=4864) p20_80 (by decide +kernel)
private theorem p20_112 : sumCost b20 128 112 ≤ 799356 :=
  append_part (k:=96) (j:=16) (v:=799024) (w:=332) p20_96 (by decide +kernel)
private theorem p20_128 : sumCost b20 128 128 ≤ 799376 :=
  append_part (k:=112) (j:=16) (v:=799356) (w:=20) p20_112 (by decide +kernel)
private theorem p20_129 : sumCost b20 128 129 ≤ 799420 :=
  append_part (k:=128) (j:=1) (v:=799376) (w:=44) p20_128 (by decide +kernel)
theorem outerChord20 : Covered 1.382813 1.440625 0.258333 0.304167 :=
  single _ _ _ _ 8.111 4.611 128 (by decide +kernel) (by decide) (lt_of_le_of_lt p20_129 (by decide))


end Borcea.OuterChord
