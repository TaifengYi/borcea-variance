import Borcea.EndpointOuterChordGrid

namespace Borcea.OuterChord
set_option maxRecDepth 120000
set_option maxHeartbeats 0

private abbrev b36 : Box := ⟨⟨2.01875,2.25⟩,⟨0.258333,0.35⟩,7.038,1.581⟩
private theorem p36_16 : sumCost b36 64 16 ≤ 409835 :=
  append_part (k:=0) (j:=16) (v:=0) (w:=409835) (by decide +kernel) (by decide +kernel)
private theorem p36_32 : sumCost b36 64 32 ≤ 591059 :=
  append_part (k:=16) (j:=16) (v:=409835) (w:=181224) p36_16 (by decide +kernel)
private theorem p36_48 : sumCost b36 64 48 ≤ 673771 :=
  append_part (k:=32) (j:=16) (v:=591059) (w:=82712) p36_32 (by decide +kernel)
private theorem p36_64 : sumCost b36 64 64 ≤ 691676 :=
  append_part (k:=48) (j:=16) (v:=673771) (w:=17905) p36_48 (by decide +kernel)
private theorem p36_65 : sumCost b36 64 65 ≤ 724782 :=
  append_part (k:=64) (j:=1) (v:=691676) (w:=33106) p36_64 (by decide +kernel)
theorem outerChord36 : Covered 2.01875 2.25 0.258333 0.35 :=
  single _ _ _ _ 7.038 1.581 64 (by decide +kernel) (by decide) (lt_of_le_of_lt p36_65 (by decide))


end Borcea.OuterChord
