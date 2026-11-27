import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Large104
import Borcea.EndpointArchiveReplay.Large105
import Borcea.EndpointArchiveReplay.Large106
import Borcea.EndpointArchiveReplay.Large107
import Borcea.EndpointArchiveReplay.Large108
import Borcea.EndpointArchiveReplay.Large109
import Borcea.EndpointArchiveReplay.Large110
import Borcea.EndpointArchiveReplay.Large111

namespace Borcea.ExteriorReplay.LargeTree104
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 20) ⟨410000000000,435000000000,0,384615385⟩ :=
  ⟨48,by decide +kernel,Large104.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 21) ⟨435000000000,460000000000,0,384615385⟩ :=
  ⟨50,by decide +kernel,Large104.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 24) ⟨410000000000,422500000000,384615385,576923077⟩ :=
  ⟨46,by decide +kernel,Large104.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨410000000000,422500000000,576923077,769230770⟩ :=
  ⟨45,by decide +kernel,Large104.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 23) ⟨422500000000,435000000000,384615385,576923077⟩ :=
  ⟨47,by decide +kernel,Large104.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 32) ⟨422500000000,435000000000,576923077,769230770⟩ :=
  ⟨46,by decide +kernel,Large104.l5⟩

private theorem l6 : Certified 15 (11/20) (1/1000) false (.leaf 23) ⟨435000000000,447500000000,384615385,576923077⟩ :=
  ⟨49,by decide +kernel,Large104.l6⟩

private theorem l7 : Certified 15 (11/20) (1/1000) false (.leaf 32) ⟨435000000000,447500000000,576923077,769230770⟩ :=
  ⟨47,by decide +kernel,Large104.l7⟩

private theorem l8 : Certified 15 (11/20) (1/1000) false (.leaf 22) ⟨447500000000,460000000000,384615385,576923077⟩ :=
  ⟨50,by decide +kernel,Large104.l8⟩

private theorem l9 : Certified 15 (11/20) (1/1000) false (.leaf 31) ⟨447500000000,460000000000,576923077,769230770⟩ :=
  ⟨49,by decide +kernel,Large104.l9⟩

def tree : Tree := (.splitY ((.splitK (.leaf 20) (.leaf 21))) ((.splitK ((.splitK ((.splitY (.leaf 24) (.leaf 33))) ((.splitY (.leaf 23) (.leaf 32))))) ((.splitK ((.splitY (.leaf 23) (.leaf 32))) ((.splitY (.leaf 22) (.leaf 31))))))))
def box : Box := ⟨410000000000,460000000000,0,769230770⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨⟨l0,l1⟩,⟨⟨⟨l2,l3⟩,⟨l4,l5⟩⟩,⟨⟨l6,l7⟩,⟨l8,l9⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree104

namespace Borcea.ExteriorReplay.LargeTree105
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 19) ⟨460000000000,485000000000,0,384615385⟩ :=
  ⟨53,by decide +kernel,Large105.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 19) ⟨485000000000,510000000000,0,384615385⟩ :=
  ⟨56,by decide +kernel,Large105.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨460000000000,472500000000,384615385,769230770⟩ :=
  ⟨50,by decide +kernel,Large105.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨472500000000,485000000000,384615385,769230770⟩ :=
  ⟨51,by decide +kernel,Large105.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨485000000000,497500000000,384615385,769230770⟩ :=
  ⟨53,by decide +kernel,Large105.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨497500000000,510000000000,384615385,769230770⟩ :=
  ⟨54,by decide +kernel,Large105.l5⟩

def tree : Tree := (.splitY ((.splitK (.leaf 19) (.leaf 19))) ((.splitK ((.splitK (.leaf 35) (.leaf 35))) ((.splitK (.leaf 35) (.leaf 34))))))
def box : Box := ⟨460000000000,510000000000,0,769230770⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨⟨l0,l1⟩,⟨⟨l2,l3⟩,⟨l4,l5⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree105

namespace Borcea.ExteriorReplay.LargeTree106
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 20) ⟨510000000000,560000000000,0,384615385⟩ :=
  ⟨60,by decide +kernel,Large106.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨510000000000,522500000000,384615385,769230770⟩ :=
  ⟨55,by decide +kernel,Large106.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨522500000000,535000000000,384615385,769230770⟩ :=
  ⟨57,by decide +kernel,Large106.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨535000000000,547500000000,384615385,769230770⟩ :=
  ⟨58,by decide +kernel,Large106.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 33) ⟨547500000000,560000000000,384615385,769230770⟩ :=
  ⟨59,by decide +kernel,Large106.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 20) ⟨560000000000,610000000000,0,384615385⟩ :=
  ⟨65,by decide +kernel,Large106.l5⟩

private theorem l6 : Certified 15 (11/20) (1/1000) false (.leaf 32) ⟨560000000000,572500000000,384615385,769230770⟩ :=
  ⟨60,by decide +kernel,Large106.l6⟩

private theorem l7 : Certified 15 (11/20) (1/1000) false (.leaf 32) ⟨572500000000,585000000000,384615385,769230770⟩ :=
  ⟨62,by decide +kernel,Large106.l7⟩

private theorem l8 : Certified 15 (11/20) (1/1000) false (.leaf 32) ⟨585000000000,597500000000,384615385,769230770⟩ :=
  ⟨63,by decide +kernel,Large106.l8⟩

private theorem l9 : Certified 15 (11/20) (1/1000) false (.leaf 31) ⟨597500000000,610000000000,384615385,769230770⟩ :=
  ⟨64,by decide +kernel,Large106.l9⟩

def tree : Tree := (.splitK ((.splitY (.leaf 20) ((.splitK ((.splitK (.leaf 34) (.leaf 33))) ((.splitK (.leaf 33) (.leaf 33))))))) ((.splitY (.leaf 20) ((.splitK ((.splitK (.leaf 32) (.leaf 32))) ((.splitK (.leaf 32) (.leaf 31))))))))
def box : Box := ⟨510000000000,610000000000,0,769230770⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩,⟨l5,⟨⟨l6,l7⟩,⟨l8,l9⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree106

namespace Borcea.ExteriorReplay.LargeTree107
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) false (.leaf 17) ⟨610000000000,666250000000,0,384615385⟩ :=
  ⟨71,by decide +kernel,Large107.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) false (.leaf 16) ⟨666250000000,722500000000,0,384615385⟩ :=
  ⟨77,by decide +kernel,Large107.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) false (.leaf 17) ⟨722500000000,778750000000,0,384615385⟩ :=
  ⟨82,by decide +kernel,Large107.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) false (.leaf 16) ⟨778750000000,835000000000,0,384615385⟩ :=
  ⟨88,by decide +kernel,Large107.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) false (.leaf 15) ⟨835000000000,891250000000,0,384615385⟩ :=
  ⟨94,by decide +kernel,Large107.l4⟩

private theorem l5 : Certified 12 (11/20) (1/1000) false (.leaf 14) ⟨891250000000,947500000000,0,384615385⟩ :=
  ⟨100,by decide +kernel,Large107.l5⟩

private theorem l6 : Certified 12 (11/20) (1/1000) false (.leaf 15) ⟨947500000000,1003750000000,0,384615385⟩ :=
  ⟨105,by decide +kernel,Large107.l6⟩

private theorem l7 : Certified 12 (11/20) (1/1000) false (.leaf 13) ⟨1003750000000,1060000000000,0,384615385⟩ :=
  ⟨112,by decide +kernel,Large107.l7⟩

def tree : Tree := (.splitK ((.splitK ((.splitK (.leaf 17) (.leaf 16))) ((.splitK (.leaf 17) (.leaf 16))))) ((.splitK ((.splitK (.leaf 15) (.leaf 14))) ((.splitK (.leaf 15) (.leaf 13))))))
def box : Box := ⟨610000000000,1060000000000,0,384615385⟩
theorem checked : Certified 12 (11/20) (1/1000) false tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree107

namespace Borcea.ExteriorReplay.LargeTree108
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) false (.leaf 30) ⟨610000000000,638125000000,384615385,769230770⟩ :=
  ⟨66,by decide +kernel,Large108.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) false (.leaf 33) ⟨638125000000,666250000000,384615385,769230770⟩ :=
  ⟨68,by decide +kernel,Large108.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) false (.leaf 32) ⟨666250000000,694375000000,384615385,769230770⟩ :=
  ⟨71,by decide +kernel,Large108.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) false (.leaf 30) ⟨694375000000,722500000000,384615385,769230770⟩ :=
  ⟨74,by decide +kernel,Large108.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) false (.leaf 31) ⟨722500000000,750625000000,384615385,769230770⟩ :=
  ⟨77,by decide +kernel,Large108.l4⟩

private theorem l5 : Certified 12 (11/20) (1/1000) false (.leaf 30) ⟨750625000000,778750000000,384615385,769230770⟩ :=
  ⟨80,by decide +kernel,Large108.l5⟩

private theorem l6 : Certified 12 (11/20) (1/1000) false (.leaf 30) ⟨778750000000,806875000000,384615385,769230770⟩ :=
  ⟨82,by decide +kernel,Large108.l6⟩

private theorem l7 : Certified 12 (11/20) (1/1000) false (.leaf 29) ⟨806875000000,835000000000,384615385,769230770⟩ :=
  ⟨85,by decide +kernel,Large108.l7⟩

def tree : Tree := (.splitK ((.splitK ((.splitK (.leaf 30) (.leaf 33))) ((.splitK (.leaf 32) (.leaf 30))))) ((.splitK ((.splitK (.leaf 31) (.leaf 30))) ((.splitK (.leaf 30) (.leaf 29))))))
def box : Box := ⟨610000000000,835000000000,384615385,769230770⟩
theorem checked : Certified 12 (11/20) (1/1000) false tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree108

namespace Borcea.ExteriorReplay.LargeTree109
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) false (.leaf 28) ⟨835000000000,863125000000,384615385,769230770⟩ :=
  ⟨88,by decide +kernel,Large109.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) false (.leaf 28) ⟨863125000000,891250000000,384615385,769230770⟩ :=
  ⟨91,by decide +kernel,Large109.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) false (.leaf 28) ⟨891250000000,919375000000,384615385,769230770⟩ :=
  ⟨94,by decide +kernel,Large109.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) false (.leaf 27) ⟨919375000000,947500000000,384615385,769230770⟩ :=
  ⟨96,by decide +kernel,Large109.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) false (.leaf 27) ⟨947500000000,975625000000,384615385,769230770⟩ :=
  ⟨99,by decide +kernel,Large109.l4⟩

private theorem l5 : Certified 12 (11/20) (1/1000) false (.leaf 26) ⟨975625000000,1003750000000,384615385,769230770⟩ :=
  ⟨102,by decide +kernel,Large109.l5⟩

private theorem l6 : Certified 12 (11/20) (1/1000) false (.leaf 25) ⟨1003750000000,1031875000000,384615385,769230770⟩ :=
  ⟨105,by decide +kernel,Large109.l6⟩

private theorem l7 : Certified 12 (11/20) (1/1000) false (.leaf 25) ⟨1031875000000,1060000000000,384615385,769230770⟩ :=
  ⟨108,by decide +kernel,Large109.l7⟩

def tree : Tree := (.splitK ((.splitK ((.splitK (.leaf 28) (.leaf 28))) ((.splitK (.leaf 28) (.leaf 27))))) ((.splitK ((.splitK (.leaf 27) (.leaf 26))) ((.splitK (.leaf 25) (.leaf 25))))))
def box : Box := ⟨835000000000,1060000000000,384615385,769230770⟩
theorem checked : Certified 12 (11/20) (1/1000) false tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree109

namespace Borcea.ExteriorReplay.LargeTree110
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) false (.leaf 17) ⟨1060000000000,1172500000000,0,384615385⟩ :=
  ⟨122,by decide +kernel,Large110.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) false (.leaf 15) ⟨1172500000000,1285000000000,0,384615385⟩ :=
  ⟨134,by decide +kernel,Large110.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) false (.leaf 15) ⟨1285000000000,1397500000000,0,384615385⟩ :=
  ⟨145,by decide +kernel,Large110.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) false (.leaf 14) ⟨1397500000000,1510000000000,0,384615385⟩ :=
  ⟨156,by decide +kernel,Large110.l3⟩

def tree : Tree := (.splitK ((.splitK (.leaf 17) (.leaf 15))) ((.splitK (.leaf 15) (.leaf 14))))
def box : Box := ⟨1060000000000,1510000000000,0,384615385⟩
theorem checked : Certified 12 (11/20) (1/1000) false tree box := ⟨⟨l0,l1⟩,⟨l2,l3⟩⟩

end Borcea.ExteriorReplay.LargeTree110

namespace Borcea.ExteriorReplay.LargeTree111
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 12 (11/20) (1/1000) false (.leaf 25) ⟨1060000000000,1088125000000,384615385,769230770⟩ :=
  ⟨111,by decide +kernel,Large111.l0⟩

private theorem l1 : Certified 12 (11/20) (1/1000) false (.leaf 25) ⟨1088125000000,1116250000000,384615385,769230770⟩ :=
  ⟨113,by decide +kernel,Large111.l1⟩

private theorem l2 : Certified 12 (11/20) (1/1000) false (.leaf 24) ⟨1116250000000,1144375000000,384615385,769230770⟩ :=
  ⟨116,by decide +kernel,Large111.l2⟩

private theorem l3 : Certified 12 (11/20) (1/1000) false (.leaf 24) ⟨1144375000000,1172500000000,384615385,769230770⟩ :=
  ⟨119,by decide +kernel,Large111.l3⟩

private theorem l4 : Certified 12 (11/20) (1/1000) false (.leaf 16) ⟨1172500000000,1228750000000,384615385,576923077⟩ :=
  ⟨126,by decide +kernel,Large111.l4⟩

private theorem l5 : Certified 12 (11/20) (1/1000) false (.leaf 23) ⟨1172500000000,1228750000000,576923077,769230770⟩ :=
  ⟨123,by decide +kernel,Large111.l5⟩

private theorem l6 : Certified 12 (11/20) (1/1000) false (.leaf 28) ⟨1228750000000,1285000000000,384615385,769230770⟩ :=
  ⟨129,by decide +kernel,Large111.l6⟩

private theorem l7 : Certified 12 (11/20) (1/1000) false (.leaf 26) ⟨1285000000000,1341250000000,384615385,769230770⟩ :=
  ⟨135,by decide +kernel,Large111.l7⟩

private theorem l8 : Certified 12 (11/20) (1/1000) false (.leaf 27) ⟨1341250000000,1397500000000,384615385,769230770⟩ :=
  ⟨140,by decide +kernel,Large111.l8⟩

private theorem l9 : Certified 12 (11/20) (1/1000) false (.leaf 25) ⟨1397500000000,1453750000000,384615385,769230770⟩ :=
  ⟨146,by decide +kernel,Large111.l9⟩

private theorem l10 : Certified 12 (11/20) (1/1000) false (.leaf 27) ⟨1453750000000,1510000000000,384615385,769230770⟩ :=
  ⟨151,by decide +kernel,Large111.l10⟩

def tree : Tree := (.splitK ((.splitK ((.splitK ((.splitK (.leaf 25) (.leaf 25))) ((.splitK (.leaf 24) (.leaf 24))))) ((.splitK ((.splitY (.leaf 16) (.leaf 23))) (.leaf 28))))) ((.splitK ((.splitK (.leaf 26) (.leaf 27))) ((.splitK (.leaf 25) (.leaf 27))))))
def box : Box := ⟨1060000000000,1510000000000,384615385,769230770⟩
theorem checked : Certified 12 (11/20) (1/1000) false tree box := ⟨⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,l6⟩⟩,⟨⟨l7,l8⟩,⟨l9,l10⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree111
