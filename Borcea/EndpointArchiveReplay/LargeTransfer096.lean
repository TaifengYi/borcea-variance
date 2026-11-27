import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Large096
import Borcea.EndpointArchiveReplay.Large097
import Borcea.EndpointArchiveReplay.Large098
import Borcea.EndpointArchiveReplay.Large099
import Borcea.EndpointArchiveReplay.Large100
import Borcea.EndpointArchiveReplay.Large101
import Borcea.EndpointArchiveReplay.Large102
import Borcea.EndpointArchiveReplay.Large103

namespace Borcea.ExteriorReplay.LargeTree096
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 29) ⟨272500000000,278750000000,384615385,576923077⟩ :=
  ⟨31,by decide +kernel,Large096.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 31) ⟨272500000000,275625000000,576923077,673076923⟩ :=
  ⟨31,by decide +kernel,Large096.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨272500000000,275625000000,673076923,769230770⟩ :=
  ⟨30,by decide +kernel,Large096.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 30) ⟨275625000000,278750000000,576923077,673076923⟩ :=
  ⟨31,by decide +kernel,Large096.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨275625000000,278750000000,673076923,769230770⟩ :=
  ⟨31,by decide +kernel,Large096.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 29) ⟨278750000000,285000000000,384615385,576923077⟩ :=
  ⟨32,by decide +kernel,Large096.l5⟩

private theorem l6 : Certified 15 (11/20) (1/1000) false (.leaf 30) ⟨278750000000,281875000000,576923077,673076923⟩ :=
  ⟨31,by decide +kernel,Large096.l6⟩

private theorem l7 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨278750000000,281875000000,673076923,769230770⟩ :=
  ⟨31,by decide +kernel,Large096.l7⟩

private theorem l8 : Certified 15 (11/20) (1/1000) false (.leaf 30) ⟨281875000000,285000000000,576923077,673076923⟩ :=
  ⟨32,by decide +kernel,Large096.l8⟩

private theorem l9 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨281875000000,285000000000,673076923,769230770⟩ :=
  ⟨31,by decide +kernel,Large096.l9⟩

def tree : Tree := (.splitK ((.splitY (.leaf 29) ((.splitK ((.splitY (.leaf 31) (.leaf 35))) ((.splitY (.leaf 30) (.leaf 35))))))) ((.splitY (.leaf 29) ((.splitK ((.splitY (.leaf 30) (.leaf 35))) ((.splitY (.leaf 30) (.leaf 35))))))))
def box : Box := ⟨272500000000,285000000000,384615385,769230770⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩,⟨l5,⟨⟨l6,l7⟩,⟨l8,l9⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree096

namespace Borcea.ExteriorReplay.LargeTree097
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 28) ⟨285000000000,291250000000,384615385,576923077⟩ :=
  ⟨32,by decide +kernel,Large097.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 30) ⟨285000000000,288125000000,576923077,673076923⟩ :=
  ⟨32,by decide +kernel,Large097.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨285000000000,288125000000,673076923,769230770⟩ :=
  ⟨31,by decide +kernel,Large097.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 30) ⟨288125000000,291250000000,576923077,673076923⟩ :=
  ⟨32,by decide +kernel,Large097.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨288125000000,291250000000,673076923,769230770⟩ :=
  ⟨32,by decide +kernel,Large097.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 28) ⟨291250000000,297500000000,384615385,576923077⟩ :=
  ⟨33,by decide +kernel,Large097.l5⟩

private theorem l6 : Certified 15 (11/20) (1/1000) false (.leaf 30) ⟨291250000000,294375000000,576923077,673076923⟩ :=
  ⟨32,by decide +kernel,Large097.l6⟩

private theorem l7 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨291250000000,294375000000,673076923,769230770⟩ :=
  ⟨32,by decide +kernel,Large097.l7⟩

private theorem l8 : Certified 15 (11/20) (1/1000) false (.leaf 29) ⟨294375000000,297500000000,576923077,673076923⟩ :=
  ⟨33,by decide +kernel,Large097.l8⟩

private theorem l9 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨294375000000,297500000000,673076923,769230770⟩ :=
  ⟨33,by decide +kernel,Large097.l9⟩

def tree : Tree := (.splitK ((.splitY (.leaf 28) ((.splitK ((.splitY (.leaf 30) (.leaf 35))) ((.splitY (.leaf 30) (.leaf 34))))))) ((.splitY (.leaf 28) ((.splitK ((.splitY (.leaf 30) (.leaf 34))) ((.splitY (.leaf 29) (.leaf 34))))))))
def box : Box := ⟨285000000000,297500000000,384615385,769230770⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩,⟨l5,⟨⟨l6,l7⟩,⟨l8,l9⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree097

namespace Borcea.ExteriorReplay.LargeTree098
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 28) ⟨297500000000,303750000000,384615385,576923077⟩ :=
  ⟨34,by decide +kernel,Large098.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 36) ⟨297500000000,300625000000,576923077,769230770⟩ :=
  ⟨33,by decide +kernel,Large098.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨300625000000,303750000000,576923077,769230770⟩ :=
  ⟨33,by decide +kernel,Large098.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 27) ⟨303750000000,310000000000,384615385,576923077⟩ :=
  ⟨34,by decide +kernel,Large098.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨303750000000,306875000000,576923077,769230770⟩ :=
  ⟨34,by decide +kernel,Large098.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨306875000000,310000000000,576923077,769230770⟩ :=
  ⟨34,by decide +kernel,Large098.l5⟩

def tree : Tree := (.splitK ((.splitY (.leaf 28) ((.splitK (.leaf 36) (.leaf 35))))) ((.splitY (.leaf 27) ((.splitK (.leaf 35) (.leaf 35))))))
def box : Box := ⟨297500000000,310000000000,384615385,769230770⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨⟨l0,⟨l1,l2⟩⟩,⟨l3,⟨l4,l5⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree098

namespace Borcea.ExteriorReplay.LargeTree099
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 23) ⟨310000000000,322500000000,0,384615385⟩ :=
  ⟨36,by decide +kernel,Large099.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 22) ⟨322500000000,335000000000,0,384615385⟩ :=
  ⟨37,by decide +kernel,Large099.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 23) ⟨335000000000,360000000000,0,384615385⟩ :=
  ⟨40,by decide +kernel,Large099.l2⟩

def tree : Tree := (.splitK ((.splitK (.leaf 23) (.leaf 22))) (.leaf 23))
def box : Box := ⟨310000000000,360000000000,0,384615385⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨⟨l0,l1⟩,l2⟩

end Borcea.ExteriorReplay.LargeTree099

namespace Borcea.ExteriorReplay.LargeTree100
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 27) ⟨310000000000,316250000000,384615385,576923077⟩ :=
  ⟨35,by decide +kernel,Large100.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨310000000000,313125000000,576923077,769230770⟩ :=
  ⟨34,by decide +kernel,Large100.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨313125000000,316250000000,576923077,769230770⟩ :=
  ⟨34,by decide +kernel,Large100.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 27) ⟨316250000000,322500000000,384615385,576923077⟩ :=
  ⟨36,by decide +kernel,Large100.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨316250000000,319375000000,576923077,769230770⟩ :=
  ⟨35,by decide +kernel,Large100.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨319375000000,322500000000,576923077,769230770⟩ :=
  ⟨35,by decide +kernel,Large100.l5⟩

private theorem l6 : Certified 15 (11/20) (1/1000) false (.leaf 30) ⟨322500000000,335000000000,384615385,576923077⟩ :=
  ⟨36,by decide +kernel,Large100.l6⟩

private theorem l7 : Certified 15 (11/20) (1/1000) false (.leaf 30) ⟨322500000000,328750000000,576923077,673076923⟩ :=
  ⟨36,by decide +kernel,Large100.l7⟩

private theorem l8 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨322500000000,328750000000,673076923,769230770⟩ :=
  ⟨35,by decide +kernel,Large100.l8⟩

private theorem l9 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨328750000000,331875000000,576923077,769230770⟩ :=
  ⟨36,by decide +kernel,Large100.l9⟩

private theorem l10 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨331875000000,335000000000,576923077,769230770⟩ :=
  ⟨36,by decide +kernel,Large100.l10⟩

def tree : Tree := (.splitK ((.splitK ((.splitY (.leaf 27) ((.splitK (.leaf 35) (.leaf 35))))) ((.splitY (.leaf 27) ((.splitK (.leaf 35) (.leaf 35))))))) ((.splitY (.leaf 30) ((.splitK ((.splitY (.leaf 30) (.leaf 35))) ((.splitK (.leaf 34) (.leaf 34))))))))
def box : Box := ⟨310000000000,335000000000,384615385,769230770⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨⟨⟨l0,⟨l1,l2⟩⟩,⟨l3,⟨l4,l5⟩⟩⟩,⟨l6,⟨⟨l7,l8⟩,⟨l9,l10⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree100

namespace Borcea.ExteriorReplay.LargeTree101
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 30) ⟨335000000000,347500000000,384615385,576923077⟩ :=
  ⟨38,by decide +kernel,Large101.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 36) ⟨335000000000,341250000000,576923077,769230770⟩ :=
  ⟨37,by decide +kernel,Large101.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 36) ⟨341250000000,347500000000,576923077,769230770⟩ :=
  ⟨37,by decide +kernel,Large101.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 29) ⟨347500000000,360000000000,384615385,576923077⟩ :=
  ⟨39,by decide +kernel,Large101.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨347500000000,353750000000,576923077,769230770⟩ :=
  ⟨38,by decide +kernel,Large101.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨353750000000,360000000000,576923077,769230770⟩ :=
  ⟨39,by decide +kernel,Large101.l5⟩

def tree : Tree := (.splitK ((.splitY (.leaf 30) ((.splitK (.leaf 36) (.leaf 36))))) ((.splitY (.leaf 29) ((.splitK (.leaf 35) (.leaf 35))))))
def box : Box := ⟨335000000000,360000000000,384615385,769230770⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨⟨l0,⟨l1,l2⟩⟩,⟨l3,⟨l4,l5⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree101

namespace Borcea.ExteriorReplay.LargeTree102
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 25) ⟨360000000000,385000000000,0,384615385⟩ :=
  ⟨42,by decide +kernel,Large102.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 22) ⟨385000000000,410000000000,0,384615385⟩ :=
  ⟨45,by decide +kernel,Large102.l1⟩

def tree : Tree := (.splitK (.leaf 25) (.leaf 22))
def box : Box := ⟨360000000000,410000000000,0,384615385⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.LargeTree102

namespace Borcea.ExteriorReplay.LargeTree103
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 28) ⟨360000000000,372500000000,384615385,576923077⟩ :=
  ⟨40,by decide +kernel,Large103.l0⟩

private theorem l1 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨360000000000,366250000000,576923077,769230770⟩ :=
  ⟨39,by decide +kernel,Large103.l1⟩

private theorem l2 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨366250000000,372500000000,576923077,769230770⟩ :=
  ⟨40,by decide +kernel,Large103.l2⟩

private theorem l3 : Certified 15 (11/20) (1/1000) false (.leaf 32) ⟨372500000000,385000000000,384615385,576923077⟩ :=
  ⟨41,by decide +kernel,Large103.l3⟩

private theorem l4 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨372500000000,378750000000,576923077,769230770⟩ :=
  ⟨41,by decide +kernel,Large103.l4⟩

private theorem l5 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨378750000000,385000000000,576923077,769230770⟩ :=
  ⟨41,by decide +kernel,Large103.l5⟩

private theorem l6 : Certified 15 (11/20) (1/1000) false (.leaf 35) ⟨385000000000,397500000000,384615385,576923077⟩ :=
  ⟨42,by decide +kernel,Large103.l6⟩

private theorem l7 : Certified 15 (11/20) (1/1000) false (.leaf 34) ⟨385000000000,391250000000,576923077,769230770⟩ :=
  ⟨42,by decide +kernel,Large103.l7⟩

private theorem l8 : Certified 15 (11/20) (1/1000) false (.leaf 36) ⟨391250000000,397500000000,576923077,769230770⟩ :=
  ⟨42,by decide +kernel,Large103.l8⟩

private theorem l9 : Certified 15 (11/20) (1/1000) false (.leaf 37) ⟨397500000000,410000000000,384615385,576923077⟩ :=
  ⟨43,by decide +kernel,Large103.l9⟩

private theorem l10 : Certified 15 (11/20) (1/1000) false (.leaf 31) ⟨397500000000,410000000000,576923077,769230770⟩ :=
  ⟨44,by decide +kernel,Large103.l10⟩

def tree : Tree := (.splitK ((.splitK ((.splitY (.leaf 28) ((.splitK (.leaf 35) (.leaf 34))))) ((.splitY (.leaf 32) ((.splitK (.leaf 34) (.leaf 34))))))) ((.splitK ((.splitY (.leaf 35) ((.splitK (.leaf 34) (.leaf 36))))) ((.splitY (.leaf 37) (.leaf 31))))))
def box : Box := ⟨360000000000,410000000000,384615385,769230770⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := ⟨⟨⟨l0,⟨l1,l2⟩⟩,⟨l3,⟨l4,l5⟩⟩⟩,⟨⟨l6,⟨l7,l8⟩⟩,⟨l9,l10⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree103
