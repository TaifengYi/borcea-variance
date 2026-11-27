import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Large112
import Borcea.EndpointArchiveReplay.Large113
import Borcea.EndpointArchiveReplay.Large114
import Borcea.EndpointArchiveReplay.Large115

namespace Borcea.ExteriorReplay.LargeTree112
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (1/1000) false (.leaf 6) ⟨1510000000000,2010000000000,0,192307692⟩ :=
  ⟨208,by decide +kernel,Large112.l0⟩

private theorem l1 : Certified 10 (11/20) (1/1000) false (.leaf 5) ⟨2010000000000,2510000000000,0,192307692⟩ :=
  ⟨259,by decide +kernel,Large112.l1⟩

private theorem l2 : Certified 10 (11/20) (1/1000) false (.leaf 11) ⟨1510000000000,1760000000000,192307692,384615385⟩ :=
  ⟨179,by decide +kernel,Large112.l2⟩

private theorem l3 : Certified 10 (11/20) (1/1000) false (.leaf 10) ⟨1760000000000,2010000000000,192307692,384615385⟩ :=
  ⟨205,by decide +kernel,Large112.l3⟩

private theorem l4 : Certified 10 (11/20) (1/1000) false (.leaf 10) ⟨2010000000000,2260000000000,192307692,384615385⟩ :=
  ⟨229,by decide +kernel,Large112.l4⟩

private theorem l5 : Certified 10 (11/20) (1/1000) false (.leaf 10) ⟨2260000000000,2510000000000,192307692,384615385⟩ :=
  ⟨254,by decide +kernel,Large112.l5⟩

def tree : Tree := (.splitY ((.splitK (.leaf 6) (.leaf 5))) ((.splitK ((.splitK (.leaf 11) (.leaf 10))) ((.splitK (.leaf 10) (.leaf 10))))))
def box : Box := ⟨1510000000000,2510000000000,0,384615385⟩
theorem checked : Certified 10 (11/20) (1/1000) false tree box := ⟨⟨l0,l1⟩,⟨⟨l2,l3⟩,⟨l4,l5⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree112

namespace Borcea.ExteriorReplay.LargeTree113
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (1/1000) false (.leaf 15) ⟨1510000000000,1635000000000,384615385,576923077⟩ :=
  ⟨164,by decide +kernel,Large113.l0⟩

private theorem l1 : Certified 10 (11/20) (1/1000) false (.leaf 15) ⟨1635000000000,1760000000000,384615385,576923077⟩ :=
  ⟨176,by decide +kernel,Large113.l1⟩

private theorem l2 : Certified 10 (11/20) (1/1000) false (.leaf 15) ⟨1760000000000,2010000000000,384615385,576923077⟩ :=
  ⟨201,by decide +kernel,Large113.l2⟩

private theorem l3 : Certified 10 (11/20) (1/1000) false (.leaf 14) ⟨2010000000000,2260000000000,384615385,576923077⟩ :=
  ⟨226,by decide +kernel,Large113.l3⟩

private theorem l4 : Certified 10 (11/20) (1/1000) false (.leaf 14) ⟨2260000000000,2510000000000,384615385,576923077⟩ :=
  ⟨250,by decide +kernel,Large113.l4⟩

def tree : Tree := (.splitK ((.splitK ((.splitK (.leaf 15) (.leaf 15))) (.leaf 15))) ((.splitK (.leaf 14) (.leaf 14))))
def box : Box := ⟨1510000000000,2510000000000,384615385,576923077⟩
theorem checked : Certified 10 (11/20) (1/1000) false tree box := ⟨⟨⟨l0,l1⟩,l2⟩,⟨l3,l4⟩⟩

end Borcea.ExteriorReplay.LargeTree113

namespace Borcea.ExteriorReplay.LargeTree114
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (1/1000) false (.leaf 21) ⟨1510000000000,1635000000000,576923077,769230770⟩ :=
  ⟨161,by decide +kernel,Large114.l0⟩

private theorem l1 : Certified 10 (11/20) (1/1000) false (.leaf 20) ⟨1635000000000,1760000000000,576923077,769230770⟩ :=
  ⟨173,by decide +kernel,Large114.l1⟩

private theorem l2 : Certified 10 (11/20) (1/1000) false (.leaf 20) ⟨1760000000000,1885000000000,576923077,769230770⟩ :=
  ⟨185,by decide +kernel,Large114.l2⟩

private theorem l3 : Certified 10 (11/20) (1/1000) false (.leaf 19) ⟨1885000000000,2010000000000,576923077,769230770⟩ :=
  ⟨197,by decide +kernel,Large114.l3⟩

private theorem l4 : Certified 10 (11/20) (1/1000) false (.leaf 19) ⟨2010000000000,2135000000000,576923077,769230770⟩ :=
  ⟨209,by decide +kernel,Large114.l4⟩

private theorem l5 : Certified 10 (11/20) (1/1000) false (.leaf 19) ⟨2135000000000,2260000000000,576923077,769230770⟩ :=
  ⟨221,by decide +kernel,Large114.l5⟩

private theorem l6 : Certified 10 (11/20) (1/1000) false (.leaf 18) ⟨2260000000000,2385000000000,576923077,769230770⟩ :=
  ⟨233,by decide +kernel,Large114.l6⟩

private theorem l7 : Certified 10 (11/20) (1/1000) false (.leaf 18) ⟨2385000000000,2510000000000,576923077,769230770⟩ :=
  ⟨245,by decide +kernel,Large114.l7⟩

def tree : Tree := (.splitK ((.splitK ((.splitK (.leaf 21) (.leaf 20))) ((.splitK (.leaf 20) (.leaf 19))))) ((.splitK ((.splitK (.leaf 19) (.leaf 19))) ((.splitK (.leaf 18) (.leaf 18))))))
def box : Box := ⟨1510000000000,2510000000000,576923077,769230770⟩
theorem checked : Certified 10 (11/20) (1/1000) false tree box := ⟨⟨⟨l0,l1⟩,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,⟨l6,l7⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree114

namespace Borcea.ExteriorReplay.LargeTree115
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 10 (11/20) (1/1000) false (.leaf 5) ⟨2510000000000,3510000000000,0,192307692⟩ :=
  ⟨360,by decide +kernel,Large115.l0⟩

private theorem l1 : Certified 10 (11/20) (1/1000) false (.leaf 10) ⟨2510000000000,3010000000000,192307692,384615385⟩ :=
  ⟨303,by decide +kernel,Large115.l1⟩

private theorem l2 : Certified 10 (11/20) (1/1000) false (.leaf 9) ⟨3010000000000,3510000000000,192307692,384615385⟩ :=
  ⟨353,by decide +kernel,Large115.l2⟩

private theorem l3 : Certified 10 (11/20) (1/1000) false (.leaf 14) ⟨2510000000000,2760000000000,384615385,576923077⟩ :=
  ⟨274,by decide +kernel,Large115.l3⟩

private theorem l4 : Certified 10 (11/20) (1/1000) false (.leaf 14) ⟨2760000000000,3010000000000,384615385,576923077⟩ :=
  ⟨298,by decide +kernel,Large115.l4⟩

private theorem l5 : Certified 10 (11/20) (1/1000) false (.leaf 13) ⟨3010000000000,3260000000000,384615385,576923077⟩ :=
  ⟨323,by decide +kernel,Large115.l5⟩

private theorem l6 : Certified 10 (11/20) (1/1000) false (.leaf 13) ⟨3260000000000,3510000000000,384615385,576923077⟩ :=
  ⟨347,by decide +kernel,Large115.l6⟩

private theorem l7 : Certified 10 (11/20) (1/1000) false (.leaf 18) ⟨2510000000000,2635000000000,576923077,769230770⟩ :=
  ⟨257,by decide +kernel,Large115.l7⟩

private theorem l8 : Certified 10 (11/20) (1/1000) false (.leaf 19) ⟨2635000000000,2760000000000,576923077,769230770⟩ :=
  ⟨268,by decide +kernel,Large115.l8⟩

private theorem l9 : Certified 10 (11/20) (1/1000) false (.leaf 19) ⟨2760000000000,3010000000000,576923077,769230770⟩ :=
  ⟨292,by decide +kernel,Large115.l9⟩

private theorem l10 : Certified 10 (11/20) (1/1000) false (.leaf 18) ⟨3010000000000,3260000000000,576923077,769230770⟩ :=
  ⟨316,by decide +kernel,Large115.l10⟩

private theorem l11 : Certified 10 (11/20) (1/1000) false (.leaf 18) ⟨3260000000000,3510000000000,576923077,769230770⟩ :=
  ⟨340,by decide +kernel,Large115.l11⟩

def tree : Tree := (.splitY ((.splitY (.leaf 5) ((.splitK (.leaf 10) (.leaf 9))))) ((.splitY ((.splitK ((.splitK (.leaf 14) (.leaf 14))) ((.splitK (.leaf 13) (.leaf 13))))) ((.splitK ((.splitK ((.splitK (.leaf 18) (.leaf 19))) (.leaf 19))) ((.splitK (.leaf 18) (.leaf 18))))))))
def box : Box := ⟨2510000000000,3510000000000,0,769230770⟩
theorem checked : Certified 10 (11/20) (1/1000) false tree box := ⟨⟨l0,⟨l1,l2⟩⟩,⟨⟨⟨l3,l4⟩,⟨l5,l6⟩⟩,⟨⟨⟨l7,l8⟩,l9⟩,⟨l10,l11⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree115
