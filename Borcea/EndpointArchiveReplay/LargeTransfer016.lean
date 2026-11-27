import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Large016
import Borcea.EndpointArchiveReplay.Large017
import Borcea.EndpointArchiveReplay.Large018
import Borcea.EndpointArchiveReplay.Large019
import Borcea.EndpointArchiveReplay.Large020
import Borcea.EndpointArchiveReplay.Large021
import Borcea.EndpointArchiveReplay.Large022
import Borcea.EndpointArchiveReplay.Large023

namespace Borcea.ExteriorReplay.LargeTree016
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 13 (2/5) (1/1000) false (.leaf 30) ⟨140625000000,141250000000,466666667,500000000⟩ :=
  ⟨16,by decide +kernel,Large016.l0⟩

def tree : Tree := .leaf 30
def box : Box := ⟨140625000000,141250000000,466666667,500000000⟩
theorem checked : Certified 13 (2/5) (1/1000) false tree box := l0

end Borcea.ExteriorReplay.LargeTree016

namespace Borcea.ExteriorReplay.LargeTree017
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨140625000000,140937500000,500000000,516666667⟩ :=
  ⟨16,by decide +kernel,Large017.l0⟩

private theorem l1 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨140625000000,140781250000,516666667,525000000⟩ :=
  ⟨16,by decide +kernel,Large017.l1⟩

private theorem l2 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨140625000000,140703125000,525000000,529166667⟩ :=
  ⟨16,by decide +kernel,Large017.l2⟩

private theorem l3 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨140625000000,140703125000,529166667,533333334⟩ :=
  ⟨16,by decide +kernel,Large017.l3⟩

private theorem l4 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨140703125000,140781250000,525000000,533333334⟩ :=
  ⟨16,by decide +kernel,Large017.l4⟩

private theorem l5 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨140781250000,140937500000,516666667,525000000⟩ :=
  ⟨16,by decide +kernel,Large017.l5⟩

private theorem l6 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨140781250000,140859375000,525000000,533333334⟩ :=
  ⟨16,by decide +kernel,Large017.l6⟩

private theorem l7 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨140859375000,140937500000,525000000,533333334⟩ :=
  ⟨16,by decide +kernel,Large017.l7⟩

def tree : Tree := (.splitY (.leaf 31) ((.splitK ((.splitY (.leaf 31) ((.splitK ((.splitY (.leaf 31) (.leaf 31))) (.leaf 31))))) ((.splitY (.leaf 31) ((.splitK (.leaf 31) (.leaf 31))))))))
def box : Box := ⟨140625000000,140937500000,500000000,533333334⟩
theorem checked : Certified 13 (2/5) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨⟨l2,l3⟩,l4⟩⟩,⟨l5,⟨l6,l7⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree017

namespace Borcea.ExteriorReplay.LargeTree018
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨140937500000,141250000000,500000000,516666667⟩ :=
  ⟨16,by decide +kernel,Large018.l0⟩

private theorem l1 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨140937500000,141093750000,516666667,525000000⟩ :=
  ⟨16,by decide +kernel,Large018.l1⟩

private theorem l2 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨140937500000,141015625000,525000000,533333334⟩ :=
  ⟨16,by decide +kernel,Large018.l2⟩

private theorem l3 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨141015625000,141093750000,525000000,533333334⟩ :=
  ⟨16,by decide +kernel,Large018.l3⟩

private theorem l4 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨141093750000,141250000000,516666667,525000000⟩ :=
  ⟨16,by decide +kernel,Large018.l4⟩

private theorem l5 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨141093750000,141171875000,525000000,533333334⟩ :=
  ⟨16,by decide +kernel,Large018.l5⟩

private theorem l6 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨141171875000,141250000000,525000000,533333334⟩ :=
  ⟨16,by decide +kernel,Large018.l6⟩

def tree : Tree := (.splitY (.leaf 31) ((.splitK ((.splitY (.leaf 31) ((.splitK (.leaf 31) (.leaf 31))))) ((.splitY (.leaf 31) ((.splitK (.leaf 31) (.leaf 31))))))))
def box : Box := ⟨140937500000,141250000000,500000000,533333334⟩
theorem checked : Certified 13 (2/5) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree018

namespace Borcea.ExteriorReplay.LargeTree019
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 13 (2/5) (1/1000) false (.leaf 22) ⟨141250000000,142500000000,400000000,466666667⟩ :=
  ⟨18,by decide +kernel,Large019.l0⟩

def tree : Tree := .leaf 22
def box : Box := ⟨141250000000,142500000000,400000000,466666667⟩
theorem checked : Certified 13 (2/5) (1/1000) false tree box := l0

end Borcea.ExteriorReplay.LargeTree019

namespace Borcea.ExteriorReplay.LargeTree020
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 13 (2/5) (1/1000) false (.leaf 22) ⟨141250000000,141875000000,466666667,500000000⟩ :=
  ⟨18,by decide +kernel,Large020.l0⟩

private theorem l1 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨141250000000,141562500000,500000000,516666667⟩ :=
  ⟨16,by decide +kernel,Large020.l1⟩

private theorem l2 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨141250000000,141406250000,516666667,525000000⟩ :=
  ⟨16,by decide +kernel,Large020.l2⟩

private theorem l3 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨141250000000,141328125000,525000000,533333334⟩ :=
  ⟨16,by decide +kernel,Large020.l3⟩

private theorem l4 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨141328125000,141406250000,525000000,533333334⟩ :=
  ⟨17,by decide +kernel,Large020.l4⟩

private theorem l5 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨141406250000,141562500000,516666667,525000000⟩ :=
  ⟨16,by decide +kernel,Large020.l5⟩

private theorem l6 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨141406250000,141562500000,525000000,533333334⟩ :=
  ⟨17,by decide +kernel,Large020.l6⟩

private theorem l7 : Certified 13 (2/5) (1/1000) false (.leaf 22) ⟨141562500000,141875000000,500000000,516666667⟩ :=
  ⟨18,by decide +kernel,Large020.l7⟩

private theorem l8 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨141562500000,141718750000,516666667,525000000⟩ :=
  ⟨16,by decide +kernel,Large020.l8⟩

private theorem l9 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨141562500000,141718750000,525000000,533333334⟩ :=
  ⟨17,by decide +kernel,Large020.l9⟩

private theorem l10 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨141718750000,141875000000,516666667,525000000⟩ :=
  ⟨17,by decide +kernel,Large020.l10⟩

private theorem l11 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨141718750000,141875000000,525000000,533333334⟩ :=
  ⟨17,by decide +kernel,Large020.l11⟩

def tree : Tree := (.splitY (.leaf 22) ((.splitK ((.splitY (.leaf 31) ((.splitK ((.splitY (.leaf 31) ((.splitK (.leaf 31) (.leaf 31))))) ((.splitY (.leaf 31) (.leaf 31))))))) ((.splitY (.leaf 22) ((.splitK ((.splitY (.leaf 31) (.leaf 31))) ((.splitY (.leaf 31) (.leaf 31))))))))))
def box : Box := ⟨141250000000,141875000000,466666667,533333334⟩
theorem checked : Certified 13 (2/5) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨⟨l2,⟨l3,l4⟩⟩,⟨l5,l6⟩⟩⟩,⟨l7,⟨⟨l8,l9⟩,⟨l10,l11⟩⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree020

namespace Borcea.ExteriorReplay.LargeTree021
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 13 (2/5) (1/1000) false (.leaf 22) ⟨141875000000,142500000000,466666667,500000000⟩ :=
  ⟨18,by decide +kernel,Large021.l0⟩

private theorem l1 : Certified 13 (2/5) (1/1000) false (.leaf 22) ⟨141875000000,142187500000,500000000,516666667⟩ :=
  ⟨18,by decide +kernel,Large021.l1⟩

private theorem l2 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨141875000000,142031250000,516666667,525000000⟩ :=
  ⟨17,by decide +kernel,Large021.l2⟩

private theorem l3 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨141875000000,142031250000,525000000,533333334⟩ :=
  ⟨17,by decide +kernel,Large021.l3⟩

private theorem l4 : Certified 13 (2/5) (1/1000) false (.leaf 23) ⟨142031250000,142187500000,516666667,533333334⟩ :=
  ⟨18,by decide +kernel,Large021.l4⟩

private theorem l5 : Certified 13 (2/5) (1/1000) false (.leaf 22) ⟨142187500000,142500000000,500000000,516666667⟩ :=
  ⟨18,by decide +kernel,Large021.l5⟩

private theorem l6 : Certified 13 (2/5) (1/1000) false (.leaf 23) ⟨142187500000,142500000000,516666667,533333334⟩ :=
  ⟨18,by decide +kernel,Large021.l6⟩

def tree : Tree := (.splitY (.leaf 22) ((.splitK ((.splitY (.leaf 22) ((.splitK ((.splitY (.leaf 31) (.leaf 31))) (.leaf 23))))) ((.splitY (.leaf 22) (.leaf 23))))))
def box : Box := ⟨141875000000,142500000000,466666667,533333334⟩
theorem checked : Certified 13 (2/5) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨⟨l2,l3⟩,l4⟩⟩,⟨l5,l6⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree021

namespace Borcea.ExteriorReplay.LargeTree022
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 13 (2/5) (1/1000) false (.leaf 25) ⟨142500000000,145000000000,266666667,400000000⟩ :=
  ⟨17,by decide +kernel,Large022.l0⟩

private theorem l1 : Certified 13 (2/5) (1/1000) false (.leaf 22) ⟨142500000000,143750000000,400000000,466666667⟩ :=
  ⟨18,by decide +kernel,Large022.l1⟩

private theorem l2 : Certified 13 (2/5) (1/1000) false (.leaf 22) ⟨142500000000,143125000000,466666667,500000000⟩ :=
  ⟨18,by decide +kernel,Large022.l2⟩

private theorem l3 : Certified 13 (2/5) (1/1000) false (.leaf 23) ⟨142500000000,142812500000,500000000,533333334⟩ :=
  ⟨18,by decide +kernel,Large022.l3⟩

private theorem l4 : Certified 13 (2/5) (1/1000) false (.leaf 23) ⟨142812500000,143125000000,500000000,533333334⟩ :=
  ⟨18,by decide +kernel,Large022.l4⟩

private theorem l5 : Certified 13 (2/5) (1/1000) false (.leaf 23) ⟨143125000000,143750000000,466666667,500000000⟩ :=
  ⟨18,by decide +kernel,Large022.l5⟩

private theorem l6 : Certified 13 (2/5) (1/1000) false (.leaf 23) ⟨143125000000,143750000000,500000000,533333334⟩ :=
  ⟨18,by decide +kernel,Large022.l6⟩

private theorem l7 : Certified 13 (2/5) (1/1000) false (.leaf 24) ⟨143750000000,145000000000,400000000,466666667⟩ :=
  ⟨17,by decide +kernel,Large022.l7⟩

private theorem l8 : Certified 13 (2/5) (1/1000) false (.leaf 23) ⟨143750000000,144375000000,466666667,533333334⟩ :=
  ⟨18,by decide +kernel,Large022.l8⟩

private theorem l9 : Certified 13 (2/5) (1/1000) false (.leaf 23) ⟨144375000000,145000000000,466666667,533333334⟩ :=
  ⟨18,by decide +kernel,Large022.l9⟩

def tree : Tree := (.splitY (.leaf 25) ((.splitK ((.splitY (.leaf 22) ((.splitK ((.splitY (.leaf 22) ((.splitK (.leaf 23) (.leaf 23))))) ((.splitY (.leaf 23) (.leaf 23))))))) ((.splitY (.leaf 24) ((.splitK (.leaf 23) (.leaf 23))))))))
def box : Box := ⟨142500000000,145000000000,266666667,533333334⟩
theorem checked : Certified 13 (2/5) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨⟨l2,⟨l3,l4⟩⟩,⟨l5,l6⟩⟩⟩,⟨l7,⟨l8,l9⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree022

namespace Borcea.ExteriorReplay.LargeTree023
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 13 (2/5) (1/1000) false (.leaf 16) ⟨145000000000,150000000000,0,266666667⟩ :=
  ⟨18,by decide +kernel,Large023.l0⟩

private theorem l1 : Certified 13 (2/5) (1/1000) false (.leaf 27) ⟨145000000000,147500000000,266666667,400000000⟩ :=
  ⟨17,by decide +kernel,Large023.l1⟩

private theorem l2 : Certified 13 (2/5) (1/1000) false (.leaf 24) ⟨145000000000,146250000000,400000000,466666667⟩ :=
  ⟨18,by decide +kernel,Large023.l2⟩

private theorem l3 : Certified 13 (2/5) (1/1000) false (.leaf 24) ⟨145000000000,146250000000,466666667,533333334⟩ :=
  ⟨18,by decide +kernel,Large023.l3⟩

private theorem l4 : Certified 13 (2/5) (1/1000) false (.leaf 24) ⟨146250000000,147500000000,400000000,533333334⟩ :=
  ⟨18,by decide +kernel,Large023.l4⟩

private theorem l5 : Certified 13 (2/5) (1/1000) false (.leaf 21) ⟨147500000000,150000000000,266666667,400000000⟩ :=
  ⟨18,by decide +kernel,Large023.l5⟩

private theorem l6 : Certified 13 (2/5) (1/1000) false (.leaf 24) ⟨147500000000,148750000000,400000000,533333334⟩ :=
  ⟨18,by decide +kernel,Large023.l6⟩

private theorem l7 : Certified 13 (2/5) (1/1000) false (.leaf 24) ⟨148750000000,150000000000,400000000,533333334⟩ :=
  ⟨19,by decide +kernel,Large023.l7⟩

def tree : Tree := (.splitY (.leaf 16) ((.splitK ((.splitY (.leaf 27) ((.splitK ((.splitY (.leaf 24) (.leaf 24))) (.leaf 24))))) ((.splitY (.leaf 21) ((.splitK (.leaf 24) (.leaf 24))))))))
def box : Box := ⟨145000000000,150000000000,0,533333334⟩
theorem checked : Certified 13 (2/5) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨⟨l2,l3⟩,l4⟩⟩,⟨l5,⟨l6,l7⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree023
