import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Large008
import Borcea.EndpointArchiveReplay.Large009
import Borcea.EndpointArchiveReplay.Large010
import Borcea.EndpointArchiveReplay.Large011
import Borcea.EndpointArchiveReplay.Large012
import Borcea.EndpointArchiveReplay.Large013
import Borcea.EndpointArchiveReplay.Large014
import Borcea.EndpointArchiveReplay.Large015

namespace Borcea.ExteriorReplay.LargeTree008
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 13 (2/5) (1/1000) false (.leaf 26) ⟨140000000000,145000000000,0,266666667⟩ :=
  ⟨17,by decide +kernel,Large008.l0⟩

def tree : Tree := .leaf 26
def box : Box := ⟨140000000000,145000000000,0,266666667⟩
theorem checked : Certified 13 (2/5) (1/1000) false tree box := l0

end Borcea.ExteriorReplay.LargeTree008

namespace Borcea.ExteriorReplay.LargeTree009
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 13 (2/5) (1/1000) false (.leaf 24) ⟨140000000000,142500000000,266666667,400000000⟩ :=
  ⟨17,by decide +kernel,Large009.l0⟩

def tree : Tree := .leaf 24
def box : Box := ⟨140000000000,142500000000,266666667,400000000⟩
theorem checked : Certified 13 (2/5) (1/1000) false tree box := l0

end Borcea.ExteriorReplay.LargeTree009

namespace Borcea.ExteriorReplay.LargeTree010
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 13 (2/5) (1/1000) false (.leaf 21) ⟨140000000000,141250000000,400000000,466666667⟩ :=
  ⟨18,by decide +kernel,Large010.l0⟩

def tree : Tree := .leaf 21
def box : Box := ⟨140000000000,141250000000,400000000,466666667⟩
theorem checked : Certified 13 (2/5) (1/1000) false tree box := l0

end Borcea.ExteriorReplay.LargeTree010

namespace Borcea.ExteriorReplay.LargeTree011
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 13 (2/5) (1/1000) false (.leaf 30) ⟨140000000000,140625000000,466666667,500000000⟩ :=
  ⟨16,by decide +kernel,Large011.l0⟩

def tree : Tree := .leaf 30
def box : Box := ⟨140000000000,140625000000,466666667,500000000⟩
theorem checked : Certified 13 (2/5) (1/1000) false tree box := l0

end Borcea.ExteriorReplay.LargeTree011

namespace Borcea.ExteriorReplay.LargeTree012
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨140000000000,140312500000,500000000,516666667⟩ :=
  ⟨16,by decide +kernel,Large012.l0⟩

def tree : Tree := .leaf 31
def box : Box := ⟨140000000000,140312500000,500000000,516666667⟩
theorem checked : Certified 13 (2/5) (1/1000) false tree box := l0

end Borcea.ExteriorReplay.LargeTree012

namespace Borcea.ExteriorReplay.LargeTree013
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨140000000000,140156250000,516666667,525000000⟩ :=
  ⟨16,by decide +kernel,Large013.l0⟩

private theorem l1 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨140000000000,140078125000,525000000,529166667⟩ :=
  ⟨16,by decide +kernel,Large013.l1⟩

private theorem l2 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨140000000000,140039062500,529166667,533333334⟩ :=
  ⟨16,by decide +kernel,Large013.l2⟩

private theorem l3 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨140039062500,140078125000,529166667,533333334⟩ :=
  ⟨16,by decide +kernel,Large013.l3⟩

private theorem l4 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨140078125000,140156250000,525000000,529166667⟩ :=
  ⟨16,by decide +kernel,Large013.l4⟩

private theorem l5 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨140078125000,140117187500,529166667,533333334⟩ :=
  ⟨16,by decide +kernel,Large013.l5⟩

private theorem l6 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨140117187500,140156250000,529166667,533333334⟩ :=
  ⟨16,by decide +kernel,Large013.l6⟩

def tree : Tree := (.splitY (.leaf 31) ((.splitK ((.splitY (.leaf 31) ((.splitK (.leaf 31) (.leaf 31))))) ((.splitY (.leaf 31) ((.splitK (.leaf 31) (.leaf 31))))))))
def box : Box := ⟨140000000000,140156250000,516666667,533333334⟩
theorem checked : Certified 13 (2/5) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree013

namespace Borcea.ExteriorReplay.LargeTree014
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨140156250000,140312500000,516666667,525000000⟩ :=
  ⟨16,by decide +kernel,Large014.l0⟩

private theorem l1 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨140156250000,140234375000,525000000,529166667⟩ :=
  ⟨16,by decide +kernel,Large014.l1⟩

private theorem l2 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨140156250000,140195312500,529166667,533333334⟩ :=
  ⟨16,by decide +kernel,Large014.l2⟩

private theorem l3 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨140195312500,140234375000,529166667,533333334⟩ :=
  ⟨16,by decide +kernel,Large014.l3⟩

private theorem l4 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨140234375000,140312500000,525000000,529166667⟩ :=
  ⟨16,by decide +kernel,Large014.l4⟩

private theorem l5 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨140234375000,140312500000,529166667,533333334⟩ :=
  ⟨16,by decide +kernel,Large014.l5⟩

def tree : Tree := (.splitY (.leaf 31) ((.splitK ((.splitY (.leaf 31) ((.splitK (.leaf 31) (.leaf 31))))) ((.splitY (.leaf 31) (.leaf 31))))))
def box : Box := ⟨140156250000,140312500000,516666667,533333334⟩
theorem checked : Certified 13 (2/5) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,l5⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree014

namespace Borcea.ExteriorReplay.LargeTree015
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨140312500000,140625000000,500000000,516666667⟩ :=
  ⟨16,by decide +kernel,Large015.l0⟩

private theorem l1 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨140312500000,140468750000,516666667,525000000⟩ :=
  ⟨16,by decide +kernel,Large015.l1⟩

private theorem l2 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨140312500000,140390625000,525000000,529166667⟩ :=
  ⟨16,by decide +kernel,Large015.l2⟩

private theorem l3 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨140312500000,140390625000,529166667,533333334⟩ :=
  ⟨16,by decide +kernel,Large015.l3⟩

private theorem l4 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨140390625000,140468750000,525000000,529166667⟩ :=
  ⟨16,by decide +kernel,Large015.l4⟩

private theorem l5 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨140390625000,140468750000,529166667,533333334⟩ :=
  ⟨16,by decide +kernel,Large015.l5⟩

private theorem l6 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨140468750000,140625000000,516666667,525000000⟩ :=
  ⟨16,by decide +kernel,Large015.l6⟩

private theorem l7 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨140468750000,140546875000,525000000,529166667⟩ :=
  ⟨16,by decide +kernel,Large015.l7⟩

private theorem l8 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨140468750000,140546875000,529166667,533333334⟩ :=
  ⟨16,by decide +kernel,Large015.l8⟩

private theorem l9 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨140546875000,140625000000,525000000,529166667⟩ :=
  ⟨16,by decide +kernel,Large015.l9⟩

private theorem l10 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨140546875000,140625000000,529166667,533333334⟩ :=
  ⟨16,by decide +kernel,Large015.l10⟩

def tree : Tree := (.splitY (.leaf 31) ((.splitK ((.splitY (.leaf 31) ((.splitK ((.splitY (.leaf 31) (.leaf 31))) ((.splitY (.leaf 31) (.leaf 31))))))) ((.splitY (.leaf 31) ((.splitK ((.splitY (.leaf 31) (.leaf 31))) ((.splitY (.leaf 31) (.leaf 31))))))))))
def box : Box := ⟨140312500000,140625000000,500000000,533333334⟩
theorem checked : Certified 13 (2/5) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨⟨l2,l3⟩,⟨l4,l5⟩⟩⟩,⟨l6,⟨⟨l7,l8⟩,⟨l9,l10⟩⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree015
