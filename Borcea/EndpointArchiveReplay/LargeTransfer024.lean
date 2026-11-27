import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Large024
import Borcea.EndpointArchiveReplay.Large025
import Borcea.EndpointArchiveReplay.Large026
import Borcea.EndpointArchiveReplay.Large027
import Borcea.EndpointArchiveReplay.Large028
import Borcea.EndpointArchiveReplay.Large029
import Borcea.EndpointArchiveReplay.Large030
import Borcea.EndpointArchiveReplay.Large031

namespace Borcea.ExteriorReplay.LargeTree024
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 13 (2/5) (1/1000) false (.leaf 18) ⟨150000000000,160000000000,0,266666667⟩ :=
  ⟨19,by decide +kernel,Large024.l0⟩

private theorem l1 : Certified 13 (2/5) (1/1000) false (.leaf 23) ⟨150000000000,155000000000,266666667,400000000⟩ :=
  ⟨18,by decide +kernel,Large024.l1⟩

private theorem l2 : Certified 13 (2/5) (1/1000) false (.leaf 25) ⟨150000000000,152500000000,400000000,533333334⟩ :=
  ⟨19,by decide +kernel,Large024.l2⟩

private theorem l3 : Certified 13 (2/5) (1/1000) false (.leaf 25) ⟨152500000000,155000000000,400000000,533333334⟩ :=
  ⟨19,by decide +kernel,Large024.l3⟩

private theorem l4 : Certified 13 (2/5) (1/1000) false (.leaf 20) ⟨155000000000,157500000000,266666667,400000000⟩ :=
  ⟨19,by decide +kernel,Large024.l4⟩

private theorem l5 : Certified 13 (2/5) (1/1000) false (.leaf 26) ⟨155000000000,157500000000,400000000,533333334⟩ :=
  ⟨19,by decide +kernel,Large024.l5⟩

private theorem l6 : Certified 13 (2/5) (1/1000) false (.leaf 20) ⟨157500000000,160000000000,266666667,400000000⟩ :=
  ⟨19,by decide +kernel,Large024.l6⟩

private theorem l7 : Certified 13 (2/5) (1/1000) false (.leaf 26) ⟨157500000000,160000000000,400000000,533333334⟩ :=
  ⟨19,by decide +kernel,Large024.l7⟩

def tree : Tree := (.splitY (.leaf 18) ((.splitK ((.splitY (.leaf 23) ((.splitK (.leaf 25) (.leaf 25))))) ((.splitK ((.splitY (.leaf 20) (.leaf 26))) ((.splitY (.leaf 20) (.leaf 26))))))))
def box : Box := ⟨150000000000,160000000000,0,533333334⟩
theorem checked : Certified 13 (2/5) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨⟨l4,l5⟩,⟨l6,l7⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree024

namespace Borcea.ExteriorReplay.LargeTree025
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 13 (2/5) (1/1000) false (.leaf 20) ⟨160000000000,170000000000,0,300000000⟩ :=
  ⟨20,by decide +kernel,Large025.l0⟩

private theorem l1 : Certified 13 (2/5) (1/1000) false (.leaf 25) ⟨160000000000,165000000000,300000000,450000000⟩ :=
  ⟨19,by decide +kernel,Large025.l1⟩

private theorem l2 : Certified 13 (2/5) (1/1000) false (.leaf 26) ⟨160000000000,162500000000,450000000,525000000⟩ :=
  ⟨19,by decide +kernel,Large025.l2⟩

private theorem l3 : Certified 13 (2/5) (1/1000) false (.leaf 27) ⟨160000000000,161250000000,525000000,600000000⟩ :=
  ⟨19,by decide +kernel,Large025.l3⟩

private theorem l4 : Certified 13 (2/5) (1/1000) false (.leaf 27) ⟨161250000000,162500000000,525000000,600000000⟩ :=
  ⟨19,by decide +kernel,Large025.l4⟩

private theorem l5 : Certified 13 (2/5) (1/1000) false (.leaf 26) ⟨162500000000,165000000000,450000000,525000000⟩ :=
  ⟨19,by decide +kernel,Large025.l5⟩

private theorem l6 : Certified 13 (2/5) (1/1000) false (.leaf 28) ⟨162500000000,165000000000,525000000,600000000⟩ :=
  ⟨20,by decide +kernel,Large025.l6⟩

private theorem l7 : Certified 13 (2/5) (1/1000) false (.leaf 24) ⟨165000000000,170000000000,300000000,450000000⟩ :=
  ⟨20,by decide +kernel,Large025.l7⟩

private theorem l8 : Certified 13 (2/5) (1/1000) false (.leaf 28) ⟨165000000000,167500000000,450000000,600000000⟩ :=
  ⟨20,by decide +kernel,Large025.l8⟩

private theorem l9 : Certified 13 (2/5) (1/1000) false (.leaf 29) ⟨167500000000,170000000000,450000000,600000000⟩ :=
  ⟨20,by decide +kernel,Large025.l9⟩

def tree : Tree := (.splitY (.leaf 20) ((.splitK ((.splitY (.leaf 25) ((.splitK ((.splitY (.leaf 26) ((.splitK (.leaf 27) (.leaf 27))))) ((.splitY (.leaf 26) (.leaf 28))))))) ((.splitY (.leaf 24) ((.splitK (.leaf 28) (.leaf 29))))))))
def box : Box := ⟨160000000000,170000000000,0,600000000⟩
theorem checked : Certified 13 (2/5) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨⟨l2,⟨l3,l4⟩⟩,⟨l5,l6⟩⟩⟩,⟨l7,⟨l8,l9⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree025

namespace Borcea.ExteriorReplay.LargeTree026
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 13 (2/5) (1/1000) false (.leaf 19) ⟨170000000000,180000000000,0,300000000⟩ :=
  ⟨21,by decide +kernel,Large026.l0⟩

private theorem l1 : Certified 13 (2/5) (1/1000) false (.leaf 24) ⟨170000000000,175000000000,300000000,450000000⟩ :=
  ⟨20,by decide +kernel,Large026.l1⟩

private theorem l2 : Certified 13 (2/5) (1/1000) false (.leaf 29) ⟨170000000000,172500000000,450000000,600000000⟩ :=
  ⟨20,by decide +kernel,Large026.l2⟩

private theorem l3 : Certified 13 (2/5) (1/1000) false (.leaf 29) ⟨172500000000,175000000000,450000000,600000000⟩ :=
  ⟨21,by decide +kernel,Large026.l3⟩

private theorem l4 : Certified 13 (2/5) (1/1000) false (.leaf 23) ⟨175000000000,180000000000,300000000,450000000⟩ :=
  ⟨21,by decide +kernel,Large026.l4⟩

private theorem l5 : Certified 13 (2/5) (1/1000) false (.leaf 29) ⟨175000000000,177500000000,450000000,600000000⟩ :=
  ⟨21,by decide +kernel,Large026.l5⟩

private theorem l6 : Certified 13 (2/5) (1/1000) false (.leaf 29) ⟨177500000000,180000000000,450000000,600000000⟩ :=
  ⟨21,by decide +kernel,Large026.l6⟩

def tree : Tree := (.splitY (.leaf 19) ((.splitK ((.splitY (.leaf 24) ((.splitK (.leaf 29) (.leaf 29))))) ((.splitY (.leaf 23) ((.splitK (.leaf 29) (.leaf 29))))))))
def box : Box := ⟨170000000000,180000000000,0,600000000⟩
theorem checked : Certified 13 (2/5) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨l2,l3⟩⟩,⟨l4,⟨l5,l6⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree026

namespace Borcea.ExteriorReplay.LargeTree027
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 13 (2/5) (1/1000) false (.leaf 21) ⟨180000000000,190000000000,0,333333333⟩ :=
  ⟨22,by decide +kernel,Large027.l0⟩

private theorem l1 : Certified 13 (2/5) (1/1000) false (.leaf 26) ⟨180000000000,185000000000,333333333,500000000⟩ :=
  ⟨21,by decide +kernel,Large027.l1⟩

private theorem l2 : Certified 13 (2/5) (1/1000) false (.leaf 28) ⟨180000000000,182500000000,500000000,583333333⟩ :=
  ⟨21,by decide +kernel,Large027.l2⟩

private theorem l3 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨180000000000,182500000000,583333333,666666667⟩ :=
  ⟨21,by decide +kernel,Large027.l3⟩

private theorem l4 : Certified 13 (2/5) (1/1000) false (.leaf 28) ⟨182500000000,185000000000,500000000,583333333⟩ :=
  ⟨21,by decide +kernel,Large027.l4⟩

private theorem l5 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨182500000000,185000000000,583333333,666666667⟩ :=
  ⟨21,by decide +kernel,Large027.l5⟩

private theorem l6 : Certified 13 (2/5) (1/1000) false (.leaf 26) ⟨185000000000,190000000000,333333333,500000000⟩ :=
  ⟨22,by decide +kernel,Large027.l6⟩

private theorem l7 : Certified 13 (2/5) (1/1000) false (.leaf 28) ⟨185000000000,187500000000,500000000,583333333⟩ :=
  ⟨22,by decide +kernel,Large027.l7⟩

private theorem l8 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨185000000000,187500000000,583333333,666666667⟩ :=
  ⟨22,by decide +kernel,Large027.l8⟩

private theorem l9 : Certified 13 (2/5) (1/1000) false (.leaf 27) ⟨187500000000,190000000000,500000000,583333333⟩ :=
  ⟨22,by decide +kernel,Large027.l9⟩

private theorem l10 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨187500000000,190000000000,583333333,666666667⟩ :=
  ⟨22,by decide +kernel,Large027.l10⟩

def tree : Tree := (.splitY (.leaf 21) ((.splitK ((.splitY (.leaf 26) ((.splitK ((.splitY (.leaf 28) (.leaf 31))) ((.splitY (.leaf 28) (.leaf 31))))))) ((.splitY (.leaf 26) ((.splitK ((.splitY (.leaf 28) (.leaf 31))) ((.splitY (.leaf 27) (.leaf 31))))))))))
def box : Box := ⟨180000000000,190000000000,0,666666667⟩
theorem checked : Certified 13 (2/5) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨⟨l2,l3⟩,⟨l4,l5⟩⟩⟩,⟨l6,⟨⟨l7,l8⟩,⟨l9,l10⟩⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree027

namespace Borcea.ExteriorReplay.LargeTree028
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 13 (2/5) (1/1000) false (.leaf 20) ⟨190000000000,200000000000,0,333333333⟩ :=
  ⟨23,by decide +kernel,Large028.l0⟩

private theorem l1 : Certified 13 (2/5) (1/1000) false (.leaf 25) ⟨190000000000,195000000000,333333333,500000000⟩ :=
  ⟨23,by decide +kernel,Large028.l1⟩

private theorem l2 : Certified 13 (2/5) (1/1000) false (.leaf 27) ⟨190000000000,192500000000,500000000,583333333⟩ :=
  ⟨22,by decide +kernel,Large028.l2⟩

private theorem l3 : Certified 13 (2/5) (1/1000) false (.leaf 31) ⟨190000000000,192500000000,583333333,666666667⟩ :=
  ⟨22,by decide +kernel,Large028.l3⟩

private theorem l4 : Certified 13 (2/5) (1/1000) false (.leaf 32) ⟨192500000000,195000000000,500000000,666666667⟩ :=
  ⟨22,by decide +kernel,Large028.l4⟩

private theorem l5 : Certified 13 (2/5) (1/1000) false (.leaf 25) ⟨195000000000,200000000000,333333333,500000000⟩ :=
  ⟨23,by decide +kernel,Large028.l5⟩

private theorem l6 : Certified 13 (2/5) (1/1000) false (.leaf 32) ⟨195000000000,197500000000,500000000,666666667⟩ :=
  ⟨23,by decide +kernel,Large028.l6⟩

private theorem l7 : Certified 13 (2/5) (1/1000) false (.leaf 32) ⟨197500000000,200000000000,500000000,666666667⟩ :=
  ⟨23,by decide +kernel,Large028.l7⟩

def tree : Tree := (.splitY (.leaf 20) ((.splitK ((.splitY (.leaf 25) ((.splitK ((.splitY (.leaf 27) (.leaf 31))) (.leaf 32))))) ((.splitY (.leaf 25) ((.splitK (.leaf 32) (.leaf 32))))))))
def box : Box := ⟨190000000000,200000000000,0,666666667⟩
theorem checked : Certified 13 (2/5) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨⟨l2,l3⟩,l4⟩⟩,⟨l5,⟨l6,l7⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree028

namespace Borcea.ExteriorReplay.LargeTree029
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 13 (11/20) (1/1000) false (.leaf 21) ⟨200000000000,210000000000,0,350000000⟩ :=
  ⟨24,by decide +kernel,Large029.l0⟩

private theorem l1 : Certified 13 (11/20) (1/1000) false (.leaf 26) ⟨200000000000,205000000000,350000000,525000000⟩ :=
  ⟨24,by decide +kernel,Large029.l1⟩

private theorem l2 : Certified 13 (11/20) (1/1000) false (.leaf 28) ⟨200000000000,202500000000,525000000,612500000⟩ :=
  ⟨23,by decide +kernel,Large029.l2⟩

private theorem l3 : Certified 13 (11/20) (1/1000) false (.leaf 32) ⟨200000000000,202500000000,612500000,700000001⟩ :=
  ⟨23,by decide +kernel,Large029.l3⟩

private theorem l4 : Certified 13 (11/20) (1/1000) false (.leaf 28) ⟨202500000000,205000000000,525000000,612500000⟩ :=
  ⟨23,by decide +kernel,Large029.l4⟩

private theorem l5 : Certified 13 (11/20) (1/1000) false (.leaf 32) ⟨202500000000,205000000000,612500000,700000001⟩ :=
  ⟨23,by decide +kernel,Large029.l5⟩

private theorem l6 : Certified 13 (11/20) (1/1000) false (.leaf 26) ⟨205000000000,210000000000,350000000,525000000⟩ :=
  ⟨24,by decide +kernel,Large029.l6⟩

private theorem l7 : Certified 13 (11/20) (1/1000) false (.leaf 33) ⟨205000000000,207500000000,525000000,700000001⟩ :=
  ⟨24,by decide +kernel,Large029.l7⟩

private theorem l8 : Certified 13 (11/20) (1/1000) false (.leaf 33) ⟨207500000000,210000000000,525000000,700000001⟩ :=
  ⟨24,by decide +kernel,Large029.l8⟩

def tree : Tree := (.splitY (.leaf 21) ((.splitK ((.splitY (.leaf 26) ((.splitK ((.splitY (.leaf 28) (.leaf 32))) ((.splitY (.leaf 28) (.leaf 32))))))) ((.splitY (.leaf 26) ((.splitK (.leaf 33) (.leaf 33))))))))
def box : Box := ⟨200000000000,210000000000,0,700000001⟩
theorem checked : Certified 13 (11/20) (1/1000) false tree box := ⟨l0,⟨⟨l1,⟨⟨l2,l3⟩,⟨l4,l5⟩⟩⟩,⟨l6,⟨l7,l8⟩⟩⟩⟩

end Borcea.ExteriorReplay.LargeTree029

namespace Borcea.ExteriorReplay.LargeTree030
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 21) ⟨210000000000,216250000000,0,360416667⟩ :=
  ⟨25,by decide +kernel,Large030.l0⟩

def tree : Tree := .leaf 21
def box : Box := ⟨210000000000,216250000000,0,360416667⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := l0

end Borcea.ExteriorReplay.LargeTree030

namespace Borcea.ExteriorReplay.LargeTree031
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 15 (11/20) (1/1000) false (.leaf 31) ⟨210000000000,216250000000,360416667,540625000⟩ :=
  ⟨25,by decide +kernel,Large031.l0⟩

def tree : Tree := .leaf 31
def box : Box := ⟨210000000000,216250000000,360416667,540625000⟩
theorem checked : Certified 15 (11/20) (1/1000) false tree box := l0

end Borcea.ExteriorReplay.LargeTree031
