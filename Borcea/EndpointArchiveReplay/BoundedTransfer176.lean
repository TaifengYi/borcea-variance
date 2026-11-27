import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveReplay.Bounded176
import Borcea.EndpointArchiveReplay.Bounded177
import Borcea.EndpointArchiveReplay.Bounded178
import Borcea.EndpointArchiveReplay.Bounded179
import Borcea.EndpointArchiveReplay.Bounded180
import Borcea.EndpointArchiveReplay.Bounded181
import Borcea.EndpointArchiveReplay.Bounded182
import Borcea.EndpointArchiveReplay.Bounded183

namespace Borcea.ExteriorReplay.BoundedTree176
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 35) ⟨470625000000,479203125000,1217948718,1330128205⟩ :=
  ⟨48,by decide +kernel,Bounded176.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨470625000000,474914062500,1330128205,1442307692⟩ :=
  ⟨48,by decide +kernel,Bounded176.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨474914062500,479203125000,1330128205,1442307692⟩ :=
  ⟨48,by decide +kernel,Bounded176.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 34) ⟨479203125000,487781250000,1217948718,1330128205⟩ :=
  ⟨49,by decide +kernel,Bounded176.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨479203125000,483492187500,1330128205,1442307692⟩ :=
  ⟨49,by decide +kernel,Bounded176.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 36) ⟨483492187500,487781250000,1330128205,1442307692⟩ :=
  ⟨49,by decide +kernel,Bounded176.l5⟩

def tree : Tree := (.splitK ((.splitY (.leaf 35) ((.splitK (.leaf 36) (.leaf 36))))) ((.splitY (.leaf 34) ((.splitK (.leaf 36) (.leaf 36))))))
def box : Box := ⟨470625000000,487781250000,1217948718,1442307692⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,⟨l1,l2⟩⟩,⟨l3,⟨l4,l5⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree176

namespace Borcea.ExteriorReplay.BoundedTree177
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨470625000000,474914062500,1442307692,1498397435⟩ :=
  ⟨47,by decide +kernel,Bounded177.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨470625000000,472769531250,1498397435,1554487179⟩ :=
  ⟨47,by decide +kernel,Bounded177.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨472769531250,474914062500,1498397435,1554487179⟩ :=
  ⟨47,by decide +kernel,Bounded177.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 37) ⟨474914062500,479203125000,1442307692,1498397435⟩ :=
  ⟨48,by decide +kernel,Bounded177.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨474914062500,479203125000,1498397435,1554487179⟩ :=
  ⟨48,by decide +kernel,Bounded177.l4⟩

def tree : Tree := (.splitK ((.splitY (.leaf 37) ((.splitK (.leaf 38) (.leaf 38))))) ((.splitY (.leaf 37) (.leaf 38))))
def box : Box := ⟨470625000000,479203125000,1442307692,1554487179⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,⟨l1,l2⟩⟩,⟨l3,l4⟩⟩

end Borcea.ExteriorReplay.BoundedTree177

namespace Borcea.ExteriorReplay.BoundedTree178
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨470625000000,472769531250,1554487179,1582532051⟩ :=
  ⟨47,by decide +kernel,Bounded178.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨470625000000,472769531250,1582532051,1610576923⟩ :=
  ⟨47,by decide +kernel,Bounded178.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 38) ⟨472769531250,474914062500,1554487179,1582532051⟩ :=
  ⟨47,by decide +kernel,Bounded178.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨472769531250,474914062500,1582532051,1610576923⟩ :=
  ⟨47,by decide +kernel,Bounded178.l3⟩

def tree : Tree := (.splitK ((.splitY (.leaf 38) (.leaf 39))) ((.splitY (.leaf 38) (.leaf 39))))
def box : Box := ⟨470625000000,474914062500,1554487179,1610576923⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,l1⟩,⟨l2,l3⟩⟩

end Borcea.ExteriorReplay.BoundedTree178

namespace Borcea.ExteriorReplay.BoundedTree179
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨470625000000,471697265625,1610576923,1624599359⟩ :=
  ⟨47,by decide +kernel,Bounded179.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨470625000000,471697265625,1624599359,1638621795⟩ :=
  ⟨47,by decide +kernel,Bounded179.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨471697265625,472769531250,1610576923,1624599359⟩ :=
  ⟨47,by decide +kernel,Bounded179.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨471697265625,472769531250,1624599359,1638621795⟩ :=
  ⟨47,by decide +kernel,Bounded179.l3⟩

def tree : Tree := (.splitK ((.splitY (.leaf 39) (.leaf 39))) ((.splitY (.leaf 39) (.leaf 39))))
def box : Box := ⟨470625000000,472769531250,1610576923,1638621795⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,l1⟩,⟨l2,l3⟩⟩

end Borcea.ExteriorReplay.BoundedTree179

namespace Borcea.ExteriorReplay.BoundedTree180
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨470625000000,471161132812,1638621795,1652644231⟩ :=
  ⟨47,by decide +kernel,Bounded180.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨471161132812,471697265625,1638621795,1652644231⟩ :=
  ⟨47,by decide +kernel,Bounded180.l1⟩

def tree : Tree := (.splitK (.leaf 39) (.leaf 39))
def box : Box := ⟨470625000000,471697265625,1638621795,1652644231⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨l0,l1⟩

end Borcea.ExteriorReplay.BoundedTree180

namespace Borcea.ExteriorReplay.BoundedTree181
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨470625000000,471161132812,1652644231,1659655449⟩ :=
  ⟨47,by decide +kernel,Bounded181.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨470625000000,470893066406,1659655449,1663161058⟩ :=
  ⟨47,by decide +kernel,Bounded181.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨470625000000,470893066406,1663161058,1666666667⟩ :=
  ⟨47,by decide +kernel,Bounded181.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨470893066406,471161132812,1659655449,1663161058⟩ :=
  ⟨47,by decide +kernel,Bounded181.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨470893066406,471161132812,1663161058,1666666667⟩ :=
  ⟨47,by decide +kernel,Bounded181.l4⟩

def tree : Tree := (.splitY (.leaf 39) ((.splitK ((.splitY (.leaf 39) (.leaf 39))) ((.splitY (.leaf 39) (.leaf 39))))))
def box : Box := ⟨470625000000,471161132812,1652644231,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨l0,⟨⟨l1,l2⟩,⟨l3,l4⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree181

namespace Borcea.ExteriorReplay.BoundedTree182
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨471161132812,471697265625,1652644231,1659655449⟩ :=
  ⟨47,by decide +kernel,Bounded182.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨471161132812,471429199218,1659655449,1663161058⟩ :=
  ⟨47,by decide +kernel,Bounded182.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨471161132812,471429199218,1663161058,1666666667⟩ :=
  ⟨47,by decide +kernel,Bounded182.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨471429199218,471697265625,1659655449,1666666667⟩ :=
  ⟨47,by decide +kernel,Bounded182.l3⟩

def tree : Tree := (.splitY (.leaf 39) ((.splitK ((.splitY (.leaf 39) (.leaf 39))) (.leaf 39))))
def box : Box := ⟨471161132812,471697265625,1652644231,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨l0,⟨⟨l1,l2⟩,l3⟩⟩

end Borcea.ExteriorReplay.BoundedTree182

namespace Borcea.ExteriorReplay.BoundedTree183
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem l0 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨471697265625,472233398437,1638621795,1652644231⟩ :=
  ⟨47,by decide +kernel,Bounded183.l0⟩

private theorem l1 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨472233398437,472769531250,1638621795,1652644231⟩ :=
  ⟨47,by decide +kernel,Bounded183.l1⟩

private theorem l2 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨471697265625,472233398437,1652644231,1659655449⟩ :=
  ⟨47,by decide +kernel,Bounded183.l2⟩

private theorem l3 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨471697265625,471965332031,1659655449,1666666667⟩ :=
  ⟨47,by decide +kernel,Bounded183.l3⟩

private theorem l4 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨471965332031,472233398437,1659655449,1666666667⟩ :=
  ⟨47,by decide +kernel,Bounded183.l4⟩

private theorem l5 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨472233398437,472769531250,1652644231,1659655449⟩ :=
  ⟨47,by decide +kernel,Bounded183.l5⟩

private theorem l6 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨472233398437,472501464843,1659655449,1666666667⟩ :=
  ⟨47,by decide +kernel,Bounded183.l6⟩

private theorem l7 : Certified 9 (11/20) (17/2500) true (.leaf 39) ⟨472501464843,472769531250,1659655449,1666666667⟩ :=
  ⟨47,by decide +kernel,Bounded183.l7⟩

def tree : Tree := (.splitY ((.splitK (.leaf 39) (.leaf 39))) ((.splitK ((.splitY (.leaf 39) ((.splitK (.leaf 39) (.leaf 39))))) ((.splitY (.leaf 39) ((.splitK (.leaf 39) (.leaf 39))))))))
def box : Box := ⟨471697265625,472769531250,1638621795,1666666667⟩
theorem checked : Certified 9 (11/20) (17/2500) true tree box := ⟨⟨l0,l1⟩,⟨⟨l2,⟨l3,l4⟩⟩,⟨l5,⟨l6,l7⟩⟩⟩⟩

end Borcea.ExteriorReplay.BoundedTree183
