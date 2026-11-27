import Borcea.EndpointInnerSignedHighGrid
import Borcea.EndpointInnerStageSection

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

open Borcea.InnerSignedAnnulus.High

private abbrev stageRow1 : Borcea.InnerRatioGrid.Row := ⟨⟨(7/25),(8/25)⟩,⟨(1/6),(333333/1000000)⟩,⟨(57859/1000),(609813/8000)⟩⟩

private theorem stageReceipt1Part0 : prefixAmount stageRow1 (369/500) (9/2) 64 12 = 475118 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=475118) (by rfl) (by decide +kernel)

private theorem stageReceipt1Part1 : prefixAmount stageRow1 (369/500) (9/2) 64 24 = 717302 :=
  section_step (off:=12) (len:=12) (v:=475118) (w:=242184) stageReceipt1Part0 (by decide +kernel)

private theorem stageReceipt1Part2 : prefixAmount stageRow1 (369/500) (9/2) 64 36 = 755923 :=
  section_step (off:=24) (len:=12) (v:=717302) (w:=38621) stageReceipt1Part1 (by decide +kernel)

private theorem stageReceipt1Part3 : prefixAmount stageRow1 (369/500) (9/2) 64 48 = 770579 :=
  section_step (off:=36) (len:=12) (v:=755923) (w:=14656) stageReceipt1Part2 (by decide +kernel)

private theorem stageReceipt1Part4 : prefixAmount stageRow1 (369/500) (9/2) 64 60 = 828644 :=
  section_step (off:=48) (len:=12) (v:=770579) (w:=58065) stageReceipt1Part3 (by decide +kernel)

private theorem stageReceipt1Part5 : prefixAmount stageRow1 (369/500) (9/2) 64 64 = 927364 :=
  section_step (off:=60) (len:=4) (v:=828644) (w:=98720) stageReceipt1Part4 (by decide +kernel)

private theorem stageReceipt1 : Good stageRow1 (369/500) (9/2) (933/1000) 64 :=
  of_section stageReceipt1Part5 (by decide +kernel)

private abbrev stageRow5 : Borcea.InnerRatioGrid.Row := ⟨⟨(7/25),(8/25)⟩,⟨(333333/1000000),(1/2)⟩,⟨(57859/1000),(609813/8000)⟩⟩

private theorem stageReceipt5Part0 : prefixAmount stageRow5 (369/500) (9/2) 64 12 = 247261 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=247261) (by rfl) (by decide +kernel)

private theorem stageReceipt5Part1 : prefixAmount stageRow5 (369/500) (9/2) 64 24 = 325888 :=
  section_step (off:=12) (len:=12) (v:=247261) (w:=78627) stageReceipt5Part0 (by decide +kernel)

private theorem stageReceipt5Part2 : prefixAmount stageRow5 (369/500) (9/2) 64 36 = 354426 :=
  section_step (off:=24) (len:=12) (v:=325888) (w:=28538) stageReceipt5Part1 (by decide +kernel)

private theorem stageReceipt5Part3 : prefixAmount stageRow5 (369/500) (9/2) 64 48 = 501656 :=
  section_step (off:=36) (len:=12) (v:=354426) (w:=147230) stageReceipt5Part2 (by decide +kernel)

private theorem stageReceipt5Part4 : prefixAmount stageRow5 (369/500) (9/2) 64 60 = 784899 :=
  section_step (off:=48) (len:=12) (v:=501656) (w:=283243) stageReceipt5Part3 (by decide +kernel)

private theorem stageReceipt5Part5 : prefixAmount stageRow5 (369/500) (9/2) 64 64 = 877898 :=
  section_step (off:=60) (len:=4) (v:=784899) (w:=92999) stageReceipt5Part4 (by decide +kernel)

private theorem stageReceipt5 : Good stageRow5 (369/500) (9/2) (933/1000) 64 :=
  of_section stageReceipt5Part5 (by decide +kernel)

theorem stage1000Band12 : Covered ⟨⟨(7/25),(8/25)⟩,⟨(1/6),(1/2)⟩,⟨(57859/1000),(1024/5)⟩⟩ (369/500) (9/2) (933/1000) :=
  cutRatio _ _ _ (333333/1000000) _ _ _ _
    (cutMass _ _ _ (262659/2000) _ _ _ _
    (cutMass _ _ _ (378377/4000) _ _ _ _
    (cutMass _ _ _ (609813/8000) _ _ _ _
    (single ⟨⟨(7/25),(8/25)⟩,⟨(1/6),(333333/1000000)⟩,⟨(57859/1000),(609813/8000)⟩⟩ (369/500) (9/2) (933/1000) 64 stageReceipt1)
    (single ⟨⟨(7/25),(8/25)⟩,⟨(1/6),(333333/1000000)⟩,⟨(609813/8000),(378377/4000)⟩⟩ (369/500) (9/2) (933/1000) 32 (by decide +kernel)))
    (single ⟨⟨(7/25),(8/25)⟩,⟨(1/6),(333333/1000000)⟩,⟨(378377/4000),(262659/2000)⟩⟩ (369/500) (9/2) (933/1000) 16 (by decide +kernel)))
    (single ⟨⟨(7/25),(8/25)⟩,⟨(1/6),(333333/1000000)⟩,⟨(262659/2000),(1024/5)⟩⟩ (369/500) (9/2) (933/1000) 16 (by decide +kernel)))
    (cutMass _ _ _ (262659/2000) _ _ _ _
    (cutMass _ _ _ (378377/4000) _ _ _ _
    (cutMass _ _ _ (609813/8000) _ _ _ _
    (single ⟨⟨(7/25),(8/25)⟩,⟨(333333/1000000),(1/2)⟩,⟨(57859/1000),(609813/8000)⟩⟩ (369/500) (9/2) (933/1000) 64 stageReceipt5)
    (single ⟨⟨(7/25),(8/25)⟩,⟨(333333/1000000),(1/2)⟩,⟨(609813/8000),(378377/4000)⟩⟩ (369/500) (9/2) (933/1000) 32 (by decide +kernel)))
    (single ⟨⟨(7/25),(8/25)⟩,⟨(333333/1000000),(1/2)⟩,⟨(378377/4000),(262659/2000)⟩⟩ (369/500) (9/2) (933/1000) 32 (by decide +kernel)))
    (single ⟨⟨(7/25),(8/25)⟩,⟨(333333/1000000),(1/2)⟩,⟨(262659/2000),(1024/5)⟩⟩ (369/500) (9/2) (933/1000) 32 (by decide +kernel)))

end Borcea.InnerSignedAnnulus.High

