import Borcea.EndpointInnerSignedHighGrid
import Borcea.EndpointInnerStageSection

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

open Borcea.InnerSignedAnnulus.High

private abbrev stageRow1 : Borcea.InnerRatioGrid.Row := ⟨⟨(1/5),(6/25)⟩,⟨(1/6),(333333/1000000)⟩,⟨(942/25),(1701/40)⟩⟩

private theorem stageReceipt1Part0 : prefixAmount stageRow1 (471/500) (17/5) 64 12 = 364504 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=364504) (by rfl) (by decide +kernel)

private theorem stageReceipt1Part1 : prefixAmount stageRow1 (471/500) (17/5) 64 24 = 674078 :=
  section_step (off:=12) (len:=12) (v:=364504) (w:=309574) stageReceipt1Part0 (by decide +kernel)

private theorem stageReceipt1Part2 : prefixAmount stageRow1 (471/500) (17/5) 64 36 = 766040 :=
  section_step (off:=24) (len:=12) (v:=674078) (w:=91962) stageReceipt1Part1 (by decide +kernel)

private theorem stageReceipt1Part3 : prefixAmount stageRow1 (471/500) (17/5) 64 48 = 806286 :=
  section_step (off:=36) (len:=12) (v:=766040) (w:=40246) stageReceipt1Part2 (by decide +kernel)

private theorem stageReceipt1Part4 : prefixAmount stageRow1 (471/500) (17/5) 64 60 = 855169 :=
  section_step (off:=48) (len:=12) (v:=806286) (w:=48883) stageReceipt1Part3 (by decide +kernel)

private theorem stageReceipt1Part5 : prefixAmount stageRow1 (471/500) (17/5) 64 64 = 890320 :=
  section_step (off:=60) (len:=4) (v:=855169) (w:=35151) stageReceipt1Part4 (by decide +kernel)

private theorem stageReceipt1 : Good stageRow1 (471/500) (17/5) (933/1000) 64 :=
  of_section stageReceipt1Part5 (by decide +kernel)

private abbrev stageRow6 : Borcea.InnerRatioGrid.Row := ⟨⟨(1/5),(6/25)⟩,⟨(333333/1000000),(416667/1000000)⟩,⟨(942/25),(1701/40)⟩⟩

private theorem stageReceipt6Part0 : prefixAmount stageRow6 (471/500) (17/5) 64 12 = 228863 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=228863) (by rfl) (by decide +kernel)

private theorem stageReceipt6Part1 : prefixAmount stageRow6 (471/500) (17/5) 64 24 = 376874 :=
  section_step (off:=12) (len:=12) (v:=228863) (w:=148011) stageReceipt6Part0 (by decide +kernel)

private theorem stageReceipt6Part2 : prefixAmount stageRow6 (471/500) (17/5) 64 36 = 447768 :=
  section_step (off:=24) (len:=12) (v:=376874) (w:=70894) stageReceipt6Part1 (by decide +kernel)

private theorem stageReceipt6Part3 : prefixAmount stageRow6 (471/500) (17/5) 64 48 = 528206 :=
  section_step (off:=36) (len:=12) (v:=447768) (w:=80438) stageReceipt6Part2 (by decide +kernel)

private theorem stageReceipt6Part4 : prefixAmount stageRow6 (471/500) (17/5) 64 60 = 787003 :=
  section_step (off:=48) (len:=12) (v:=528206) (w:=258797) stageReceipt6Part3 (by decide +kernel)

private theorem stageReceipt6Part5 : prefixAmount stageRow6 (471/500) (17/5) 64 64 = 911669 :=
  section_step (off:=60) (len:=4) (v:=787003) (w:=124666) stageReceipt6Part4 (by decide +kernel)

private theorem stageReceipt6 : Good stageRow6 (471/500) (17/5) (933/1000) 64 :=
  of_section stageReceipt6Part5 (by decide +kernel)

private abbrev stageRow8 : Borcea.InnerRatioGrid.Row := ⟨⟨(1/5),(6/25)⟩,⟨(416667/1000000),(1/2)⟩,⟨(942/25),(4737/100)⟩⟩

private theorem stageReceipt8Part0 : prefixAmount stageRow8 (471/500) (17/5) 64 12 = 204759 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=204759) (by rfl) (by decide +kernel)

private theorem stageReceipt8Part1 : prefixAmount stageRow8 (471/500) (17/5) 64 24 = 318863 :=
  section_step (off:=12) (len:=12) (v:=204759) (w:=114104) stageReceipt8Part0 (by decide +kernel)

private theorem stageReceipt8Part2 : prefixAmount stageRow8 (471/500) (17/5) 64 36 = 392114 :=
  section_step (off:=24) (len:=12) (v:=318863) (w:=73251) stageReceipt8Part1 (by decide +kernel)

private theorem stageReceipt8Part3 : prefixAmount stageRow8 (471/500) (17/5) 64 48 = 521251 :=
  section_step (off:=36) (len:=12) (v:=392114) (w:=129137) stageReceipt8Part2 (by decide +kernel)

private theorem stageReceipt8Part4 : prefixAmount stageRow8 (471/500) (17/5) 64 60 = 756994 :=
  section_step (off:=48) (len:=12) (v:=521251) (w:=235743) stageReceipt8Part3 (by decide +kernel)

private theorem stageReceipt8Part5 : prefixAmount stageRow8 (471/500) (17/5) 64 64 = 886892 :=
  section_step (off:=60) (len:=4) (v:=756994) (w:=129898) stageReceipt8Part4 (by decide +kernel)

private theorem stageReceipt8 : Good stageRow8 (471/500) (17/5) (933/1000) 64 :=
  of_section stageReceipt8Part5 (by decide +kernel)

private abbrev stageRow9 : Borcea.InnerRatioGrid.Row := ⟨⟨(1/5),(6/25)⟩,⟨(333333/1000000),(1/2)⟩,⟨(4737/100),(2853/50)⟩⟩

private theorem stageReceipt9Part0 : prefixAmount stageRow9 (471/500) (17/5) 128 12 = 111499 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=111499) (by rfl) (by decide +kernel)

private theorem stageReceipt9Part1 : prefixAmount stageRow9 (471/500) (17/5) 128 24 = 221563 :=
  section_step (off:=12) (len:=12) (v:=111499) (w:=110064) stageReceipt9Part0 (by decide +kernel)

private theorem stageReceipt9Part2 : prefixAmount stageRow9 (471/500) (17/5) 128 36 = 283602 :=
  section_step (off:=24) (len:=12) (v:=221563) (w:=62039) stageReceipt9Part1 (by decide +kernel)

private theorem stageReceipt9Part3 : prefixAmount stageRow9 (471/500) (17/5) 128 48 = 317468 :=
  section_step (off:=36) (len:=12) (v:=283602) (w:=33866) stageReceipt9Part2 (by decide +kernel)

private theorem stageReceipt9Part4 : prefixAmount stageRow9 (471/500) (17/5) 128 60 = 337010 :=
  section_step (off:=48) (len:=12) (v:=317468) (w:=19542) stageReceipt9Part3 (by decide +kernel)

private theorem stageReceipt9Part5 : prefixAmount stageRow9 (471/500) (17/5) 128 72 = 351927 :=
  section_step (off:=60) (len:=12) (v:=337010) (w:=14917) stageReceipt9Part4 (by decide +kernel)

private theorem stageReceipt9Part6 : prefixAmount stageRow9 (471/500) (17/5) 128 84 = 378297 :=
  section_step (off:=72) (len:=12) (v:=351927) (w:=26370) stageReceipt9Part5 (by decide +kernel)

private theorem stageReceipt9Part7 : prefixAmount stageRow9 (471/500) (17/5) 128 96 = 447891 :=
  section_step (off:=84) (len:=12) (v:=378297) (w:=69594) stageReceipt9Part6 (by decide +kernel)

private theorem stageReceipt9Part8 : prefixAmount stageRow9 (471/500) (17/5) 128 108 = 574640 :=
  section_step (off:=96) (len:=12) (v:=447891) (w:=126749) stageReceipt9Part7 (by decide +kernel)

private theorem stageReceipt9Part9 : prefixAmount stageRow9 (471/500) (17/5) 128 120 = 747661 :=
  section_step (off:=108) (len:=12) (v:=574640) (w:=173021) stageReceipt9Part8 (by decide +kernel)

private theorem stageReceipt9Part10 : prefixAmount stageRow9 (471/500) (17/5) 128 128 = 898469 :=
  section_step (off:=120) (len:=8) (v:=747661) (w:=150808) stageReceipt9Part9 (by decide +kernel)

private theorem stageReceipt9 : Good stageRow9 (471/500) (17/5) (933/1000) 128 :=
  of_section stageReceipt9Part10 (by decide +kernel)

private abbrev stageRow10 : Borcea.InnerRatioGrid.Row := ⟨⟨(1/5),(6/25)⟩,⟨(333333/1000000),(1/2)⟩,⟨(2853/50),(1911/25)⟩⟩

private theorem stageReceipt10Part0 : prefixAmount stageRow10 (471/500) (17/5) 64 12 = 244753 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=244753) (by rfl) (by decide +kernel)

private theorem stageReceipt10Part1 : prefixAmount stageRow10 (471/500) (17/5) 64 24 = 313200 :=
  section_step (off:=12) (len:=12) (v:=244753) (w:=68447) stageReceipt10Part0 (by decide +kernel)

private theorem stageReceipt10Part2 : prefixAmount stageRow10 (471/500) (17/5) 64 36 = 330281 :=
  section_step (off:=24) (len:=12) (v:=313200) (w:=17081) stageReceipt10Part1 (by decide +kernel)

private theorem stageReceipt10Part3 : prefixAmount stageRow10 (471/500) (17/5) 64 48 = 387096 :=
  section_step (off:=36) (len:=12) (v:=330281) (w:=56815) stageReceipt10Part2 (by decide +kernel)

private theorem stageReceipt10Part4 : prefixAmount stageRow10 (471/500) (17/5) 64 60 = 723600 :=
  section_step (off:=48) (len:=12) (v:=387096) (w:=336504) stageReceipt10Part3 (by decide +kernel)

private theorem stageReceipt10Part5 : prefixAmount stageRow10 (471/500) (17/5) 64 64 = 930054 :=
  section_step (off:=60) (len:=4) (v:=723600) (w:=206454) stageReceipt10Part4 (by decide +kernel)

private theorem stageReceipt10 : Good stageRow10 (471/500) (17/5) (933/1000) 64 :=
  of_section stageReceipt10Part5 (by decide +kernel)

private abbrev stageRow11 : Borcea.InnerRatioGrid.Row := ⟨⟨(1/5),(6/25)⟩,⟨(333333/1000000),(1/2)⟩,⟨(1911/25),(576/5)⟩⟩

private theorem stageReceipt11Part0 : prefixAmount stageRow11 (471/500) (17/5) 64 12 = 236284 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=236284) (by rfl) (by decide +kernel)

private theorem stageReceipt11Part1 : prefixAmount stageRow11 (471/500) (17/5) 64 24 = 264167 :=
  section_step (off:=12) (len:=12) (v:=236284) (w:=27883) stageReceipt11Part0 (by decide +kernel)

private theorem stageReceipt11Part2 : prefixAmount stageRow11 (471/500) (17/5) 64 36 = 267546 :=
  section_step (off:=24) (len:=12) (v:=264167) (w:=3379) stageReceipt11Part1 (by decide +kernel)

private theorem stageReceipt11Part3 : prefixAmount stageRow11 (471/500) (17/5) 64 48 = 282868 :=
  section_step (off:=36) (len:=12) (v:=267546) (w:=15322) stageReceipt11Part2 (by decide +kernel)

private theorem stageReceipt11Part4 : prefixAmount stageRow11 (471/500) (17/5) 64 60 = 596484 :=
  section_step (off:=48) (len:=12) (v:=282868) (w:=313616) stageReceipt11Part3 (by decide +kernel)

private theorem stageReceipt11Part5 : prefixAmount stageRow11 (471/500) (17/5) 64 64 = 884303 :=
  section_step (off:=60) (len:=4) (v:=596484) (w:=287819) stageReceipt11Part4 (by decide +kernel)

private theorem stageReceipt11 : Good stageRow11 (471/500) (17/5) (933/1000) 64 :=
  of_section stageReceipt11Part5 (by decide +kernel)

theorem stage1000Band8 : Covered ⟨⟨(1/5),(6/25)⟩,⟨(1/6),(1/2)⟩,⟨(942/25),(576/5)⟩⟩ (471/500) (17/5) (933/1000) :=
  cutRatio _ _ _ (333333/1000000) _ _ _ _
    (cutMass _ _ _ (1911/25) _ _ _ _
    (cutMass _ _ _ (2853/50) _ _ _ _
    (cutMass _ _ _ (4737/100) _ _ _ _
    (cutMass _ _ _ (1701/40) _ _ _ _
    (single ⟨⟨(1/5),(6/25)⟩,⟨(1/6),(333333/1000000)⟩,⟨(942/25),(1701/40)⟩⟩ (471/500) (17/5) (933/1000) 64 stageReceipt1)
    (single ⟨⟨(1/5),(6/25)⟩,⟨(1/6),(333333/1000000)⟩,⟨(1701/40),(4737/100)⟩⟩ (471/500) (17/5) (933/1000) 32 (by decide +kernel)))
    (single ⟨⟨(1/5),(6/25)⟩,⟨(1/6),(333333/1000000)⟩,⟨(4737/100),(2853/50)⟩⟩ (471/500) (17/5) (933/1000) 32 (by decide +kernel)))
    (single ⟨⟨(1/5),(6/25)⟩,⟨(1/6),(333333/1000000)⟩,⟨(2853/50),(1911/25)⟩⟩ (471/500) (17/5) (933/1000) 32 (by decide +kernel)))
    (single ⟨⟨(1/5),(6/25)⟩,⟨(1/6),(333333/1000000)⟩,⟨(1911/25),(576/5)⟩⟩ (471/500) (17/5) (933/1000) 32 (by decide +kernel)))
    (cutMass _ _ _ (1911/25) _ _ _ _
    (cutMass _ _ _ (2853/50) _ _ _ _
    (cutMass _ _ _ (4737/100) _ _ _ _
    (cutRatio _ _ _ (416667/1000000) _ _ _ _
    (cutMass _ _ _ (1701/40) _ _ _ _
    (single ⟨⟨(1/5),(6/25)⟩,⟨(333333/1000000),(416667/1000000)⟩,⟨(942/25),(1701/40)⟩⟩ (471/500) (17/5) (933/1000) 64 stageReceipt6)
    (single ⟨⟨(1/5),(6/25)⟩,⟨(333333/1000000),(416667/1000000)⟩,⟨(1701/40),(4737/100)⟩⟩ (471/500) (17/5) (933/1000) 32 (by decide +kernel)))
    (single ⟨⟨(1/5),(6/25)⟩,⟨(416667/1000000),(1/2)⟩,⟨(942/25),(4737/100)⟩⟩ (471/500) (17/5) (933/1000) 64 stageReceipt8))
    (single ⟨⟨(1/5),(6/25)⟩,⟨(333333/1000000),(1/2)⟩,⟨(4737/100),(2853/50)⟩⟩ (471/500) (17/5) (933/1000) 128 stageReceipt9))
    (single ⟨⟨(1/5),(6/25)⟩,⟨(333333/1000000),(1/2)⟩,⟨(2853/50),(1911/25)⟩⟩ (471/500) (17/5) (933/1000) 64 stageReceipt10))
    (single ⟨⟨(1/5),(6/25)⟩,⟨(333333/1000000),(1/2)⟩,⟨(1911/25),(576/5)⟩⟩ (471/500) (17/5) (933/1000) 64 stageReceipt11))

end Borcea.InnerSignedAnnulus.High

