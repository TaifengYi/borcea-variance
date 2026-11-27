import Borcea.EndpointInnerRatioJoin
import Borcea.EndpointInnerRatioLeaves27
import Borcea.EndpointInnerRatioLeaves28
import Borcea.EndpointInnerRatioLeaves29
import Borcea.EndpointInnerRatioLeaves30
import Borcea.EndpointInnerRatioLeaves31
import Borcea.EndpointInnerRatioLeaves32
import Borcea.EndpointInnerRatioLeaves33

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem box15 : ∃ c : Cover, c.check (11/2) ⟨⟨33/100,9/25⟩,⟨1/6,3/5⟩,⟨23551/100,3888/5⟩⟩ = true := by
  have part0 := Witness.thresholdRows (11/2) ⟨⟨33/100,9/25⟩,⟨1/6,31/160⟩,⟨23551/100,3888/5⟩⟩
    (Witness.leaf (11/2) ⟨⟨33/100,9/25⟩,⟨1/6,31/160⟩,⟨23551/100,300⟩⟩ checkLeaf191) (Witness.leaf (11/2) ⟨⟨33/100,9/25⟩,⟨1/6,31/160⟩,⟨300,3888/5⟩⟩ checkLeaf192) (by decide +kernel) (by decide +kernel)
  have part1 := Witness.thresholdRows (11/2) ⟨⟨33/100,9/25⟩,⟨31/160,53/240⟩,⟨23551/100,3888/5⟩⟩
    (Witness.leaf (11/2) ⟨⟨33/100,9/25⟩,⟨31/160,53/240⟩,⟨23551/100,300⟩⟩ checkLeaf193) (Witness.leaf (11/2) ⟨⟨33/100,9/25⟩,⟨31/160,53/240⟩,⟨300,3888/5⟩⟩ checkLeaf194) (by decide +kernel) (by decide +kernel)
  have part2 := Witness.ratioRows (11/2) ⟨⟨33/100,9/25⟩,⟨1/6,53/240⟩,⟨23551/100,3888/5⟩⟩
    (part0) (part1) (by decide +kernel) (by decide +kernel)
  have part3 := Witness.ratioRows (11/2) ⟨⟨33/100,9/25⟩,⟨53/240,119/480⟩,⟨23551/100,300⟩⟩
    (Witness.leaf (11/2) ⟨⟨33/100,9/25⟩,⟨53/240,15/64⟩,⟨23551/100,300⟩⟩ checkLeaf195) (Witness.leaf (11/2) ⟨⟨33/100,9/25⟩,⟨15/64,119/480⟩,⟨23551/100,300⟩⟩ checkLeaf196) (by decide +kernel) (by decide +kernel)
  have part4 := Witness.ratioRows (11/2) ⟨⟨33/100,9/25⟩,⟨119/480,11/40⟩,⟨23551/100,300⟩⟩
    (Witness.leaf (11/2) ⟨⟨33/100,9/25⟩,⟨119/480,251/960⟩,⟨23551/100,300⟩⟩ checkLeaf197) (Witness.leaf (11/2) ⟨⟨33/100,9/25⟩,⟨251/960,11/40⟩,⟨23551/100,300⟩⟩ checkLeaf198) (by decide +kernel) (by decide +kernel)
  have part5 := Witness.ratioRows (11/2) ⟨⟨33/100,9/25⟩,⟨53/240,11/40⟩,⟨23551/100,300⟩⟩
    (part3) (part4) (by decide +kernel) (by decide +kernel)
  have part6 := Witness.massRows (11/2) ⟨⟨33/100,9/25⟩,⟨53/240,119/480⟩,⟨300,3888/5⟩⟩
    (Witness.leaf (11/2) ⟨⟨33/100,9/25⟩,⟨53/240,119/480⟩,⟨300,2694/5⟩⟩ checkLeaf199) (Witness.leaf (11/2) ⟨⟨33/100,9/25⟩,⟨53/240,119/480⟩,⟨2694/5,3888/5⟩⟩ checkLeaf200) (by decide +kernel) (by decide +kernel)
  have part7 := Witness.ratioRows (11/2) ⟨⟨33/100,9/25⟩,⟨53/240,11/40⟩,⟨300,3888/5⟩⟩
    (part6) (Witness.leaf (11/2) ⟨⟨33/100,9/25⟩,⟨119/480,11/40⟩,⟨300,3888/5⟩⟩ checkLeaf201) (by decide +kernel) (by decide +kernel)
  have part8 := Witness.thresholdRows (11/2) ⟨⟨33/100,9/25⟩,⟨53/240,11/40⟩,⟨23551/100,3888/5⟩⟩
    (part5) (part7) (by decide +kernel) (by decide +kernel)
  have part9 := Witness.ratioRows (11/2) ⟨⟨33/100,9/25⟩,⟨1/6,11/40⟩,⟨23551/100,3888/5⟩⟩
    (part2) (part8) (by decide +kernel) (by decide +kernel)
  have part10 := Witness.thresholdRows (11/2) ⟨⟨33/100,9/25⟩,⟨11/40,79/240⟩,⟨23551/100,3888/5⟩⟩
    (Witness.leaf (11/2) ⟨⟨33/100,9/25⟩,⟨11/40,79/240⟩,⟨23551/100,300⟩⟩ checkLeaf202) (Witness.leaf (11/2) ⟨⟨33/100,9/25⟩,⟨11/40,79/240⟩,⟨300,3888/5⟩⟩ checkLeaf203) (by decide +kernel) (by decide +kernel)
  have part11 := Witness.thresholdRows (11/2) ⟨⟨33/100,9/25⟩,⟨79/240,23/60⟩,⟨23551/100,3888/5⟩⟩
    (Witness.leaf (11/2) ⟨⟨33/100,9/25⟩,⟨79/240,23/60⟩,⟨23551/100,300⟩⟩ checkLeaf204) (Witness.leaf (11/2) ⟨⟨33/100,9/25⟩,⟨79/240,23/60⟩,⟨300,3888/5⟩⟩ checkLeaf205) (by decide +kernel) (by decide +kernel)
  have part12 := Witness.ratioRows (11/2) ⟨⟨33/100,9/25⟩,⟨11/40,23/60⟩,⟨23551/100,3888/5⟩⟩
    (part10) (part11) (by decide +kernel) (by decide +kernel)
  have part13 := Witness.ratioRows (11/2) ⟨⟨33/100,9/25⟩,⟨1/6,23/60⟩,⟨23551/100,3888/5⟩⟩
    (part9) (part12) (by decide +kernel) (by decide +kernel)
  have part14 := Witness.thresholdRows (11/2) ⟨⟨33/100,9/25⟩,⟨23/60,3/5⟩,⟨23551/100,3888/5⟩⟩
    (Witness.leaf (11/2) ⟨⟨33/100,9/25⟩,⟨23/60,3/5⟩,⟨23551/100,300⟩⟩ checkLeaf206) (Witness.leaf (11/2) ⟨⟨33/100,9/25⟩,⟨23/60,3/5⟩,⟨300,3888/5⟩⟩ checkLeaf207) (by decide +kernel) (by decide +kernel)
  have part15 := Witness.ratioRows (11/2) ⟨⟨33/100,9/25⟩,⟨1/6,3/5⟩,⟨23551/100,3888/5⟩⟩
    (part13) (part14) (by decide +kernel) (by decide +kernel)
  exact part15

theorem box16 : ∃ c : Cover, c.check (11/2) ⟨⟨9/25,19/50⟩,⟨1/6,3/5⟩,⟨27221/100,4332/5⟩⟩ = true := by
  have part0 := Witness.thresholdRows (11/2) ⟨⟨9/25,19/50⟩,⟨1/6,31/160⟩,⟨27221/100,4332/5⟩⟩
    (Witness.leaf (11/2) ⟨⟨9/25,19/50⟩,⟨1/6,31/160⟩,⟨27221/100,300⟩⟩ checkLeaf208) (Witness.leaf (11/2) ⟨⟨9/25,19/50⟩,⟨1/6,31/160⟩,⟨300,4332/5⟩⟩ checkLeaf209) (by decide +kernel) (by decide +kernel)
  have part1 := Witness.thresholdRows (11/2) ⟨⟨9/25,19/50⟩,⟨31/160,53/240⟩,⟨27221/100,4332/5⟩⟩
    (Witness.leaf (11/2) ⟨⟨9/25,19/50⟩,⟨31/160,53/240⟩,⟨27221/100,300⟩⟩ checkLeaf210) (Witness.leaf (11/2) ⟨⟨9/25,19/50⟩,⟨31/160,53/240⟩,⟨300,4332/5⟩⟩ checkLeaf211) (by decide +kernel) (by decide +kernel)
  have part2 := Witness.ratioRows (11/2) ⟨⟨9/25,19/50⟩,⟨1/6,53/240⟩,⟨27221/100,4332/5⟩⟩
    (part0) (part1) (by decide +kernel) (by decide +kernel)
  have part3 := Witness.thresholdRows (11/2) ⟨⟨9/25,19/50⟩,⟨53/240,15/64⟩,⟨27221/100,4332/5⟩⟩
    (Witness.leaf (11/2) ⟨⟨9/25,19/50⟩,⟨53/240,15/64⟩,⟨27221/100,300⟩⟩ checkLeaf212) (Witness.leaf (11/2) ⟨⟨9/25,19/50⟩,⟨53/240,15/64⟩,⟨300,4332/5⟩⟩ checkLeaf213) (by decide +kernel) (by decide +kernel)
  have part4 := Witness.ratioRows (11/2) ⟨⟨9/25,19/50⟩,⟨15/64,119/480⟩,⟨27221/100,300⟩⟩
    (Witness.leaf (11/2) ⟨⟨9/25,19/50⟩,⟨15/64,463/1920⟩,⟨27221/100,300⟩⟩ checkLeaf214) (Witness.leaf (11/2) ⟨⟨9/25,19/50⟩,⟨463/1920,119/480⟩,⟨27221/100,300⟩⟩ checkLeaf215) (by decide +kernel) (by decide +kernel)
  have part5 := Witness.massRows (11/2) ⟨⟨9/25,19/50⟩,⟨15/64,119/480⟩,⟨300,2916/5⟩⟩
    (Witness.leaf (11/2) ⟨⟨9/25,19/50⟩,⟨15/64,119/480⟩,⟨300,2208/5⟩⟩ checkLeaf216) (Witness.leaf (11/2) ⟨⟨9/25,19/50⟩,⟨15/64,119/480⟩,⟨2208/5,2916/5⟩⟩ checkLeaf217) (by decide +kernel) (by decide +kernel)
  have part6 := Witness.massRows (11/2) ⟨⟨9/25,19/50⟩,⟨15/64,119/480⟩,⟨300,4332/5⟩⟩
    (part5) (Witness.leaf (11/2) ⟨⟨9/25,19/50⟩,⟨15/64,119/480⟩,⟨2916/5,4332/5⟩⟩ checkLeaf218) (by decide +kernel) (by decide +kernel)
  have part7 := Witness.thresholdRows (11/2) ⟨⟨9/25,19/50⟩,⟨15/64,119/480⟩,⟨27221/100,4332/5⟩⟩
    (part4) (part6) (by decide +kernel) (by decide +kernel)
  have part8 := Witness.ratioRows (11/2) ⟨⟨9/25,19/50⟩,⟨53/240,119/480⟩,⟨27221/100,4332/5⟩⟩
    (part3) (part7) (by decide +kernel) (by decide +kernel)
  have part9 := Witness.ratioRows (11/2) ⟨⟨9/25,19/50⟩,⟨119/480,251/960⟩,⟨27221/100,300⟩⟩
    (Witness.leaf (11/2) ⟨⟨9/25,19/50⟩,⟨119/480,163/640⟩,⟨27221/100,300⟩⟩ checkLeaf219) (Witness.leaf (11/2) ⟨⟨9/25,19/50⟩,⟨163/640,251/960⟩,⟨27221/100,300⟩⟩ checkLeaf220) (by decide +kernel) (by decide +kernel)
  have part10 := Witness.ratioRows (11/2) ⟨⟨9/25,19/50⟩,⟨119/480,11/40⟩,⟨27221/100,300⟩⟩
    (part9) (Witness.leaf (11/2) ⟨⟨9/25,19/50⟩,⟨251/960,11/40⟩,⟨27221/100,300⟩⟩ checkLeaf221) (by decide +kernel) (by decide +kernel)
  have part11 := Witness.massRows (11/2) ⟨⟨9/25,19/50⟩,⟨119/480,11/40⟩,⟨300,2916/5⟩⟩
    (Witness.leaf (11/2) ⟨⟨9/25,19/50⟩,⟨119/480,11/40⟩,⟨300,2208/5⟩⟩ checkLeaf222) (Witness.leaf (11/2) ⟨⟨9/25,19/50⟩,⟨119/480,11/40⟩,⟨2208/5,2916/5⟩⟩ checkLeaf223) (by decide +kernel) (by decide +kernel)
  have part12 := Witness.massRows (11/2) ⟨⟨9/25,19/50⟩,⟨119/480,11/40⟩,⟨300,4332/5⟩⟩
    (part11) (Witness.leaf (11/2) ⟨⟨9/25,19/50⟩,⟨119/480,11/40⟩,⟨2916/5,4332/5⟩⟩ checkLeaf224) (by decide +kernel) (by decide +kernel)
  have part13 := Witness.thresholdRows (11/2) ⟨⟨9/25,19/50⟩,⟨119/480,11/40⟩,⟨27221/100,4332/5⟩⟩
    (part10) (part12) (by decide +kernel) (by decide +kernel)
  have part14 := Witness.ratioRows (11/2) ⟨⟨9/25,19/50⟩,⟨53/240,11/40⟩,⟨27221/100,4332/5⟩⟩
    (part8) (part13) (by decide +kernel) (by decide +kernel)
  have part15 := Witness.ratioRows (11/2) ⟨⟨9/25,19/50⟩,⟨1/6,11/40⟩,⟨27221/100,4332/5⟩⟩
    (part2) (part14) (by decide +kernel) (by decide +kernel)
  have part16 := Witness.massRows (11/2) ⟨⟨9/25,19/50⟩,⟨11/40,29/96⟩,⟨300,4332/5⟩⟩
    (Witness.leaf (11/2) ⟨⟨9/25,19/50⟩,⟨11/40,29/96⟩,⟨300,2916/5⟩⟩ checkLeaf226) (Witness.leaf (11/2) ⟨⟨9/25,19/50⟩,⟨11/40,29/96⟩,⟨2916/5,4332/5⟩⟩ checkLeaf227) (by decide +kernel) (by decide +kernel)
  have part17 := Witness.thresholdRows (11/2) ⟨⟨9/25,19/50⟩,⟨11/40,29/96⟩,⟨27221/100,4332/5⟩⟩
    (Witness.leaf (11/2) ⟨⟨9/25,19/50⟩,⟨11/40,29/96⟩,⟨27221/100,300⟩⟩ checkLeaf225) (part16) (by decide +kernel) (by decide +kernel)
  have part18 := Witness.thresholdRows (11/2) ⟨⟨9/25,19/50⟩,⟨29/96,79/240⟩,⟨27221/100,4332/5⟩⟩
    (Witness.leaf (11/2) ⟨⟨9/25,19/50⟩,⟨29/96,79/240⟩,⟨27221/100,300⟩⟩ checkLeaf228) (Witness.leaf (11/2) ⟨⟨9/25,19/50⟩,⟨29/96,79/240⟩,⟨300,4332/5⟩⟩ checkLeaf229) (by decide +kernel) (by decide +kernel)
  have part19 := Witness.ratioRows (11/2) ⟨⟨9/25,19/50⟩,⟨11/40,79/240⟩,⟨27221/100,4332/5⟩⟩
    (part17) (part18) (by decide +kernel) (by decide +kernel)
  have part20 := Witness.massRows (11/2) ⟨⟨9/25,19/50⟩,⟨79/240,23/60⟩,⟨300,4332/5⟩⟩
    (Witness.leaf (11/2) ⟨⟨9/25,19/50⟩,⟨79/240,23/60⟩,⟨300,2916/5⟩⟩ checkLeaf231) (Witness.leaf (11/2) ⟨⟨9/25,19/50⟩,⟨79/240,23/60⟩,⟨2916/5,4332/5⟩⟩ checkLeaf232) (by decide +kernel) (by decide +kernel)
  have part21 := Witness.thresholdRows (11/2) ⟨⟨9/25,19/50⟩,⟨79/240,23/60⟩,⟨27221/100,4332/5⟩⟩
    (Witness.leaf (11/2) ⟨⟨9/25,19/50⟩,⟨79/240,23/60⟩,⟨27221/100,300⟩⟩ checkLeaf230) (part20) (by decide +kernel) (by decide +kernel)
  have part22 := Witness.ratioRows (11/2) ⟨⟨9/25,19/50⟩,⟨11/40,23/60⟩,⟨27221/100,4332/5⟩⟩
    (part19) (part21) (by decide +kernel) (by decide +kernel)
  have part23 := Witness.ratioRows (11/2) ⟨⟨9/25,19/50⟩,⟨1/6,23/60⟩,⟨27221/100,4332/5⟩⟩
    (part15) (part22) (by decide +kernel) (by decide +kernel)
  have part24 := Witness.thresholdRows (11/2) ⟨⟨9/25,19/50⟩,⟨23/60,3/5⟩,⟨27221/100,4332/5⟩⟩
    (Witness.leaf (11/2) ⟨⟨9/25,19/50⟩,⟨23/60,3/5⟩,⟨27221/100,300⟩⟩ checkLeaf233) (Witness.leaf (11/2) ⟨⟨9/25,19/50⟩,⟨23/60,3/5⟩,⟨300,4332/5⟩⟩ checkLeaf234) (by decide +kernel) (by decide +kernel)
  have part25 := Witness.ratioRows (11/2) ⟨⟨9/25,19/50⟩,⟨1/6,3/5⟩,⟨27221/100,4332/5⟩⟩
    (part23) (part24) (by decide +kernel) (by decide +kernel)
  exact part25

end Borcea.InnerRatioGrid
