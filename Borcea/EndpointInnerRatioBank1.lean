import Borcea.EndpointInnerRatioJoin
import Borcea.EndpointInnerRatioLeaves6
import Borcea.EndpointInnerRatioLeaves7
import Borcea.EndpointInnerRatioLeaves8
import Borcea.EndpointInnerRatioLeaves9
import Borcea.EndpointInnerRatioLeaves10
import Borcea.EndpointInnerRatioLeaves11
import Borcea.EndpointInnerRatioLeaves12
import Borcea.EndpointInnerRatioLeaves13

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem box2 : ∃ c : Cover, c.check (9/2) ⟨⟨21/200,11/100⟩,⟨1/6,2/5⟩,⟨1089/25,363/5⟩⟩ = true := by
  have part0 := Witness.massRows (9/2) ⟨⟨21/200,11/100⟩,⟨1/6,29/160⟩,⟨1089/25,2541/50⟩⟩
    (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨1/6,29/160⟩,⟨1089/25,4719/100⟩⟩ checkLeaf044) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨1/6,29/160⟩,⟨4719/100,2541/50⟩⟩ checkLeaf045) (by decide +kernel) (by decide +kernel)
  have part1 := Witness.ratioRows (9/2) ⟨⟨21/200,11/100⟩,⟨1/6,47/240⟩,⟨1089/25,2541/50⟩⟩
    (part0) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨29/160,47/240⟩,⟨1089/25,2541/50⟩⟩ checkLeaf046) (by decide +kernel) (by decide +kernel)
  have part2 := Witness.massRows (9/2) ⟨⟨21/200,11/100⟩,⟨1/6,47/240⟩,⟨1089/25,1452/25⟩⟩
    (part1) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨1/6,47/240⟩,⟨2541/50,1452/25⟩⟩ checkLeaf047) (by decide +kernel) (by decide +kernel)
  have part3 := Witness.massRows (9/2) ⟨⟨21/200,11/100⟩,⟨47/240,101/480⟩,⟨1089/25,1452/25⟩⟩
    (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨47/240,101/480⟩,⟨1089/25,2541/50⟩⟩ checkLeaf048) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨47/240,101/480⟩,⟨2541/50,1452/25⟩⟩ checkLeaf049) (by decide +kernel) (by decide +kernel)
  have part4 := Witness.massRows (9/2) ⟨⟨21/200,11/100⟩,⟨101/480,9/40⟩,⟨1089/25,1452/25⟩⟩
    (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨101/480,9/40⟩,⟨1089/25,2541/50⟩⟩ checkLeaf050) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨101/480,9/40⟩,⟨2541/50,1452/25⟩⟩ checkLeaf051) (by decide +kernel) (by decide +kernel)
  have part5 := Witness.ratioRows (9/2) ⟨⟨21/200,11/100⟩,⟨47/240,9/40⟩,⟨1089/25,1452/25⟩⟩
    (part3) (part4) (by decide +kernel) (by decide +kernel)
  have part6 := Witness.ratioRows (9/2) ⟨⟨21/200,11/100⟩,⟨1/6,9/40⟩,⟨1089/25,1452/25⟩⟩
    (part2) (part5) (by decide +kernel) (by decide +kernel)
  have part7 := Witness.massRows (9/2) ⟨⟨21/200,11/100⟩,⟨9/40,23/96⟩,⟨1089/25,1452/25⟩⟩
    (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨9/40,23/96⟩,⟨1089/25,2541/50⟩⟩ checkLeaf052) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨9/40,23/96⟩,⟨2541/50,1452/25⟩⟩ checkLeaf053) (by decide +kernel) (by decide +kernel)
  have part8 := Witness.ratioRows (9/2) ⟨⟨21/200,11/100⟩,⟨23/96,61/240⟩,⟨1089/25,2541/50⟩⟩
    (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨23/96,79/320⟩,⟨1089/25,2541/50⟩⟩ checkLeaf054) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨79/320,61/240⟩,⟨1089/25,2541/50⟩⟩ checkLeaf055) (by decide +kernel) (by decide +kernel)
  have part9 := Witness.massRows (9/2) ⟨⟨21/200,11/100⟩,⟨23/96,61/240⟩,⟨1089/25,1452/25⟩⟩
    (part8) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨23/96,61/240⟩,⟨2541/50,1452/25⟩⟩ checkLeaf056) (by decide +kernel) (by decide +kernel)
  have part10 := Witness.ratioRows (9/2) ⟨⟨21/200,11/100⟩,⟨9/40,61/240⟩,⟨1089/25,1452/25⟩⟩
    (part7) (part9) (by decide +kernel) (by decide +kernel)
  have part11 := Witness.massRows (9/2) ⟨⟨21/200,11/100⟩,⟨61/240,43/160⟩,⟨1089/25,2541/50⟩⟩
    (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨61/240,43/160⟩,⟨1089/25,4719/100⟩⟩ checkLeaf057) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨61/240,43/160⟩,⟨4719/100,2541/50⟩⟩ checkLeaf058) (by decide +kernel) (by decide +kernel)
  have part12 := Witness.massRows (9/2) ⟨⟨21/200,11/100⟩,⟨43/160,17/60⟩,⟨1089/25,2541/50⟩⟩
    (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨43/160,17/60⟩,⟨1089/25,4719/100⟩⟩ checkLeaf059) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨43/160,17/60⟩,⟨4719/100,2541/50⟩⟩ checkLeaf060) (by decide +kernel) (by decide +kernel)
  have part13 := Witness.ratioRows (9/2) ⟨⟨21/200,11/100⟩,⟨61/240,17/60⟩,⟨1089/25,2541/50⟩⟩
    (part11) (part12) (by decide +kernel) (by decide +kernel)
  have part14 := Witness.ratioRows (9/2) ⟨⟨21/200,11/100⟩,⟨61/240,17/60⟩,⟨2541/50,1452/25⟩⟩
    (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨61/240,43/160⟩,⟨2541/50,1452/25⟩⟩ checkLeaf061) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨43/160,17/60⟩,⟨2541/50,1452/25⟩⟩ checkLeaf062) (by decide +kernel) (by decide +kernel)
  have part15 := Witness.massRows (9/2) ⟨⟨21/200,11/100⟩,⟨61/240,17/60⟩,⟨1089/25,1452/25⟩⟩
    (part13) (part14) (by decide +kernel) (by decide +kernel)
  have part16 := Witness.ratioRows (9/2) ⟨⟨21/200,11/100⟩,⟨9/40,17/60⟩,⟨1089/25,1452/25⟩⟩
    (part10) (part15) (by decide +kernel) (by decide +kernel)
  have part17 := Witness.ratioRows (9/2) ⟨⟨21/200,11/100⟩,⟨1/6,17/60⟩,⟨1089/25,1452/25⟩⟩
    (part6) (part16) (by decide +kernel) (by decide +kernel)
  have part18 := Witness.massRows (9/2) ⟨⟨21/200,11/100⟩,⟨17/60,2/5⟩,⟨1089/25,2541/50⟩⟩
    (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨17/60,2/5⟩,⟨1089/25,4719/100⟩⟩ checkLeaf063) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨17/60,2/5⟩,⟨4719/100,2541/50⟩⟩ checkLeaf064) (by decide +kernel) (by decide +kernel)
  have part19 := Witness.massRows (9/2) ⟨⟨21/200,11/100⟩,⟨17/60,2/5⟩,⟨1089/25,1452/25⟩⟩
    (part18) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨17/60,2/5⟩,⟨2541/50,1452/25⟩⟩ checkLeaf065) (by decide +kernel) (by decide +kernel)
  have part20 := Witness.ratioRows (9/2) ⟨⟨21/200,11/100⟩,⟨1/6,2/5⟩,⟨1089/25,1452/25⟩⟩
    (part17) (part19) (by decide +kernel) (by decide +kernel)
  have part21 := Witness.ratioRows (9/2) ⟨⟨21/200,11/100⟩,⟨1/6,9/40⟩,⟨1452/25,363/5⟩⟩
    (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨1/6,47/240⟩,⟨1452/25,363/5⟩⟩ checkLeaf066) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨47/240,9/40⟩,⟨1452/25,363/5⟩⟩ checkLeaf067) (by decide +kernel) (by decide +kernel)
  have part22 := Witness.ratioRows (9/2) ⟨⟨21/200,11/100⟩,⟨9/40,17/60⟩,⟨1452/25,363/5⟩⟩
    (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨9/40,61/240⟩,⟨1452/25,363/5⟩⟩ checkLeaf068) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨61/240,17/60⟩,⟨1452/25,363/5⟩⟩ checkLeaf069) (by decide +kernel) (by decide +kernel)
  have part23 := Witness.ratioRows (9/2) ⟨⟨21/200,11/100⟩,⟨1/6,17/60⟩,⟨1452/25,363/5⟩⟩
    (part21) (part22) (by decide +kernel) (by decide +kernel)
  have part24 := Witness.ratioRows (9/2) ⟨⟨21/200,11/100⟩,⟨1/6,2/5⟩,⟨1452/25,363/5⟩⟩
    (part23) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨17/60,2/5⟩,⟨1452/25,363/5⟩⟩ checkLeaf070) (by decide +kernel) (by decide +kernel)
  have part25 := Witness.massRows (9/2) ⟨⟨21/200,11/100⟩,⟨1/6,2/5⟩,⟨1089/25,363/5⟩⟩
    (part20) (part24) (by decide +kernel) (by decide +kernel)
  exact part25

theorem box3 : ∃ c : Cover, c.check (7/2) ⟨⟨21/200,11/100⟩,⟨2/5,3/5⟩,⟨1089/25,363/5⟩⟩ = true := by
  have part0 := Witness.massRows (7/2) ⟨⟨21/200,11/100⟩,⟨2/5,3/5⟩,⟨1089/25,363/5⟩⟩
    (Witness.leaf (7/2) ⟨⟨21/200,11/100⟩,⟨2/5,3/5⟩,⟨1089/25,1452/25⟩⟩ checkLeaf071) (Witness.leaf (7/2) ⟨⟨21/200,11/100⟩,⟨2/5,3/5⟩,⟨1452/25,363/5⟩⟩ checkLeaf072) (by decide +kernel) (by decide +kernel)
  exact part0

theorem box4 : ∃ c : Cover, c.check (9/2) ⟨⟨11/100,3/25⟩,⟨1/6,2/5⟩,⟨477/10,432/5⟩⟩ = true := by
  have part0 := Witness.massRows (9/2) ⟨⟨11/100,3/25⟩,⟨1/6,29/160⟩,⟨477/10,459/8⟩⟩
    (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨1/6,29/160⟩,⟨477/10,4203/80⟩⟩ checkLeaf073) (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨1/6,29/160⟩,⟨4203/80,459/8⟩⟩ checkLeaf074) (by decide +kernel) (by decide +kernel)
  have part1 := Witness.ratioRows (9/2) ⟨⟨11/100,3/25⟩,⟨1/6,47/240⟩,⟨477/10,459/8⟩⟩
    (part0) (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨29/160,47/240⟩,⟨477/10,459/8⟩⟩ checkLeaf075) (by decide +kernel) (by decide +kernel)
  have part2 := Witness.ratioRows (9/2) ⟨⟨11/100,3/25⟩,⟨47/240,9/40⟩,⟨477/10,459/8⟩⟩
    (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨47/240,101/480⟩,⟨477/10,459/8⟩⟩ checkLeaf076) (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨101/480,9/40⟩,⟨477/10,459/8⟩⟩ checkLeaf077) (by decide +kernel) (by decide +kernel)
  have part3 := Witness.ratioRows (9/2) ⟨⟨11/100,3/25⟩,⟨1/6,9/40⟩,⟨477/10,459/8⟩⟩
    (part1) (part2) (by decide +kernel) (by decide +kernel)
  have part4 := Witness.massRows (9/2) ⟨⟨11/100,3/25⟩,⟨23/96,61/240⟩,⟨477/10,459/8⟩⟩
    (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨23/96,61/240⟩,⟨477/10,4203/80⟩⟩ checkLeaf079) (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨23/96,61/240⟩,⟨4203/80,459/8⟩⟩ checkLeaf080) (by decide +kernel) (by decide +kernel)
  have part5 := Witness.ratioRows (9/2) ⟨⟨11/100,3/25⟩,⟨9/40,61/240⟩,⟨477/10,459/8⟩⟩
    (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨9/40,23/96⟩,⟨477/10,459/8⟩⟩ checkLeaf078) (part4) (by decide +kernel) (by decide +kernel)
  have part6 := Witness.massRows (9/2) ⟨⟨11/100,3/25⟩,⟨61/240,43/160⟩,⟨477/10,459/8⟩⟩
    (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨61/240,43/160⟩,⟨477/10,4203/80⟩⟩ checkLeaf081) (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨61/240,43/160⟩,⟨4203/80,459/8⟩⟩ checkLeaf082) (by decide +kernel) (by decide +kernel)
  have part7 := Witness.massRows (9/2) ⟨⟨11/100,3/25⟩,⟨43/160,17/60⟩,⟨477/10,459/8⟩⟩
    (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨43/160,17/60⟩,⟨477/10,4203/80⟩⟩ checkLeaf083) (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨43/160,17/60⟩,⟨4203/80,459/8⟩⟩ checkLeaf084) (by decide +kernel) (by decide +kernel)
  have part8 := Witness.ratioRows (9/2) ⟨⟨11/100,3/25⟩,⟨61/240,17/60⟩,⟨477/10,459/8⟩⟩
    (part6) (part7) (by decide +kernel) (by decide +kernel)
  have part9 := Witness.ratioRows (9/2) ⟨⟨11/100,3/25⟩,⟨9/40,17/60⟩,⟨477/10,459/8⟩⟩
    (part5) (part8) (by decide +kernel) (by decide +kernel)
  have part10 := Witness.ratioRows (9/2) ⟨⟨11/100,3/25⟩,⟨1/6,17/60⟩,⟨477/10,459/8⟩⟩
    (part3) (part9) (by decide +kernel) (by decide +kernel)
  have part11 := Witness.massRows (9/2) ⟨⟨11/100,3/25⟩,⟨17/60,2/5⟩,⟨477/10,459/8⟩⟩
    (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨17/60,2/5⟩,⟨477/10,4203/80⟩⟩ checkLeaf085) (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨17/60,2/5⟩,⟨4203/80,459/8⟩⟩ checkLeaf086) (by decide +kernel) (by decide +kernel)
  have part12 := Witness.ratioRows (9/2) ⟨⟨11/100,3/25⟩,⟨1/6,2/5⟩,⟨477/10,459/8⟩⟩
    (part10) (part11) (by decide +kernel) (by decide +kernel)
  have part13 := Witness.ratioRows (9/2) ⟨⟨11/100,3/25⟩,⟨1/6,9/40⟩,⟨459/8,1341/20⟩⟩
    (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨1/6,47/240⟩,⟨459/8,1341/20⟩⟩ checkLeaf087) (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨47/240,9/40⟩,⟨459/8,1341/20⟩⟩ checkLeaf088) (by decide +kernel) (by decide +kernel)
  have part14 := Witness.ratioRows (9/2) ⟨⟨11/100,3/25⟩,⟨9/40,17/60⟩,⟨459/8,1341/20⟩⟩
    (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨9/40,61/240⟩,⟨459/8,1341/20⟩⟩ checkLeaf089) (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨61/240,17/60⟩,⟨459/8,1341/20⟩⟩ checkLeaf090) (by decide +kernel) (by decide +kernel)
  have part15 := Witness.ratioRows (9/2) ⟨⟨11/100,3/25⟩,⟨1/6,17/60⟩,⟨459/8,1341/20⟩⟩
    (part13) (part14) (by decide +kernel) (by decide +kernel)
  have part16 := Witness.ratioRows (9/2) ⟨⟨11/100,3/25⟩,⟨1/6,2/5⟩,⟨459/8,1341/20⟩⟩
    (part15) (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨17/60,2/5⟩,⟨459/8,1341/20⟩⟩ checkLeaf091) (by decide +kernel) (by decide +kernel)
  have part17 := Witness.massRows (9/2) ⟨⟨11/100,3/25⟩,⟨1/6,2/5⟩,⟨477/10,1341/20⟩⟩
    (part12) (part16) (by decide +kernel) (by decide +kernel)
  have part18 := Witness.ratioRows (9/2) ⟨⟨11/100,3/25⟩,⟨1/6,9/40⟩,⟨1341/20,432/5⟩⟩
    (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨1/6,47/240⟩,⟨1341/20,432/5⟩⟩ checkLeaf092) (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨47/240,9/40⟩,⟨1341/20,432/5⟩⟩ checkLeaf093) (by decide +kernel) (by decide +kernel)
  have part19 := Witness.ratioRows (9/2) ⟨⟨11/100,3/25⟩,⟨9/40,17/60⟩,⟨1341/20,432/5⟩⟩
    (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨9/40,61/240⟩,⟨1341/20,432/5⟩⟩ checkLeaf094) (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨61/240,17/60⟩,⟨1341/20,432/5⟩⟩ checkLeaf095) (by decide +kernel) (by decide +kernel)
  have part20 := Witness.ratioRows (9/2) ⟨⟨11/100,3/25⟩,⟨1/6,17/60⟩,⟨1341/20,432/5⟩⟩
    (part18) (part19) (by decide +kernel) (by decide +kernel)
  have part21 := Witness.ratioRows (9/2) ⟨⟨11/100,3/25⟩,⟨1/6,2/5⟩,⟨1341/20,432/5⟩⟩
    (part20) (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨17/60,2/5⟩,⟨1341/20,432/5⟩⟩ checkLeaf096) (by decide +kernel) (by decide +kernel)
  have part22 := Witness.massRows (9/2) ⟨⟨11/100,3/25⟩,⟨1/6,2/5⟩,⟨477/10,432/5⟩⟩
    (part17) (part21) (by decide +kernel) (by decide +kernel)
  exact part22

theorem box5 : ∃ c : Cover, c.check (7/2) ⟨⟨11/100,3/25⟩,⟨2/5,3/5⟩,⟨477/10,432/5⟩⟩ = true := by
  have part0 := Witness.massRows (7/2) ⟨⟨11/100,3/25⟩,⟨2/5,3/5⟩,⟨477/10,432/5⟩⟩
    (Witness.leaf (7/2) ⟨⟨11/100,3/25⟩,⟨2/5,3/5⟩,⟨477/10,1341/20⟩⟩ checkLeaf097) (Witness.leaf (7/2) ⟨⟨11/100,3/25⟩,⟨2/5,3/5⟩,⟨1341/20,432/5⟩⟩ checkLeaf098) (by decide +kernel) (by decide +kernel)
  exact part0

end Borcea.InnerRatioGrid
