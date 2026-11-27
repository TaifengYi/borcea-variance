import Borcea.EndpointInnerRatioJoin
import Borcea.EndpointInnerRatioLeaves21
import Borcea.EndpointInnerRatioLeaves22
import Borcea.EndpointInnerRatioLeaves23
import Borcea.EndpointInnerRatioLeaves24
import Borcea.EndpointInnerRatioLeaves25
import Borcea.EndpointInnerRatioLeaves26
import Borcea.EndpointInnerRatioLeaves27

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem box12 : ∃ c : Cover, c.check (11/2) ⟨⟨1/5,6/25⟩,⟨1/6,3/5⟩,⟨7539/50,1728/5⟩⟩ = true := by
  have part0 := Witness.ratioRows (11/2) ⟨⟨1/5,6/25⟩,⟨1/6,53/240⟩,⟨7539/50,22539/100⟩⟩
    (Witness.leaf (11/2) ⟨⟨1/5,6/25⟩,⟨1/6,31/160⟩,⟨7539/50,22539/100⟩⟩ checkLeaf150) (Witness.leaf (11/2) ⟨⟨1/5,6/25⟩,⟨31/160,53/240⟩,⟨7539/50,22539/100⟩⟩ checkLeaf151) (by decide +kernel) (by decide +kernel)
  have part1 := Witness.ratioRows (11/2) ⟨⟨1/5,6/25⟩,⟨1/6,11/40⟩,⟨7539/50,22539/100⟩⟩
    (part0) (Witness.leaf (11/2) ⟨⟨1/5,6/25⟩,⟨53/240,11/40⟩,⟨7539/50,22539/100⟩⟩ checkLeaf152) (by decide +kernel) (by decide +kernel)
  have part2 := Witness.ratioRows (11/2) ⟨⟨1/5,6/25⟩,⟨1/6,23/60⟩,⟨7539/50,22539/100⟩⟩
    (part1) (Witness.leaf (11/2) ⟨⟨1/5,6/25⟩,⟨11/40,23/60⟩,⟨7539/50,22539/100⟩⟩ checkLeaf153) (by decide +kernel) (by decide +kernel)
  have part3 := Witness.ratioRows (11/2) ⟨⟨1/5,6/25⟩,⟨1/6,3/5⟩,⟨7539/50,22539/100⟩⟩
    (part2) (Witness.leaf (11/2) ⟨⟨1/5,6/25⟩,⟨23/60,3/5⟩,⟨7539/50,22539/100⟩⟩ checkLeaf154) (by decide +kernel) (by decide +kernel)
  have part4 := Witness.ratioRows (11/2) ⟨⟨1/5,6/25⟩,⟨1/6,23/60⟩,⟨22539/100,300⟩⟩
    (Witness.leaf (11/2) ⟨⟨1/5,6/25⟩,⟨1/6,11/40⟩,⟨22539/100,300⟩⟩ checkLeaf155) (Witness.leaf (11/2) ⟨⟨1/5,6/25⟩,⟨11/40,23/60⟩,⟨22539/100,300⟩⟩ checkLeaf156) (by decide +kernel) (by decide +kernel)
  have part5 := Witness.ratioRows (11/2) ⟨⟨1/5,6/25⟩,⟨1/6,3/5⟩,⟨22539/100,300⟩⟩
    (part4) (Witness.leaf (11/2) ⟨⟨1/5,6/25⟩,⟨23/60,3/5⟩,⟨22539/100,300⟩⟩ checkLeaf157) (by decide +kernel) (by decide +kernel)
  have part6 := Witness.massRows (11/2) ⟨⟨1/5,6/25⟩,⟨1/6,3/5⟩,⟨7539/50,300⟩⟩
    (part3) (part5) (by decide +kernel) (by decide +kernel)
  have part7 := Witness.thresholdRows (11/2) ⟨⟨1/5,6/25⟩,⟨1/6,3/5⟩,⟨7539/50,1728/5⟩⟩
    (part6) (Witness.leaf (11/2) ⟨⟨1/5,6/25⟩,⟨1/6,3/5⟩,⟨300,1728/5⟩⟩ checkLeaf158) (by decide +kernel) (by decide +kernel)
  exact part7

theorem box13 : ∃ c : Cover, c.check (11/2) ⟨⟨6/25,7/25⟩,⟨1/6,3/5⟩,⟨7031/50,47041/100⟩⟩ = true := by
  have part0 := Witness.massRows (11/2) ⟨⟨6/25,7/25⟩,⟨31/160,53/240⟩,⟨7031/50,22031/100⟩⟩
    (Witness.leaf (11/2) ⟨⟨6/25,7/25⟩,⟨31/160,53/240⟩,⟨7031/50,36093/200⟩⟩ checkLeaf160) (Witness.leaf (11/2) ⟨⟨6/25,7/25⟩,⟨31/160,53/240⟩,⟨36093/200,22031/100⟩⟩ checkLeaf161) (by decide +kernel) (by decide +kernel)
  have part1 := Witness.ratioRows (11/2) ⟨⟨6/25,7/25⟩,⟨1/6,53/240⟩,⟨7031/50,22031/100⟩⟩
    (Witness.leaf (11/2) ⟨⟨6/25,7/25⟩,⟨1/6,31/160⟩,⟨7031/50,22031/100⟩⟩ checkLeaf159) (part0) (by decide +kernel) (by decide +kernel)
  have part2 := Witness.ratioRows (11/2) ⟨⟨6/25,7/25⟩,⟨53/240,11/40⟩,⟨7031/50,36093/200⟩⟩
    (Witness.leaf (11/2) ⟨⟨6/25,7/25⟩,⟨53/240,119/480⟩,⟨7031/50,36093/200⟩⟩ checkLeaf162) (Witness.leaf (11/2) ⟨⟨6/25,7/25⟩,⟨119/480,11/40⟩,⟨7031/50,36093/200⟩⟩ checkLeaf163) (by decide +kernel) (by decide +kernel)
  have part3 := Witness.massRows (11/2) ⟨⟨6/25,7/25⟩,⟨53/240,11/40⟩,⟨7031/50,22031/100⟩⟩
    (part2) (Witness.leaf (11/2) ⟨⟨6/25,7/25⟩,⟨53/240,11/40⟩,⟨36093/200,22031/100⟩⟩ checkLeaf164) (by decide +kernel) (by decide +kernel)
  have part4 := Witness.ratioRows (11/2) ⟨⟨6/25,7/25⟩,⟨1/6,11/40⟩,⟨7031/50,22031/100⟩⟩
    (part1) (part3) (by decide +kernel) (by decide +kernel)
  have part5 := Witness.ratioRows (11/2) ⟨⟨6/25,7/25⟩,⟨1/6,23/60⟩,⟨7031/50,22031/100⟩⟩
    (part4) (Witness.leaf (11/2) ⟨⟨6/25,7/25⟩,⟨11/40,23/60⟩,⟨7031/50,22031/100⟩⟩ checkLeaf165) (by decide +kernel) (by decide +kernel)
  have part6 := Witness.ratioRows (11/2) ⟨⟨6/25,7/25⟩,⟨1/6,3/5⟩,⟨7031/50,22031/100⟩⟩
    (part5) (Witness.leaf (11/2) ⟨⟨6/25,7/25⟩,⟨23/60,3/5⟩,⟨7031/50,22031/100⟩⟩ checkLeaf166) (by decide +kernel) (by decide +kernel)
  have part7 := Witness.ratioRows (11/2) ⟨⟨6/25,7/25⟩,⟨1/6,11/40⟩,⟨22031/100,300⟩⟩
    (Witness.leaf (11/2) ⟨⟨6/25,7/25⟩,⟨1/6,53/240⟩,⟨22031/100,300⟩⟩ checkLeaf167) (Witness.leaf (11/2) ⟨⟨6/25,7/25⟩,⟨53/240,11/40⟩,⟨22031/100,300⟩⟩ checkLeaf168) (by decide +kernel) (by decide +kernel)
  have part8 := Witness.ratioRows (11/2) ⟨⟨6/25,7/25⟩,⟨1/6,23/60⟩,⟨22031/100,300⟩⟩
    (part7) (Witness.leaf (11/2) ⟨⟨6/25,7/25⟩,⟨11/40,23/60⟩,⟨22031/100,300⟩⟩ checkLeaf169) (by decide +kernel) (by decide +kernel)
  have part9 := Witness.ratioRows (11/2) ⟨⟨6/25,7/25⟩,⟨1/6,3/5⟩,⟨22031/100,300⟩⟩
    (part8) (Witness.leaf (11/2) ⟨⟨6/25,7/25⟩,⟨23/60,3/5⟩,⟨22031/100,300⟩⟩ checkLeaf170) (by decide +kernel) (by decide +kernel)
  have part10 := Witness.massRows (11/2) ⟨⟨6/25,7/25⟩,⟨1/6,3/5⟩,⟨7031/50,300⟩⟩
    (part6) (part9) (by decide +kernel) (by decide +kernel)
  have part11 := Witness.ratioRows (11/2) ⟨⟨6/25,7/25⟩,⟨1/6,23/60⟩,⟨300,47041/100⟩⟩
    (Witness.leaf (11/2) ⟨⟨6/25,7/25⟩,⟨1/6,11/40⟩,⟨300,47041/100⟩⟩ checkLeaf171) (Witness.leaf (11/2) ⟨⟨6/25,7/25⟩,⟨11/40,23/60⟩,⟨300,47041/100⟩⟩ checkLeaf172) (by decide +kernel) (by decide +kernel)
  have part12 := Witness.ratioRows (11/2) ⟨⟨6/25,7/25⟩,⟨1/6,3/5⟩,⟨300,47041/100⟩⟩
    (part11) (Witness.leaf (11/2) ⟨⟨6/25,7/25⟩,⟨23/60,3/5⟩,⟨300,47041/100⟩⟩ checkLeaf173) (by decide +kernel) (by decide +kernel)
  have part13 := Witness.thresholdRows (11/2) ⟨⟨6/25,7/25⟩,⟨1/6,3/5⟩,⟨7031/50,47041/100⟩⟩
    (part10) (part12) (by decide +kernel) (by decide +kernel)
  exact part13

theorem box14 : ∃ c : Cover, c.check (11/2) ⟨⟨7/25,33/100⟩,⟨1/6,3/5⟩,⟨4432/25,3267/5⟩⟩ = true := by
  have part0 := Witness.thresholdRows (11/2) ⟨⟨7/25,33/100⟩,⟨1/6,31/160⟩,⟨4432/25,3267/5⟩⟩
    (Witness.leaf (11/2) ⟨⟨7/25,33/100⟩,⟨1/6,31/160⟩,⟨4432/25,300⟩⟩ checkLeaf174) (Witness.leaf (11/2) ⟨⟨7/25,33/100⟩,⟨1/6,31/160⟩,⟨300,3267/5⟩⟩ checkLeaf175) (by decide +kernel) (by decide +kernel)
  have part1 := Witness.ratioRows (11/2) ⟨⟨7/25,33/100⟩,⟨31/160,53/240⟩,⟨4432/25,300⟩⟩
    (Witness.leaf (11/2) ⟨⟨7/25,33/100⟩,⟨31/160,199/960⟩,⟨4432/25,300⟩⟩ checkLeaf176) (Witness.leaf (11/2) ⟨⟨7/25,33/100⟩,⟨199/960,53/240⟩,⟨4432/25,300⟩⟩ checkLeaf177) (by decide +kernel) (by decide +kernel)
  have part2 := Witness.thresholdRows (11/2) ⟨⟨7/25,33/100⟩,⟨31/160,53/240⟩,⟨4432/25,3267/5⟩⟩
    (part1) (Witness.leaf (11/2) ⟨⟨7/25,33/100⟩,⟨31/160,53/240⟩,⟨300,3267/5⟩⟩ checkLeaf178) (by decide +kernel) (by decide +kernel)
  have part3 := Witness.ratioRows (11/2) ⟨⟨7/25,33/100⟩,⟨1/6,53/240⟩,⟨4432/25,3267/5⟩⟩
    (part0) (part2) (by decide +kernel) (by decide +kernel)
  have part4 := Witness.ratioRows (11/2) ⟨⟨7/25,33/100⟩,⟨53/240,119/480⟩,⟨4432/25,5966/25⟩⟩
    (Witness.leaf (11/2) ⟨⟨7/25,33/100⟩,⟨53/240,15/64⟩,⟨4432/25,5966/25⟩⟩ checkLeaf179) (Witness.leaf (11/2) ⟨⟨7/25,33/100⟩,⟨15/64,119/480⟩,⟨4432/25,5966/25⟩⟩ checkLeaf180) (by decide +kernel) (by decide +kernel)
  have part5 := Witness.massRows (11/2) ⟨⟨7/25,33/100⟩,⟨53/240,119/480⟩,⟨4432/25,300⟩⟩
    (part4) (Witness.leaf (11/2) ⟨⟨7/25,33/100⟩,⟨53/240,119/480⟩,⟨5966/25,300⟩⟩ checkLeaf181) (by decide +kernel) (by decide +kernel)
  have part6 := Witness.massRows (11/2) ⟨⟨7/25,33/100⟩,⟨119/480,11/40⟩,⟨4432/25,300⟩⟩
    (Witness.leaf (11/2) ⟨⟨7/25,33/100⟩,⟨119/480,11/40⟩,⟨4432/25,5966/25⟩⟩ checkLeaf182) (Witness.leaf (11/2) ⟨⟨7/25,33/100⟩,⟨119/480,11/40⟩,⟨5966/25,300⟩⟩ checkLeaf183) (by decide +kernel) (by decide +kernel)
  have part7 := Witness.ratioRows (11/2) ⟨⟨7/25,33/100⟩,⟨53/240,11/40⟩,⟨4432/25,300⟩⟩
    (part5) (part6) (by decide +kernel) (by decide +kernel)
  have part8 := Witness.thresholdRows (11/2) ⟨⟨7/25,33/100⟩,⟨53/240,11/40⟩,⟨4432/25,3267/5⟩⟩
    (part7) (Witness.leaf (11/2) ⟨⟨7/25,33/100⟩,⟨53/240,11/40⟩,⟨300,3267/5⟩⟩ checkLeaf184) (by decide +kernel) (by decide +kernel)
  have part9 := Witness.ratioRows (11/2) ⟨⟨7/25,33/100⟩,⟨1/6,11/40⟩,⟨4432/25,3267/5⟩⟩
    (part3) (part8) (by decide +kernel) (by decide +kernel)
  have part10 := Witness.massRows (11/2) ⟨⟨7/25,33/100⟩,⟨11/40,79/240⟩,⟨4432/25,300⟩⟩
    (Witness.leaf (11/2) ⟨⟨7/25,33/100⟩,⟨11/40,79/240⟩,⟨4432/25,5966/25⟩⟩ checkLeaf185) (Witness.leaf (11/2) ⟨⟨7/25,33/100⟩,⟨11/40,79/240⟩,⟨5966/25,300⟩⟩ checkLeaf186) (by decide +kernel) (by decide +kernel)
  have part11 := Witness.ratioRows (11/2) ⟨⟨7/25,33/100⟩,⟨11/40,23/60⟩,⟨4432/25,300⟩⟩
    (part10) (Witness.leaf (11/2) ⟨⟨7/25,33/100⟩,⟨79/240,23/60⟩,⟨4432/25,300⟩⟩ checkLeaf187) (by decide +kernel) (by decide +kernel)
  have part12 := Witness.thresholdRows (11/2) ⟨⟨7/25,33/100⟩,⟨11/40,23/60⟩,⟨4432/25,3267/5⟩⟩
    (part11) (Witness.leaf (11/2) ⟨⟨7/25,33/100⟩,⟨11/40,23/60⟩,⟨300,3267/5⟩⟩ checkLeaf188) (by decide +kernel) (by decide +kernel)
  have part13 := Witness.ratioRows (11/2) ⟨⟨7/25,33/100⟩,⟨1/6,23/60⟩,⟨4432/25,3267/5⟩⟩
    (part9) (part12) (by decide +kernel) (by decide +kernel)
  have part14 := Witness.thresholdRows (11/2) ⟨⟨7/25,33/100⟩,⟨23/60,3/5⟩,⟨4432/25,3267/5⟩⟩
    (Witness.leaf (11/2) ⟨⟨7/25,33/100⟩,⟨23/60,3/5⟩,⟨4432/25,300⟩⟩ checkLeaf189) (Witness.leaf (11/2) ⟨⟨7/25,33/100⟩,⟨23/60,3/5⟩,⟨300,3267/5⟩⟩ checkLeaf190) (by decide +kernel) (by decide +kernel)
  have part15 := Witness.ratioRows (11/2) ⟨⟨7/25,33/100⟩,⟨1/6,3/5⟩,⟨4432/25,3267/5⟩⟩
    (part13) (part14) (by decide +kernel) (by decide +kernel)
  exact part15

end Borcea.InnerRatioGrid
