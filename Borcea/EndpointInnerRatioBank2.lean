import Borcea.EndpointInnerRatioJoin
import Borcea.EndpointInnerRatioLeaves14
import Borcea.EndpointInnerRatioLeaves15
import Borcea.EndpointInnerRatioLeaves16
import Borcea.EndpointInnerRatioLeaves17
import Borcea.EndpointInnerRatioLeaves18
import Borcea.EndpointInnerRatioLeaves19
import Borcea.EndpointInnerRatioLeaves20
import Borcea.EndpointInnerRatioLeaves21

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem box6 : ∃ c : Cover, c.check (9/2) ⟨⟨3/25,7/50⟩,⟨1/6,2/5⟩,⟨5647/100,11761/100⟩⟩ = true := by
  have part0 := Witness.ratioRows (9/2) ⟨⟨3/25,7/50⟩,⟨1/6,47/240⟩,⟨5647/100,5129/80⟩⟩
    (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨1/6,29/160⟩,⟨5647/100,5129/80⟩⟩ checkLeaf099) (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨29/160,47/240⟩,⟨5647/100,5129/80⟩⟩ checkLeaf100) (by decide +kernel) (by decide +kernel)
  have part1 := Witness.massRows (9/2) ⟨⟨3/25,7/50⟩,⟨1/6,47/240⟩,⟨5647/100,14351/200⟩⟩
    (part0) (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨1/6,47/240⟩,⟨5129/80,14351/200⟩⟩ checkLeaf101) (by decide +kernel) (by decide +kernel)
  have part2 := Witness.ratioRows (9/2) ⟨⟨3/25,7/50⟩,⟨47/240,9/40⟩,⟨5647/100,14351/200⟩⟩
    (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨47/240,101/480⟩,⟨5647/100,14351/200⟩⟩ checkLeaf102) (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨101/480,9/40⟩,⟨5647/100,14351/200⟩⟩ checkLeaf103) (by decide +kernel) (by decide +kernel)
  have part3 := Witness.ratioRows (9/2) ⟨⟨3/25,7/50⟩,⟨1/6,9/40⟩,⟨5647/100,14351/200⟩⟩
    (part1) (part2) (by decide +kernel) (by decide +kernel)
  have part4 := Witness.massRows (9/2) ⟨⟨3/25,7/50⟩,⟨23/96,61/240⟩,⟨5647/100,14351/200⟩⟩
    (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨23/96,61/240⟩,⟨5647/100,5129/80⟩⟩ checkLeaf105) (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨23/96,61/240⟩,⟨5129/80,14351/200⟩⟩ checkLeaf106) (by decide +kernel) (by decide +kernel)
  have part5 := Witness.ratioRows (9/2) ⟨⟨3/25,7/50⟩,⟨9/40,61/240⟩,⟨5647/100,14351/200⟩⟩
    (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨9/40,23/96⟩,⟨5647/100,14351/200⟩⟩ checkLeaf104) (part4) (by decide +kernel) (by decide +kernel)
  have part6 := Witness.ratioRows (9/2) ⟨⟨3/25,7/50⟩,⟨61/240,17/60⟩,⟨5647/100,5129/80⟩⟩
    (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨61/240,43/160⟩,⟨5647/100,5129/80⟩⟩ checkLeaf107) (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨43/160,17/60⟩,⟨5647/100,5129/80⟩⟩ checkLeaf108) (by decide +kernel) (by decide +kernel)
  have part7 := Witness.massRows (9/2) ⟨⟨3/25,7/50⟩,⟨61/240,17/60⟩,⟨5647/100,14351/200⟩⟩
    (part6) (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨61/240,17/60⟩,⟨5129/80,14351/200⟩⟩ checkLeaf109) (by decide +kernel) (by decide +kernel)
  have part8 := Witness.ratioRows (9/2) ⟨⟨3/25,7/50⟩,⟨9/40,17/60⟩,⟨5647/100,14351/200⟩⟩
    (part5) (part7) (by decide +kernel) (by decide +kernel)
  have part9 := Witness.ratioRows (9/2) ⟨⟨3/25,7/50⟩,⟨1/6,17/60⟩,⟨5647/100,14351/200⟩⟩
    (part3) (part8) (by decide +kernel) (by decide +kernel)
  have part10 := Witness.massRows (9/2) ⟨⟨3/25,7/50⟩,⟨17/60,2/5⟩,⟨5647/100,14351/200⟩⟩
    (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨17/60,2/5⟩,⟨5647/100,5129/80⟩⟩ checkLeaf110) (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨17/60,2/5⟩,⟨5129/80,14351/200⟩⟩ checkLeaf111) (by decide +kernel) (by decide +kernel)
  have part11 := Witness.ratioRows (9/2) ⟨⟨3/25,7/50⟩,⟨1/6,2/5⟩,⟨5647/100,14351/200⟩⟩
    (part9) (part10) (by decide +kernel) (by decide +kernel)
  have part12 := Witness.ratioRows (9/2) ⟨⟨3/25,7/50⟩,⟨1/6,9/40⟩,⟨14351/200,2176/25⟩⟩
    (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨1/6,47/240⟩,⟨14351/200,2176/25⟩⟩ checkLeaf112) (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨47/240,9/40⟩,⟨14351/200,2176/25⟩⟩ checkLeaf113) (by decide +kernel) (by decide +kernel)
  have part13 := Witness.ratioRows (9/2) ⟨⟨3/25,7/50⟩,⟨9/40,17/60⟩,⟨14351/200,2176/25⟩⟩
    (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨9/40,61/240⟩,⟨14351/200,2176/25⟩⟩ checkLeaf114) (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨61/240,17/60⟩,⟨14351/200,2176/25⟩⟩ checkLeaf115) (by decide +kernel) (by decide +kernel)
  have part14 := Witness.ratioRows (9/2) ⟨⟨3/25,7/50⟩,⟨1/6,17/60⟩,⟨14351/200,2176/25⟩⟩
    (part12) (part13) (by decide +kernel) (by decide +kernel)
  have part15 := Witness.ratioRows (9/2) ⟨⟨3/25,7/50⟩,⟨1/6,2/5⟩,⟨14351/200,2176/25⟩⟩
    (part14) (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨17/60,2/5⟩,⟨14351/200,2176/25⟩⟩ checkLeaf116) (by decide +kernel) (by decide +kernel)
  have part16 := Witness.massRows (9/2) ⟨⟨3/25,7/50⟩,⟨1/6,2/5⟩,⟨5647/100,2176/25⟩⟩
    (part11) (part15) (by decide +kernel) (by decide +kernel)
  have part17 := Witness.ratioRows (9/2) ⟨⟨3/25,7/50⟩,⟨1/6,9/40⟩,⟨2176/25,11761/100⟩⟩
    (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨1/6,47/240⟩,⟨2176/25,11761/100⟩⟩ checkLeaf117) (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨47/240,9/40⟩,⟨2176/25,11761/100⟩⟩ checkLeaf118) (by decide +kernel) (by decide +kernel)
  have part18 := Witness.ratioRows (9/2) ⟨⟨3/25,7/50⟩,⟨9/40,17/60⟩,⟨2176/25,11761/100⟩⟩
    (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨9/40,61/240⟩,⟨2176/25,11761/100⟩⟩ checkLeaf119) (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨61/240,17/60⟩,⟨2176/25,11761/100⟩⟩ checkLeaf120) (by decide +kernel) (by decide +kernel)
  have part19 := Witness.ratioRows (9/2) ⟨⟨3/25,7/50⟩,⟨1/6,17/60⟩,⟨2176/25,11761/100⟩⟩
    (part17) (part18) (by decide +kernel) (by decide +kernel)
  have part20 := Witness.ratioRows (9/2) ⟨⟨3/25,7/50⟩,⟨1/6,2/5⟩,⟨2176/25,11761/100⟩⟩
    (part19) (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨17/60,2/5⟩,⟨2176/25,11761/100⟩⟩ checkLeaf121) (by decide +kernel) (by decide +kernel)
  have part21 := Witness.massRows (9/2) ⟨⟨3/25,7/50⟩,⟨1/6,2/5⟩,⟨5647/100,11761/100⟩⟩
    (part16) (part20) (by decide +kernel) (by decide +kernel)
  exact part21

theorem box7 : ∃ c : Cover, c.check (7/2) ⟨⟨3/25,7/50⟩,⟨2/5,3/5⟩,⟨5647/100,11761/100⟩⟩ = true := by
  have part0 := Witness.massRows (7/2) ⟨⟨3/25,7/50⟩,⟨2/5,3/5⟩,⟨5647/100,11761/100⟩⟩
    (Witness.leaf (7/2) ⟨⟨3/25,7/50⟩,⟨2/5,3/5⟩,⟨5647/100,2176/25⟩⟩ checkLeaf122) (Witness.leaf (7/2) ⟨⟨3/25,7/50⟩,⟨2/5,3/5⟩,⟨2176/25,11761/100⟩⟩ checkLeaf123) (by decide +kernel) (by decide +kernel)
  exact part0

theorem box8 : ∃ c : Cover, c.check (9/2) ⟨⟨7/50,17/100⟩,⟨1/6,2/5⟩,⟨7613/100,17341/100⟩⟩ = true := by
  have part0 := Witness.ratioRows (9/2) ⟨⟨7/50,17/100⟩,⟨47/240,9/40⟩,⟨7613/100,2009/20⟩⟩
    (Witness.leaf (9/2) ⟨⟨7/50,17/100⟩,⟨47/240,101/480⟩,⟨7613/100,2009/20⟩⟩ checkLeaf125) (Witness.leaf (9/2) ⟨⟨7/50,17/100⟩,⟨101/480,9/40⟩,⟨7613/100,2009/20⟩⟩ checkLeaf126) (by decide +kernel) (by decide +kernel)
  have part1 := Witness.ratioRows (9/2) ⟨⟨7/50,17/100⟩,⟨1/6,9/40⟩,⟨7613/100,2009/20⟩⟩
    (Witness.leaf (9/2) ⟨⟨7/50,17/100⟩,⟨1/6,47/240⟩,⟨7613/100,2009/20⟩⟩ checkLeaf124) (part0) (by decide +kernel) (by decide +kernel)
  have part2 := Witness.ratioRows (9/2) ⟨⟨7/50,17/100⟩,⟨9/40,61/240⟩,⟨7613/100,2009/20⟩⟩
    (Witness.leaf (9/2) ⟨⟨7/50,17/100⟩,⟨9/40,23/96⟩,⟨7613/100,2009/20⟩⟩ checkLeaf127) (Witness.leaf (9/2) ⟨⟨7/50,17/100⟩,⟨23/96,61/240⟩,⟨7613/100,2009/20⟩⟩ checkLeaf128) (by decide +kernel) (by decide +kernel)
  have part3 := Witness.massRows (9/2) ⟨⟨7/50,17/100⟩,⟨61/240,17/60⟩,⟨7613/100,2009/20⟩⟩
    (Witness.leaf (9/2) ⟨⟨7/50,17/100⟩,⟨61/240,17/60⟩,⟨7613/100,8829/100⟩⟩ checkLeaf129) (Witness.leaf (9/2) ⟨⟨7/50,17/100⟩,⟨61/240,17/60⟩,⟨8829/100,2009/20⟩⟩ checkLeaf130) (by decide +kernel) (by decide +kernel)
  have part4 := Witness.ratioRows (9/2) ⟨⟨7/50,17/100⟩,⟨9/40,17/60⟩,⟨7613/100,2009/20⟩⟩
    (part2) (part3) (by decide +kernel) (by decide +kernel)
  have part5 := Witness.ratioRows (9/2) ⟨⟨7/50,17/100⟩,⟨1/6,17/60⟩,⟨7613/100,2009/20⟩⟩
    (part1) (part4) (by decide +kernel) (by decide +kernel)
  have part6 := Witness.ratioRows (9/2) ⟨⟨7/50,17/100⟩,⟨1/6,2/5⟩,⟨7613/100,2009/20⟩⟩
    (part5) (Witness.leaf (9/2) ⟨⟨7/50,17/100⟩,⟨17/60,2/5⟩,⟨7613/100,2009/20⟩⟩ checkLeaf131) (by decide +kernel) (by decide +kernel)
  have part7 := Witness.ratioRows (9/2) ⟨⟨7/50,17/100⟩,⟨1/6,17/60⟩,⟨2009/20,12477/100⟩⟩
    (Witness.leaf (9/2) ⟨⟨7/50,17/100⟩,⟨1/6,9/40⟩,⟨2009/20,12477/100⟩⟩ checkLeaf132) (Witness.leaf (9/2) ⟨⟨7/50,17/100⟩,⟨9/40,17/60⟩,⟨2009/20,12477/100⟩⟩ checkLeaf133) (by decide +kernel) (by decide +kernel)
  have part8 := Witness.ratioRows (9/2) ⟨⟨7/50,17/100⟩,⟨1/6,2/5⟩,⟨2009/20,12477/100⟩⟩
    (part7) (Witness.leaf (9/2) ⟨⟨7/50,17/100⟩,⟨17/60,2/5⟩,⟨2009/20,12477/100⟩⟩ checkLeaf134) (by decide +kernel) (by decide +kernel)
  have part9 := Witness.massRows (9/2) ⟨⟨7/50,17/100⟩,⟨1/6,2/5⟩,⟨7613/100,12477/100⟩⟩
    (part6) (part8) (by decide +kernel) (by decide +kernel)
  have part10 := Witness.ratioRows (9/2) ⟨⟨7/50,17/100⟩,⟨1/6,17/60⟩,⟨12477/100,17341/100⟩⟩
    (Witness.leaf (9/2) ⟨⟨7/50,17/100⟩,⟨1/6,9/40⟩,⟨12477/100,17341/100⟩⟩ checkLeaf135) (Witness.leaf (9/2) ⟨⟨7/50,17/100⟩,⟨9/40,17/60⟩,⟨12477/100,17341/100⟩⟩ checkLeaf136) (by decide +kernel) (by decide +kernel)
  have part11 := Witness.ratioRows (9/2) ⟨⟨7/50,17/100⟩,⟨1/6,2/5⟩,⟨12477/100,17341/100⟩⟩
    (part10) (Witness.leaf (9/2) ⟨⟨7/50,17/100⟩,⟨17/60,2/5⟩,⟨12477/100,17341/100⟩⟩ checkLeaf137) (by decide +kernel) (by decide +kernel)
  have part12 := Witness.massRows (9/2) ⟨⟨7/50,17/100⟩,⟨1/6,2/5⟩,⟨7613/100,17341/100⟩⟩
    (part9) (part11) (by decide +kernel) (by decide +kernel)
  exact part12

theorem box9 : ∃ c : Cover, c.check (7/2) ⟨⟨7/50,17/100⟩,⟨2/5,3/5⟩,⟨7613/100,17341/100⟩⟩ = true := by
  have part0 := Witness.massRows (7/2) ⟨⟨7/50,17/100⟩,⟨2/5,3/5⟩,⟨7613/100,17341/100⟩⟩
    (Witness.leaf (7/2) ⟨⟨7/50,17/100⟩,⟨2/5,3/5⟩,⟨7613/100,12477/100⟩⟩ checkLeaf138) (Witness.leaf (7/2) ⟨⟨7/50,17/100⟩,⟨2/5,3/5⟩,⟨12477/100,17341/100⟩⟩ checkLeaf139) (by decide +kernel) (by decide +kernel)
  exact part0

theorem box10 : ∃ c : Cover, c.check (9/2) ⟨⟨17/100,1/5⟩,⟨1/6,2/5⟩,⟨11097/100,240⟩⟩ = true := by
  have part0 := Witness.ratioRows (9/2) ⟨⟨17/100,1/5⟩,⟨1/6,9/40⟩,⟨11097/100,35097/200⟩⟩
    (Witness.leaf (9/2) ⟨⟨17/100,1/5⟩,⟨1/6,47/240⟩,⟨11097/100,35097/200⟩⟩ checkLeaf140) (Witness.leaf (9/2) ⟨⟨17/100,1/5⟩,⟨47/240,9/40⟩,⟨11097/100,35097/200⟩⟩ checkLeaf141) (by decide +kernel) (by decide +kernel)
  have part1 := Witness.massRows (9/2) ⟨⟨17/100,1/5⟩,⟨9/40,17/60⟩,⟨11097/100,35097/200⟩⟩
    (Witness.leaf (9/2) ⟨⟨17/100,1/5⟩,⟨9/40,17/60⟩,⟨11097/100,57291/400⟩⟩ checkLeaf142) (Witness.leaf (9/2) ⟨⟨17/100,1/5⟩,⟨9/40,17/60⟩,⟨57291/400,35097/200⟩⟩ checkLeaf143) (by decide +kernel) (by decide +kernel)
  have part2 := Witness.ratioRows (9/2) ⟨⟨17/100,1/5⟩,⟨1/6,17/60⟩,⟨11097/100,35097/200⟩⟩
    (part0) (part1) (by decide +kernel) (by decide +kernel)
  have part3 := Witness.ratioRows (9/2) ⟨⟨17/100,1/5⟩,⟨1/6,2/5⟩,⟨11097/100,35097/200⟩⟩
    (part2) (Witness.leaf (9/2) ⟨⟨17/100,1/5⟩,⟨17/60,2/5⟩,⟨11097/100,35097/200⟩⟩ checkLeaf144) (by decide +kernel) (by decide +kernel)
  have part4 := Witness.ratioRows (9/2) ⟨⟨17/100,1/5⟩,⟨1/6,17/60⟩,⟨35097/200,240⟩⟩
    (Witness.leaf (9/2) ⟨⟨17/100,1/5⟩,⟨1/6,9/40⟩,⟨35097/200,240⟩⟩ checkLeaf145) (Witness.leaf (9/2) ⟨⟨17/100,1/5⟩,⟨9/40,17/60⟩,⟨35097/200,240⟩⟩ checkLeaf146) (by decide +kernel) (by decide +kernel)
  have part5 := Witness.ratioRows (9/2) ⟨⟨17/100,1/5⟩,⟨1/6,2/5⟩,⟨35097/200,240⟩⟩
    (part4) (Witness.leaf (9/2) ⟨⟨17/100,1/5⟩,⟨17/60,2/5⟩,⟨35097/200,240⟩⟩ checkLeaf147) (by decide +kernel) (by decide +kernel)
  have part6 := Witness.massRows (9/2) ⟨⟨17/100,1/5⟩,⟨1/6,2/5⟩,⟨11097/100,240⟩⟩
    (part3) (part5) (by decide +kernel) (by decide +kernel)
  exact part6

theorem box11 : ∃ c : Cover, c.check (7/2) ⟨⟨17/100,1/5⟩,⟨2/5,3/5⟩,⟨11097/100,240⟩⟩ = true := by
  have part0 := Witness.massRows (7/2) ⟨⟨17/100,1/5⟩,⟨2/5,3/5⟩,⟨11097/100,240⟩⟩
    (Witness.leaf (7/2) ⟨⟨17/100,1/5⟩,⟨2/5,3/5⟩,⟨11097/100,35097/200⟩⟩ checkLeaf148) (Witness.leaf (7/2) ⟨⟨17/100,1/5⟩,⟨2/5,3/5⟩,⟨35097/200,240⟩⟩ checkLeaf149) (by decide +kernel) (by decide +kernel)
  exact part0

end Borcea.InnerRatioGrid
