import Borcea.EndpointInnerRatioJoin
import Borcea.EndpointInnerBelowLeaves0
import Borcea.EndpointInnerBelowLeaves1
import Borcea.EndpointInnerBelowLeaves2
import Borcea.EndpointInnerBelowLeaves3
import Borcea.EndpointInnerBelowLeaves4
import Borcea.EndpointInnerBelowLeaves5
import Borcea.EndpointInnerBelowLeaves6
import Borcea.EndpointInnerBelowLeaves7
import Borcea.EndpointInnerBelowLeaves8
import Borcea.EndpointInnerBelowLeaves9
import Borcea.EndpointInnerBelowLeaves10
import Borcea.EndpointInnerBelowLeaves11
import Borcea.EndpointInnerBelowLeaves12
import Borcea.EndpointInnerBelowLeaves13
import Borcea.EndpointInnerBelowLeaves14

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem belowBox2 : Witness (9/2) ⟨⟨21/200,11/100⟩,⟨1/6,2/5⟩,⟨953/25,1089/25⟩⟩ := by
  have part0 := Witness.ratioRows (9/2) ⟨⟨21/200,11/100⟩,⟨1/6,29/160⟩,⟨953/25,1021/25⟩⟩
    (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨1/6,167/960⟩,⟨953/25,1021/25⟩⟩ belowLeaf0) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨167/960,29/160⟩,⟨953/25,1021/25⟩⟩ belowLeaf1) (by decide +kernel) (by decide +kernel)
  have part1 := Witness.massRows (9/2) ⟨⟨21/200,11/100⟩,⟨1/6,29/160⟩,⟨953/25,1089/25⟩⟩
    (part0) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨1/6,29/160⟩,⟨1021/25,1089/25⟩⟩ belowLeaf2) (by decide +kernel) (by decide +kernel)
  have part2 := Witness.ratioRows (9/2) ⟨⟨21/200,11/100⟩,⟨29/160,47/240⟩,⟨953/25,1021/25⟩⟩
    (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨29/160,181/960⟩,⟨953/25,1021/25⟩⟩ belowLeaf3) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨181/960,47/240⟩,⟨953/25,1021/25⟩⟩ belowLeaf4) (by decide +kernel) (by decide +kernel)
  have part3 := Witness.massRows (9/2) ⟨⟨21/200,11/100⟩,⟨29/160,47/240⟩,⟨953/25,1089/25⟩⟩
    (part2) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨29/160,47/240⟩,⟨1021/25,1089/25⟩⟩ belowLeaf5) (by decide +kernel) (by decide +kernel)
  have part4 := Witness.ratioRows (9/2) ⟨⟨21/200,11/100⟩,⟨1/6,47/240⟩,⟨953/25,1089/25⟩⟩
    (part1) (part3) (by decide +kernel) (by decide +kernel)
  have part5 := Witness.ratioRows (9/2) ⟨⟨21/200,11/100⟩,⟨47/240,101/480⟩,⟨953/25,1021/25⟩⟩
    (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨47/240,13/64⟩,⟨953/25,1021/25⟩⟩ belowLeaf6) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨13/64,101/480⟩,⟨953/25,1021/25⟩⟩ belowLeaf7) (by decide +kernel) (by decide +kernel)
  have part6 := Witness.massRows (9/2) ⟨⟨21/200,11/100⟩,⟨47/240,101/480⟩,⟨953/25,1089/25⟩⟩
    (part5) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨47/240,101/480⟩,⟨1021/25,1089/25⟩⟩ belowLeaf8) (by decide +kernel) (by decide +kernel)
  have part7 := Witness.ratioRows (9/2) ⟨⟨21/200,11/100⟩,⟨101/480,9/40⟩,⟨953/25,1021/25⟩⟩
    (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨101/480,209/960⟩,⟨953/25,1021/25⟩⟩ belowLeaf9) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨209/960,9/40⟩,⟨953/25,1021/25⟩⟩ belowLeaf10) (by decide +kernel) (by decide +kernel)
  have part8 := Witness.massRows (9/2) ⟨⟨21/200,11/100⟩,⟨101/480,9/40⟩,⟨953/25,1089/25⟩⟩
    (part7) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨101/480,9/40⟩,⟨1021/25,1089/25⟩⟩ belowLeaf11) (by decide +kernel) (by decide +kernel)
  have part9 := Witness.ratioRows (9/2) ⟨⟨21/200,11/100⟩,⟨47/240,9/40⟩,⟨953/25,1089/25⟩⟩
    (part6) (part8) (by decide +kernel) (by decide +kernel)
  have part10 := Witness.ratioRows (9/2) ⟨⟨21/200,11/100⟩,⟨1/6,9/40⟩,⟨953/25,1089/25⟩⟩
    (part4) (part9) (by decide +kernel) (by decide +kernel)
  have part11 := Witness.ratioRows (9/2) ⟨⟨21/200,11/100⟩,⟨9/40,23/96⟩,⟨953/25,1021/25⟩⟩
    (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨9/40,223/960⟩,⟨953/25,1021/25⟩⟩ belowLeaf12) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨223/960,23/96⟩,⟨953/25,1021/25⟩⟩ belowLeaf13) (by decide +kernel) (by decide +kernel)
  have part12 := Witness.massRows (9/2) ⟨⟨21/200,11/100⟩,⟨9/40,23/96⟩,⟨953/25,1089/25⟩⟩
    (part11) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨9/40,23/96⟩,⟨1021/25,1089/25⟩⟩ belowLeaf14) (by decide +kernel) (by decide +kernel)
  have part13 := Witness.massRows (9/2) ⟨⟨21/200,11/100⟩,⟨23/96,79/320⟩,⟨953/25,1021/25⟩⟩
    (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨23/96,79/320⟩,⟨953/25,987/25⟩⟩ belowLeaf15) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨23/96,79/320⟩,⟨987/25,1021/25⟩⟩ belowLeaf16) (by decide +kernel) (by decide +kernel)
  have part14 := Witness.massRows (9/2) ⟨⟨21/200,11/100⟩,⟨79/320,61/240⟩,⟨953/25,1021/25⟩⟩
    (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨79/320,61/240⟩,⟨953/25,987/25⟩⟩ belowLeaf17) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨79/320,61/240⟩,⟨987/25,1021/25⟩⟩ belowLeaf18) (by decide +kernel) (by decide +kernel)
  have part15 := Witness.ratioRows (9/2) ⟨⟨21/200,11/100⟩,⟨23/96,61/240⟩,⟨953/25,1021/25⟩⟩
    (part13) (part14) (by decide +kernel) (by decide +kernel)
  have part16 := Witness.ratioRows (9/2) ⟨⟨21/200,11/100⟩,⟨23/96,61/240⟩,⟨1021/25,1089/25⟩⟩
    (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨23/96,79/320⟩,⟨1021/25,1089/25⟩⟩ belowLeaf19) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨79/320,61/240⟩,⟨1021/25,1089/25⟩⟩ belowLeaf20) (by decide +kernel) (by decide +kernel)
  have part17 := Witness.massRows (9/2) ⟨⟨21/200,11/100⟩,⟨23/96,61/240⟩,⟨953/25,1089/25⟩⟩
    (part15) (part16) (by decide +kernel) (by decide +kernel)
  have part18 := Witness.ratioRows (9/2) ⟨⟨21/200,11/100⟩,⟨9/40,61/240⟩,⟨953/25,1089/25⟩⟩
    (part12) (part17) (by decide +kernel) (by decide +kernel)
  have part19 := Witness.ratioRows (9/2) ⟨⟨21/200,11/100⟩,⟨61/240,251/960⟩,⟨953/25,987/25⟩⟩
    (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨61/240,33/128⟩,⟨953/25,987/25⟩⟩ belowLeaf21) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨33/128,251/960⟩,⟨953/25,987/25⟩⟩ belowLeaf22) (by decide +kernel) (by decide +kernel)
  have part20 := Witness.massRows (9/2) ⟨⟨21/200,11/100⟩,⟨61/240,251/960⟩,⟨953/25,1021/25⟩⟩
    (part19) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨61/240,251/960⟩,⟨987/25,1021/25⟩⟩ belowLeaf23) (by decide +kernel) (by decide +kernel)
  have part21 := Witness.massRows (9/2) ⟨⟨21/200,11/100⟩,⟨251/960,43/160⟩,⟨953/25,1021/25⟩⟩
    (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨251/960,43/160⟩,⟨953/25,987/25⟩⟩ belowLeaf24) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨251/960,43/160⟩,⟨987/25,1021/25⟩⟩ belowLeaf25) (by decide +kernel) (by decide +kernel)
  have part22 := Witness.ratioRows (9/2) ⟨⟨21/200,11/100⟩,⟨61/240,43/160⟩,⟨953/25,1021/25⟩⟩
    (part20) (part21) (by decide +kernel) (by decide +kernel)
  have part23 := Witness.ratioRows (9/2) ⟨⟨21/200,11/100⟩,⟨61/240,43/160⟩,⟨1021/25,1089/25⟩⟩
    (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨61/240,251/960⟩,⟨1021/25,1089/25⟩⟩ belowLeaf26) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨251/960,43/160⟩,⟨1021/25,1089/25⟩⟩ belowLeaf27) (by decide +kernel) (by decide +kernel)
  have part24 := Witness.massRows (9/2) ⟨⟨21/200,11/100⟩,⟨61/240,43/160⟩,⟨953/25,1089/25⟩⟩
    (part22) (part23) (by decide +kernel) (by decide +kernel)
  have part25 := Witness.massRows (9/2) ⟨⟨21/200,11/100⟩,⟨43/160,53/192⟩,⟨953/25,1021/25⟩⟩
    (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨43/160,53/192⟩,⟨953/25,987/25⟩⟩ belowLeaf28) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨43/160,53/192⟩,⟨987/25,1021/25⟩⟩ belowLeaf29) (by decide +kernel) (by decide +kernel)
  have part26 := Witness.massRows (9/2) ⟨⟨21/200,11/100⟩,⟨53/192,17/60⟩,⟨953/25,1021/25⟩⟩
    (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨53/192,17/60⟩,⟨953/25,987/25⟩⟩ belowLeaf30) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨53/192,17/60⟩,⟨987/25,1021/25⟩⟩ belowLeaf31) (by decide +kernel) (by decide +kernel)
  have part27 := Witness.ratioRows (9/2) ⟨⟨21/200,11/100⟩,⟨43/160,17/60⟩,⟨953/25,1021/25⟩⟩
    (part25) (part26) (by decide +kernel) (by decide +kernel)
  have part28 := Witness.ratioRows (9/2) ⟨⟨21/200,11/100⟩,⟨43/160,17/60⟩,⟨1021/25,1089/25⟩⟩
    (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨43/160,53/192⟩,⟨1021/25,1089/25⟩⟩ belowLeaf32) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨53/192,17/60⟩,⟨1021/25,1089/25⟩⟩ belowLeaf33) (by decide +kernel) (by decide +kernel)
  have part29 := Witness.massRows (9/2) ⟨⟨21/200,11/100⟩,⟨43/160,17/60⟩,⟨953/25,1089/25⟩⟩
    (part27) (part28) (by decide +kernel) (by decide +kernel)
  have part30 := Witness.ratioRows (9/2) ⟨⟨21/200,11/100⟩,⟨61/240,17/60⟩,⟨953/25,1089/25⟩⟩
    (part24) (part29) (by decide +kernel) (by decide +kernel)
  have part31 := Witness.ratioRows (9/2) ⟨⟨21/200,11/100⟩,⟨9/40,17/60⟩,⟨953/25,1089/25⟩⟩
    (part18) (part30) (by decide +kernel) (by decide +kernel)
  have part32 := Witness.ratioRows (9/2) ⟨⟨21/200,11/100⟩,⟨1/6,17/60⟩,⟨953/25,1089/25⟩⟩
    (part10) (part31) (by decide +kernel) (by decide +kernel)
  have part33 := Witness.massRows (9/2) ⟨⟨21/200,11/100⟩,⟨17/60,143/480⟩,⟨953/25,1021/25⟩⟩
    (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨17/60,143/480⟩,⟨953/25,987/25⟩⟩ belowLeaf34) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨17/60,143/480⟩,⟨987/25,1021/25⟩⟩ belowLeaf35) (by decide +kernel) (by decide +kernel)
  have part34 := Witness.ratioRows (9/2) ⟨⟨21/200,11/100⟩,⟨17/60,5/16⟩,⟨953/25,1021/25⟩⟩
    (part33) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨143/480,5/16⟩,⟨953/25,1021/25⟩⟩ belowLeaf36) (by decide +kernel) (by decide +kernel)
  have part35 := Witness.massRows (9/2) ⟨⟨21/200,11/100⟩,⟨17/60,5/16⟩,⟨953/25,1089/25⟩⟩
    (part34) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨17/60,5/16⟩,⟨1021/25,1089/25⟩⟩ belowLeaf37) (by decide +kernel) (by decide +kernel)
  have part36 := Witness.ratioRows (9/2) ⟨⟨21/200,11/100⟩,⟨17/60,41/120⟩,⟨953/25,1089/25⟩⟩
    (part35) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨5/16,41/120⟩,⟨953/25,1089/25⟩⟩ belowLeaf38) (by decide +kernel) (by decide +kernel)
  have part37 := Witness.ratioRows (9/2) ⟨⟨21/200,11/100⟩,⟨17/60,2/5⟩,⟨953/25,1089/25⟩⟩
    (part36) (Witness.leaf (9/2) ⟨⟨21/200,11/100⟩,⟨41/120,2/5⟩,⟨953/25,1089/25⟩⟩ belowLeaf39) (by decide +kernel) (by decide +kernel)
  have part38 := Witness.ratioRows (9/2) ⟨⟨21/200,11/100⟩,⟨1/6,2/5⟩,⟨953/25,1089/25⟩⟩
    (part32) (part37) (by decide +kernel) (by decide +kernel)
  exact part38

theorem belowBox3 : Witness (7/2) ⟨⟨21/200,11/100⟩,⟨2/5,3/5⟩,⟨953/25,1089/25⟩⟩ := by
  exact Witness.leaf (7/2) ⟨⟨21/200,11/100⟩,⟨2/5,3/5⟩,⟨953/25,1089/25⟩⟩ belowLeaf40

theorem belowBox4 : Witness (9/2) ⟨⟨11/100,3/25⟩,⟨1/6,2/5⟩,⟨2087/50,477/10⟩⟩ := by
  have part0 := Witness.ratioRows (9/2) ⟨⟨11/100,3/25⟩,⟨1/6,29/160⟩,⟨2087/50,1118/25⟩⟩
    (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨1/6,167/960⟩,⟨2087/50,1118/25⟩⟩ belowLeaf41) (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨167/960,29/160⟩,⟨2087/50,1118/25⟩⟩ belowLeaf42) (by decide +kernel) (by decide +kernel)
  have part1 := Witness.massRows (9/2) ⟨⟨11/100,3/25⟩,⟨1/6,29/160⟩,⟨2087/50,477/10⟩⟩
    (part0) (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨1/6,29/160⟩,⟨1118/25,477/10⟩⟩ belowLeaf43) (by decide +kernel) (by decide +kernel)
  have part2 := Witness.massRows (9/2) ⟨⟨11/100,3/25⟩,⟨29/160,47/240⟩,⟨2087/50,477/10⟩⟩
    (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨29/160,47/240⟩,⟨2087/50,1118/25⟩⟩ belowLeaf44) (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨29/160,47/240⟩,⟨1118/25,477/10⟩⟩ belowLeaf45) (by decide +kernel) (by decide +kernel)
  have part3 := Witness.ratioRows (9/2) ⟨⟨11/100,3/25⟩,⟨1/6,47/240⟩,⟨2087/50,477/10⟩⟩
    (part1) (part2) (by decide +kernel) (by decide +kernel)
  have part4 := Witness.massRows (9/2) ⟨⟨11/100,3/25⟩,⟨47/240,101/480⟩,⟨2087/50,477/10⟩⟩
    (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨47/240,101/480⟩,⟨2087/50,1118/25⟩⟩ belowLeaf46) (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨47/240,101/480⟩,⟨1118/25,477/10⟩⟩ belowLeaf47) (by decide +kernel) (by decide +kernel)
  have part5 := Witness.ratioRows (9/2) ⟨⟨11/100,3/25⟩,⟨101/480,9/40⟩,⟨2087/50,1118/25⟩⟩
    (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨101/480,209/960⟩,⟨2087/50,1118/25⟩⟩ belowLeaf48) (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨209/960,9/40⟩,⟨2087/50,1118/25⟩⟩ belowLeaf49) (by decide +kernel) (by decide +kernel)
  have part6 := Witness.massRows (9/2) ⟨⟨11/100,3/25⟩,⟨101/480,9/40⟩,⟨2087/50,477/10⟩⟩
    (part5) (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨101/480,9/40⟩,⟨1118/25,477/10⟩⟩ belowLeaf50) (by decide +kernel) (by decide +kernel)
  have part7 := Witness.ratioRows (9/2) ⟨⟨11/100,3/25⟩,⟨47/240,9/40⟩,⟨2087/50,477/10⟩⟩
    (part4) (part6) (by decide +kernel) (by decide +kernel)
  have part8 := Witness.ratioRows (9/2) ⟨⟨11/100,3/25⟩,⟨1/6,9/40⟩,⟨2087/50,477/10⟩⟩
    (part3) (part7) (by decide +kernel) (by decide +kernel)
  have part9 := Witness.ratioRows (9/2) ⟨⟨11/100,3/25⟩,⟨9/40,23/96⟩,⟨2087/50,1118/25⟩⟩
    (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨9/40,223/960⟩,⟨2087/50,1118/25⟩⟩ belowLeaf51) (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨223/960,23/96⟩,⟨2087/50,1118/25⟩⟩ belowLeaf52) (by decide +kernel) (by decide +kernel)
  have part10 := Witness.massRows (9/2) ⟨⟨11/100,3/25⟩,⟨9/40,23/96⟩,⟨2087/50,477/10⟩⟩
    (part9) (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨9/40,23/96⟩,⟨1118/25,477/10⟩⟩ belowLeaf53) (by decide +kernel) (by decide +kernel)
  have part11 := Witness.massRows (9/2) ⟨⟨11/100,3/25⟩,⟨79/320,61/240⟩,⟨2087/50,1118/25⟩⟩
    (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨79/320,61/240⟩,⟨2087/50,4323/100⟩⟩ belowLeaf55) (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨79/320,61/240⟩,⟨4323/100,1118/25⟩⟩ belowLeaf56) (by decide +kernel) (by decide +kernel)
  have part12 := Witness.ratioRows (9/2) ⟨⟨11/100,3/25⟩,⟨23/96,61/240⟩,⟨2087/50,1118/25⟩⟩
    (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨23/96,79/320⟩,⟨2087/50,1118/25⟩⟩ belowLeaf54) (part11) (by decide +kernel) (by decide +kernel)
  have part13 := Witness.ratioRows (9/2) ⟨⟨11/100,3/25⟩,⟨23/96,61/240⟩,⟨1118/25,477/10⟩⟩
    (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨23/96,79/320⟩,⟨1118/25,477/10⟩⟩ belowLeaf57) (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨79/320,61/240⟩,⟨1118/25,477/10⟩⟩ belowLeaf58) (by decide +kernel) (by decide +kernel)
  have part14 := Witness.massRows (9/2) ⟨⟨11/100,3/25⟩,⟨23/96,61/240⟩,⟨2087/50,477/10⟩⟩
    (part12) (part13) (by decide +kernel) (by decide +kernel)
  have part15 := Witness.ratioRows (9/2) ⟨⟨11/100,3/25⟩,⟨9/40,61/240⟩,⟨2087/50,477/10⟩⟩
    (part10) (part14) (by decide +kernel) (by decide +kernel)
  have part16 := Witness.massRows (9/2) ⟨⟨11/100,3/25⟩,⟨61/240,251/960⟩,⟨2087/50,1118/25⟩⟩
    (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨61/240,251/960⟩,⟨2087/50,4323/100⟩⟩ belowLeaf59) (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨61/240,251/960⟩,⟨4323/100,1118/25⟩⟩ belowLeaf60) (by decide +kernel) (by decide +kernel)
  have part17 := Witness.massRows (9/2) ⟨⟨11/100,3/25⟩,⟨251/960,43/160⟩,⟨2087/50,1118/25⟩⟩
    (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨251/960,43/160⟩,⟨2087/50,4323/100⟩⟩ belowLeaf61) (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨251/960,43/160⟩,⟨4323/100,1118/25⟩⟩ belowLeaf62) (by decide +kernel) (by decide +kernel)
  have part18 := Witness.ratioRows (9/2) ⟨⟨11/100,3/25⟩,⟨61/240,43/160⟩,⟨2087/50,1118/25⟩⟩
    (part16) (part17) (by decide +kernel) (by decide +kernel)
  have part19 := Witness.ratioRows (9/2) ⟨⟨11/100,3/25⟩,⟨61/240,43/160⟩,⟨1118/25,477/10⟩⟩
    (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨61/240,251/960⟩,⟨1118/25,477/10⟩⟩ belowLeaf63) (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨251/960,43/160⟩,⟨1118/25,477/10⟩⟩ belowLeaf64) (by decide +kernel) (by decide +kernel)
  have part20 := Witness.massRows (9/2) ⟨⟨11/100,3/25⟩,⟨61/240,43/160⟩,⟨2087/50,477/10⟩⟩
    (part18) (part19) (by decide +kernel) (by decide +kernel)
  have part21 := Witness.ratioRows (9/2) ⟨⟨11/100,3/25⟩,⟨43/160,17/60⟩,⟨2087/50,1118/25⟩⟩
    (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨43/160,53/192⟩,⟨2087/50,1118/25⟩⟩ belowLeaf65) (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨53/192,17/60⟩,⟨2087/50,1118/25⟩⟩ belowLeaf66) (by decide +kernel) (by decide +kernel)
  have part22 := Witness.massRows (9/2) ⟨⟨11/100,3/25⟩,⟨43/160,17/60⟩,⟨2087/50,477/10⟩⟩
    (part21) (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨43/160,17/60⟩,⟨1118/25,477/10⟩⟩ belowLeaf67) (by decide +kernel) (by decide +kernel)
  have part23 := Witness.ratioRows (9/2) ⟨⟨11/100,3/25⟩,⟨61/240,17/60⟩,⟨2087/50,477/10⟩⟩
    (part20) (part22) (by decide +kernel) (by decide +kernel)
  have part24 := Witness.ratioRows (9/2) ⟨⟨11/100,3/25⟩,⟨9/40,17/60⟩,⟨2087/50,477/10⟩⟩
    (part15) (part23) (by decide +kernel) (by decide +kernel)
  have part25 := Witness.ratioRows (9/2) ⟨⟨11/100,3/25⟩,⟨1/6,17/60⟩,⟨2087/50,477/10⟩⟩
    (part8) (part24) (by decide +kernel) (by decide +kernel)
  have part26 := Witness.ratioRows (9/2) ⟨⟨11/100,3/25⟩,⟨17/60,5/16⟩,⟨2087/50,1118/25⟩⟩
    (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨17/60,143/480⟩,⟨2087/50,1118/25⟩⟩ belowLeaf68) (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨143/480,5/16⟩,⟨2087/50,1118/25⟩⟩ belowLeaf69) (by decide +kernel) (by decide +kernel)
  have part27 := Witness.massRows (9/2) ⟨⟨11/100,3/25⟩,⟨17/60,5/16⟩,⟨2087/50,477/10⟩⟩
    (part26) (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨17/60,5/16⟩,⟨1118/25,477/10⟩⟩ belowLeaf70) (by decide +kernel) (by decide +kernel)
  have part28 := Witness.ratioRows (9/2) ⟨⟨11/100,3/25⟩,⟨17/60,41/120⟩,⟨2087/50,477/10⟩⟩
    (part27) (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨5/16,41/120⟩,⟨2087/50,477/10⟩⟩ belowLeaf71) (by decide +kernel) (by decide +kernel)
  have part29 := Witness.ratioRows (9/2) ⟨⟨11/100,3/25⟩,⟨17/60,2/5⟩,⟨2087/50,477/10⟩⟩
    (part28) (Witness.leaf (9/2) ⟨⟨11/100,3/25⟩,⟨41/120,2/5⟩,⟨2087/50,477/10⟩⟩ belowLeaf72) (by decide +kernel) (by decide +kernel)
  have part30 := Witness.ratioRows (9/2) ⟨⟨11/100,3/25⟩,⟨1/6,2/5⟩,⟨2087/50,477/10⟩⟩
    (part25) (part29) (by decide +kernel) (by decide +kernel)
  exact part30

theorem belowBox5 : Witness (7/2) ⟨⟨11/100,3/25⟩,⟨2/5,3/5⟩,⟨2087/50,477/10⟩⟩ := by
  exact Witness.leaf (7/2) ⟨⟨11/100,3/25⟩,⟨2/5,3/5⟩,⟨2087/50,477/10⟩⟩ belowLeaf73

theorem belowBox6 : Witness (9/2) ⟨⟨3/25,7/50⟩,⟨1/6,2/5⟩,⟨4941/100,5647/100⟩⟩ := by
  have part0 := Witness.massRows (9/2) ⟨⟨3/25,7/50⟩,⟨1/6,29/160⟩,⟨4941/100,5647/100⟩⟩
    (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨1/6,29/160⟩,⟨4941/100,2647/50⟩⟩ belowLeaf74) (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨1/6,29/160⟩,⟨2647/50,5647/100⟩⟩ belowLeaf75) (by decide +kernel) (by decide +kernel)
  have part1 := Witness.ratioRows (9/2) ⟨⟨3/25,7/50⟩,⟨1/6,47/240⟩,⟨4941/100,5647/100⟩⟩
    (part0) (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨29/160,47/240⟩,⟨4941/100,5647/100⟩⟩ belowLeaf76) (by decide +kernel) (by decide +kernel)
  have part2 := Witness.massRows (9/2) ⟨⟨3/25,7/50⟩,⟨101/480,9/40⟩,⟨4941/100,5647/100⟩⟩
    (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨101/480,9/40⟩,⟨4941/100,2647/50⟩⟩ belowLeaf78) (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨101/480,9/40⟩,⟨2647/50,5647/100⟩⟩ belowLeaf79) (by decide +kernel) (by decide +kernel)
  have part3 := Witness.ratioRows (9/2) ⟨⟨3/25,7/50⟩,⟨47/240,9/40⟩,⟨4941/100,5647/100⟩⟩
    (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨47/240,101/480⟩,⟨4941/100,5647/100⟩⟩ belowLeaf77) (part2) (by decide +kernel) (by decide +kernel)
  have part4 := Witness.ratioRows (9/2) ⟨⟨3/25,7/50⟩,⟨1/6,9/40⟩,⟨4941/100,5647/100⟩⟩
    (part1) (part3) (by decide +kernel) (by decide +kernel)
  have part5 := Witness.ratioRows (9/2) ⟨⟨3/25,7/50⟩,⟨9/40,23/96⟩,⟨4941/100,5647/100⟩⟩
    (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨9/40,223/960⟩,⟨4941/100,5647/100⟩⟩ belowLeaf80) (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨223/960,23/96⟩,⟨4941/100,5647/100⟩⟩ belowLeaf81) (by decide +kernel) (by decide +kernel)
  have part6 := Witness.ratioRows (9/2) ⟨⟨3/25,7/50⟩,⟨23/96,61/240⟩,⟨4941/100,2647/50⟩⟩
    (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨23/96,79/320⟩,⟨4941/100,2647/50⟩⟩ belowLeaf82) (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨79/320,61/240⟩,⟨4941/100,2647/50⟩⟩ belowLeaf83) (by decide +kernel) (by decide +kernel)
  have part7 := Witness.massRows (9/2) ⟨⟨3/25,7/50⟩,⟨23/96,61/240⟩,⟨4941/100,5647/100⟩⟩
    (part6) (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨23/96,61/240⟩,⟨2647/50,5647/100⟩⟩ belowLeaf84) (by decide +kernel) (by decide +kernel)
  have part8 := Witness.ratioRows (9/2) ⟨⟨3/25,7/50⟩,⟨9/40,61/240⟩,⟨4941/100,5647/100⟩⟩
    (part5) (part7) (by decide +kernel) (by decide +kernel)
  have part9 := Witness.ratioRows (9/2) ⟨⟨3/25,7/50⟩,⟨61/240,43/160⟩,⟨4941/100,2647/50⟩⟩
    (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨61/240,251/960⟩,⟨4941/100,2647/50⟩⟩ belowLeaf85) (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨251/960,43/160⟩,⟨4941/100,2647/50⟩⟩ belowLeaf86) (by decide +kernel) (by decide +kernel)
  have part10 := Witness.massRows (9/2) ⟨⟨3/25,7/50⟩,⟨61/240,43/160⟩,⟨4941/100,5647/100⟩⟩
    (part9) (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨61/240,43/160⟩,⟨2647/50,5647/100⟩⟩ belowLeaf87) (by decide +kernel) (by decide +kernel)
  have part11 := Witness.massRows (9/2) ⟨⟨3/25,7/50⟩,⟨43/160,17/60⟩,⟨4941/100,5647/100⟩⟩
    (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨43/160,17/60⟩,⟨4941/100,2647/50⟩⟩ belowLeaf88) (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨43/160,17/60⟩,⟨2647/50,5647/100⟩⟩ belowLeaf89) (by decide +kernel) (by decide +kernel)
  have part12 := Witness.ratioRows (9/2) ⟨⟨3/25,7/50⟩,⟨61/240,17/60⟩,⟨4941/100,5647/100⟩⟩
    (part10) (part11) (by decide +kernel) (by decide +kernel)
  have part13 := Witness.ratioRows (9/2) ⟨⟨3/25,7/50⟩,⟨9/40,17/60⟩,⟨4941/100,5647/100⟩⟩
    (part8) (part12) (by decide +kernel) (by decide +kernel)
  have part14 := Witness.ratioRows (9/2) ⟨⟨3/25,7/50⟩,⟨1/6,17/60⟩,⟨4941/100,5647/100⟩⟩
    (part4) (part13) (by decide +kernel) (by decide +kernel)
  have part15 := Witness.massRows (9/2) ⟨⟨3/25,7/50⟩,⟨17/60,5/16⟩,⟨4941/100,5647/100⟩⟩
    (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨17/60,5/16⟩,⟨4941/100,2647/50⟩⟩ belowLeaf90) (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨17/60,5/16⟩,⟨2647/50,5647/100⟩⟩ belowLeaf91) (by decide +kernel) (by decide +kernel)
  have part16 := Witness.ratioRows (9/2) ⟨⟨3/25,7/50⟩,⟨17/60,41/120⟩,⟨4941/100,5647/100⟩⟩
    (part15) (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨5/16,41/120⟩,⟨4941/100,5647/100⟩⟩ belowLeaf92) (by decide +kernel) (by decide +kernel)
  have part17 := Witness.ratioRows (9/2) ⟨⟨3/25,7/50⟩,⟨17/60,2/5⟩,⟨4941/100,5647/100⟩⟩
    (part16) (Witness.leaf (9/2) ⟨⟨3/25,7/50⟩,⟨41/120,2/5⟩,⟨4941/100,5647/100⟩⟩ belowLeaf93) (by decide +kernel) (by decide +kernel)
  have part18 := Witness.ratioRows (9/2) ⟨⟨3/25,7/50⟩,⟨1/6,2/5⟩,⟨4941/100,5647/100⟩⟩
    (part14) (part17) (by decide +kernel) (by decide +kernel)
  exact part18

theorem belowBox7 : Witness (7/2) ⟨⟨3/25,7/50⟩,⟨2/5,3/5⟩,⟨4941/100,5647/100⟩⟩ := by
  exact Witness.leaf (7/2) ⟨⟨3/25,7/50⟩,⟨2/5,3/5⟩,⟨4941/100,5647/100⟩⟩ belowLeaf94

theorem belowBox8 : Witness (9/2) ⟨⟨7/50,17/100⟩,⟨1/6,2/5⟩,⟨6661/100,7613/100⟩⟩ := by
  have part0 := Witness.ratioRows (9/2) ⟨⟨7/50,17/100⟩,⟨1/6,47/240⟩,⟨6661/100,7613/100⟩⟩
    (Witness.leaf (9/2) ⟨⟨7/50,17/100⟩,⟨1/6,29/160⟩,⟨6661/100,7613/100⟩⟩ belowLeaf95) (Witness.leaf (9/2) ⟨⟨7/50,17/100⟩,⟨29/160,47/240⟩,⟨6661/100,7613/100⟩⟩ belowLeaf96) (by decide +kernel) (by decide +kernel)
  have part1 := Witness.ratioRows (9/2) ⟨⟨7/50,17/100⟩,⟨47/240,9/40⟩,⟨6661/100,7613/100⟩⟩
    (Witness.leaf (9/2) ⟨⟨7/50,17/100⟩,⟨47/240,101/480⟩,⟨6661/100,7613/100⟩⟩ belowLeaf97) (Witness.leaf (9/2) ⟨⟨7/50,17/100⟩,⟨101/480,9/40⟩,⟨6661/100,7613/100⟩⟩ belowLeaf98) (by decide +kernel) (by decide +kernel)
  have part2 := Witness.ratioRows (9/2) ⟨⟨7/50,17/100⟩,⟨1/6,9/40⟩,⟨6661/100,7613/100⟩⟩
    (part0) (part1) (by decide +kernel) (by decide +kernel)
  have part3 := Witness.ratioRows (9/2) ⟨⟨7/50,17/100⟩,⟨9/40,61/240⟩,⟨6661/100,7613/100⟩⟩
    (Witness.leaf (9/2) ⟨⟨7/50,17/100⟩,⟨9/40,23/96⟩,⟨6661/100,7613/100⟩⟩ belowLeaf99) (Witness.leaf (9/2) ⟨⟨7/50,17/100⟩,⟨23/96,61/240⟩,⟨6661/100,7613/100⟩⟩ belowLeaf100) (by decide +kernel) (by decide +kernel)
  have part4 := Witness.ratioRows (9/2) ⟨⟨7/50,17/100⟩,⟨61/240,17/60⟩,⟨6661/100,7613/100⟩⟩
    (Witness.leaf (9/2) ⟨⟨7/50,17/100⟩,⟨61/240,43/160⟩,⟨6661/100,7613/100⟩⟩ belowLeaf101) (Witness.leaf (9/2) ⟨⟨7/50,17/100⟩,⟨43/160,17/60⟩,⟨6661/100,7613/100⟩⟩ belowLeaf102) (by decide +kernel) (by decide +kernel)
  have part5 := Witness.ratioRows (9/2) ⟨⟨7/50,17/100⟩,⟨9/40,17/60⟩,⟨6661/100,7613/100⟩⟩
    (part3) (part4) (by decide +kernel) (by decide +kernel)
  have part6 := Witness.ratioRows (9/2) ⟨⟨7/50,17/100⟩,⟨1/6,17/60⟩,⟨6661/100,7613/100⟩⟩
    (part2) (part5) (by decide +kernel) (by decide +kernel)
  have part7 := Witness.ratioRows (9/2) ⟨⟨7/50,17/100⟩,⟨1/6,2/5⟩,⟨6661/100,7613/100⟩⟩
    (part6) (Witness.leaf (9/2) ⟨⟨7/50,17/100⟩,⟨17/60,2/5⟩,⟨6661/100,7613/100⟩⟩ belowLeaf103) (by decide +kernel) (by decide +kernel)
  exact part7

theorem belowBox9 : Witness (7/2) ⟨⟨7/50,17/100⟩,⟨2/5,3/5⟩,⟨6661/100,7613/100⟩⟩ := by
  exact Witness.leaf (7/2) ⟨⟨7/50,17/100⟩,⟨2/5,3/5⟩,⟨6661/100,7613/100⟩⟩ belowLeaf104

theorem belowBox10 : Witness (9/2) ⟨⟨17/100,1/5⟩,⟨1/6,2/5⟩,⟨971/10,11097/100⟩⟩ := by
  have part0 := Witness.ratioRows (9/2) ⟨⟨17/100,1/5⟩,⟨1/6,9/40⟩,⟨971/10,11097/100⟩⟩
    (Witness.leaf (9/2) ⟨⟨17/100,1/5⟩,⟨1/6,47/240⟩,⟨971/10,11097/100⟩⟩ belowLeaf105) (Witness.leaf (9/2) ⟨⟨17/100,1/5⟩,⟨47/240,9/40⟩,⟨971/10,11097/100⟩⟩ belowLeaf106) (by decide +kernel) (by decide +kernel)
  have part1 := Witness.ratioRows (9/2) ⟨⟨17/100,1/5⟩,⟨9/40,17/60⟩,⟨971/10,11097/100⟩⟩
    (Witness.leaf (9/2) ⟨⟨17/100,1/5⟩,⟨9/40,61/240⟩,⟨971/10,11097/100⟩⟩ belowLeaf107) (Witness.leaf (9/2) ⟨⟨17/100,1/5⟩,⟨61/240,17/60⟩,⟨971/10,11097/100⟩⟩ belowLeaf108) (by decide +kernel) (by decide +kernel)
  have part2 := Witness.ratioRows (9/2) ⟨⟨17/100,1/5⟩,⟨1/6,17/60⟩,⟨971/10,11097/100⟩⟩
    (part0) (part1) (by decide +kernel) (by decide +kernel)
  have part3 := Witness.ratioRows (9/2) ⟨⟨17/100,1/5⟩,⟨1/6,2/5⟩,⟨971/10,11097/100⟩⟩
    (part2) (Witness.leaf (9/2) ⟨⟨17/100,1/5⟩,⟨17/60,2/5⟩,⟨971/10,11097/100⟩⟩ belowLeaf109) (by decide +kernel) (by decide +kernel)
  exact part3

theorem belowBox11 : Witness (7/2) ⟨⟨17/100,1/5⟩,⟨2/5,3/5⟩,⟨971/10,11097/100⟩⟩ := by
  exact Witness.leaf (7/2) ⟨⟨17/100,1/5⟩,⟨2/5,3/5⟩,⟨971/10,11097/100⟩⟩ belowLeaf110

theorem belowBox12 : Witness (11/2) ⟨⟨1/5,6/25⟩,⟨1/6,3/5⟩,⟨13193/100,7539/50⟩⟩ := by
  have part0 := Witness.ratioRows (11/2) ⟨⟨1/5,6/25⟩,⟨1/6,53/240⟩,⟨13193/100,7539/50⟩⟩
    (Witness.leaf (11/2) ⟨⟨1/5,6/25⟩,⟨1/6,31/160⟩,⟨13193/100,7539/50⟩⟩ belowLeaf111) (Witness.leaf (11/2) ⟨⟨1/5,6/25⟩,⟨31/160,53/240⟩,⟨13193/100,7539/50⟩⟩ belowLeaf112) (by decide +kernel) (by decide +kernel)
  have part1 := Witness.ratioRows (11/2) ⟨⟨1/5,6/25⟩,⟨1/6,11/40⟩,⟨13193/100,7539/50⟩⟩
    (part0) (Witness.leaf (11/2) ⟨⟨1/5,6/25⟩,⟨53/240,11/40⟩,⟨13193/100,7539/50⟩⟩ belowLeaf113) (by decide +kernel) (by decide +kernel)
  have part2 := Witness.ratioRows (11/2) ⟨⟨1/5,6/25⟩,⟨1/6,23/60⟩,⟨13193/100,7539/50⟩⟩
    (part1) (Witness.leaf (11/2) ⟨⟨1/5,6/25⟩,⟨11/40,23/60⟩,⟨13193/100,7539/50⟩⟩ belowLeaf114) (by decide +kernel) (by decide +kernel)
  have part3 := Witness.ratioRows (11/2) ⟨⟨1/5,6/25⟩,⟨1/6,3/5⟩,⟨13193/100,7539/50⟩⟩
    (part2) (Witness.leaf (11/2) ⟨⟨1/5,6/25⟩,⟨23/60,3/5⟩,⟨13193/100,7539/50⟩⟩ belowLeaf115) (by decide +kernel) (by decide +kernel)
  exact part3
end Borcea.InnerRatioGrid
