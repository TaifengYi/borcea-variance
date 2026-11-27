import Borcea.EndpointInnerRatioJoin
import Borcea.EndpointInnerRatioLeaf0
import Borcea.EndpointInnerRatioLeaves0
import Borcea.EndpointInnerRatioLeaves1
import Borcea.EndpointInnerRatioLeaves2
import Borcea.EndpointInnerRatioLeaves3
import Borcea.EndpointInnerRatioLeaves4
import Borcea.EndpointInnerRatioLeaves5
import Borcea.EndpointInnerRatioLeaves6

namespace Borcea.InnerRatioGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem box0 : ∃ c : Cover, c.check (9/2) ⟨⟨1/10,21/200⟩,⟨1/6,2/5⟩,⟨791/20,1323/20⟩⟩ = true := by
  have part0 := Witness.ratioRows (9/2) ⟨⟨1/10,21/200⟩,⟨1/6,29/160⟩,⟨791/20,343/8⟩⟩
    (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨1/6,167/960⟩,⟨791/20,343/8⟩⟩ checkLeaf000) (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨167/960,29/160⟩,⟨791/20,343/8⟩⟩ checkLeaf001) (by decide +kernel) (by decide +kernel)
  have part1 := Witness.massRows (9/2) ⟨⟨1/10,21/200⟩,⟨1/6,29/160⟩,⟨791/20,231/5⟩⟩
    (part0) (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨1/6,29/160⟩,⟨343/8,231/5⟩⟩ checkLeaf002) (by decide +kernel) (by decide +kernel)
  have part2 := Witness.massRows (9/2) ⟨⟨1/10,21/200⟩,⟨29/160,47/240⟩,⟨791/20,231/5⟩⟩
    (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨29/160,47/240⟩,⟨791/20,343/8⟩⟩ checkLeaf003) (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨29/160,47/240⟩,⟨343/8,231/5⟩⟩ checkLeaf004) (by decide +kernel) (by decide +kernel)
  have part3 := Witness.ratioRows (9/2) ⟨⟨1/10,21/200⟩,⟨1/6,47/240⟩,⟨791/20,231/5⟩⟩
    (part1) (part2) (by decide +kernel) (by decide +kernel)
  have part4 := Witness.massRows (9/2) ⟨⟨1/10,21/200⟩,⟨47/240,101/480⟩,⟨791/20,231/5⟩⟩
    (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨47/240,101/480⟩,⟨791/20,343/8⟩⟩ checkLeaf005) (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨47/240,101/480⟩,⟨343/8,231/5⟩⟩ checkLeaf006) (by decide +kernel) (by decide +kernel)
  have part5 := Witness.massRows (9/2) ⟨⟨1/10,21/200⟩,⟨101/480,9/40⟩,⟨791/20,231/5⟩⟩
    (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨101/480,9/40⟩,⟨791/20,343/8⟩⟩ checkLeaf007) (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨101/480,9/40⟩,⟨343/8,231/5⟩⟩ checkLeaf008) (by decide +kernel) (by decide +kernel)
  have part6 := Witness.ratioRows (9/2) ⟨⟨1/10,21/200⟩,⟨47/240,9/40⟩,⟨791/20,231/5⟩⟩
    (part4) (part5) (by decide +kernel) (by decide +kernel)
  have part7 := Witness.ratioRows (9/2) ⟨⟨1/10,21/200⟩,⟨1/6,9/40⟩,⟨791/20,231/5⟩⟩
    (part3) (part6) (by decide +kernel) (by decide +kernel)
  have part8 := Witness.ratioRows (9/2) ⟨⟨1/10,21/200⟩,⟨9/40,23/96⟩,⟨791/20,343/8⟩⟩
    (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨9/40,223/960⟩,⟨791/20,343/8⟩⟩ checkLeaf009) (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨223/960,23/96⟩,⟨791/20,343/8⟩⟩ checkLeaf010) (by decide +kernel) (by decide +kernel)
  have part9 := Witness.massRows (9/2) ⟨⟨1/10,21/200⟩,⟨9/40,23/96⟩,⟨791/20,231/5⟩⟩
    (part8) (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨9/40,23/96⟩,⟨343/8,231/5⟩⟩ checkLeaf011) (by decide +kernel) (by decide +kernel)
  have part10 := Witness.ratioRows (9/2) ⟨⟨1/10,21/200⟩,⟨23/96,61/240⟩,⟨791/20,343/8⟩⟩
    (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨23/96,79/320⟩,⟨791/20,343/8⟩⟩ checkLeaf012) (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨79/320,61/240⟩,⟨791/20,343/8⟩⟩ checkLeaf013) (by decide +kernel) (by decide +kernel)
  have part11 := Witness.massRows (9/2) ⟨⟨1/10,21/200⟩,⟨23/96,61/240⟩,⟨791/20,231/5⟩⟩
    (part10) (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨23/96,61/240⟩,⟨343/8,231/5⟩⟩ checkLeaf014) (by decide +kernel) (by decide +kernel)
  have part12 := Witness.ratioRows (9/2) ⟨⟨1/10,21/200⟩,⟨9/40,61/240⟩,⟨791/20,231/5⟩⟩
    (part9) (part11) (by decide +kernel) (by decide +kernel)
  have part13 := Witness.ratioRows (9/2) ⟨⟨1/10,21/200⟩,⟨61/240,43/160⟩,⟨791/20,343/8⟩⟩
    (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨61/240,251/960⟩,⟨791/20,343/8⟩⟩ checkLeaf015) (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨251/960,43/160⟩,⟨791/20,343/8⟩⟩ checkLeaf016) (by decide +kernel) (by decide +kernel)
  have part14 := Witness.massRows (9/2) ⟨⟨1/10,21/200⟩,⟨61/240,43/160⟩,⟨791/20,231/5⟩⟩
    (part13) (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨61/240,43/160⟩,⟨343/8,231/5⟩⟩ checkLeaf017) (by decide +kernel) (by decide +kernel)
  have part15 := Witness.ratioRows (9/2) ⟨⟨1/10,21/200⟩,⟨43/160,17/60⟩,⟨791/20,343/8⟩⟩
    (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨43/160,53/192⟩,⟨791/20,343/8⟩⟩ checkLeaf018) (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨53/192,17/60⟩,⟨791/20,343/8⟩⟩ checkLeaf019) (by decide +kernel) (by decide +kernel)
  have part16 := Witness.massRows (9/2) ⟨⟨1/10,21/200⟩,⟨43/160,17/60⟩,⟨791/20,231/5⟩⟩
    (part15) (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨43/160,17/60⟩,⟨343/8,231/5⟩⟩ checkLeaf020) (by decide +kernel) (by decide +kernel)
  have part17 := Witness.ratioRows (9/2) ⟨⟨1/10,21/200⟩,⟨61/240,17/60⟩,⟨791/20,231/5⟩⟩
    (part14) (part16) (by decide +kernel) (by decide +kernel)
  have part18 := Witness.ratioRows (9/2) ⟨⟨1/10,21/200⟩,⟨9/40,17/60⟩,⟨791/20,231/5⟩⟩
    (part12) (part17) (by decide +kernel) (by decide +kernel)
  have part19 := Witness.ratioRows (9/2) ⟨⟨1/10,21/200⟩,⟨1/6,17/60⟩,⟨791/20,231/5⟩⟩
    (part7) (part18) (by decide +kernel) (by decide +kernel)
  have part20 := Witness.massRows (9/2) ⟨⟨1/10,21/200⟩,⟨17/60,5/16⟩,⟨791/20,343/8⟩⟩
    (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨17/60,5/16⟩,⟨791/20,3297/80⟩⟩ checkLeaf021) (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨17/60,5/16⟩,⟨3297/80,343/8⟩⟩ checkLeaf022) (by decide +kernel) (by decide +kernel)
  have part21 := Witness.ratioRows (9/2) ⟨⟨1/10,21/200⟩,⟨17/60,41/120⟩,⟨791/20,343/8⟩⟩
    (part20) (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨5/16,41/120⟩,⟨791/20,343/8⟩⟩ checkLeaf023) (by decide +kernel) (by decide +kernel)
  have part22 := Witness.ratioRows (9/2) ⟨⟨1/10,21/200⟩,⟨17/60,2/5⟩,⟨791/20,343/8⟩⟩
    (part21) (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨41/120,2/5⟩,⟨791/20,343/8⟩⟩ checkLeaf024) (by decide +kernel) (by decide +kernel)
  have part23 := Witness.massRows (9/2) ⟨⟨1/10,21/200⟩,⟨17/60,2/5⟩,⟨791/20,231/5⟩⟩
    (part22) (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨17/60,2/5⟩,⟨343/8,231/5⟩⟩ checkLeaf025) (by decide +kernel) (by decide +kernel)
  have part24 := Witness.ratioRows (9/2) ⟨⟨1/10,21/200⟩,⟨1/6,2/5⟩,⟨791/20,231/5⟩⟩
    (part19) (part23) (by decide +kernel) (by decide +kernel)
  have part25 := Witness.ratioRows (9/2) ⟨⟨1/10,21/200⟩,⟨1/6,47/240⟩,⟨231/5,1057/20⟩⟩
    (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨1/6,29/160⟩,⟨231/5,1057/20⟩⟩ checkLeaf026) (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨29/160,47/240⟩,⟨231/5,1057/20⟩⟩ checkLeaf027) (by decide +kernel) (by decide +kernel)
  have part26 := Witness.ratioRows (9/2) ⟨⟨1/10,21/200⟩,⟨47/240,9/40⟩,⟨231/5,1057/20⟩⟩
    (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨47/240,101/480⟩,⟨231/5,1057/20⟩⟩ checkLeaf028) (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨101/480,9/40⟩,⟨231/5,1057/20⟩⟩ checkLeaf029) (by decide +kernel) (by decide +kernel)
  have part27 := Witness.ratioRows (9/2) ⟨⟨1/10,21/200⟩,⟨1/6,9/40⟩,⟨231/5,1057/20⟩⟩
    (part25) (part26) (by decide +kernel) (by decide +kernel)
  have part28 := Witness.ratioRows (9/2) ⟨⟨1/10,21/200⟩,⟨9/40,61/240⟩,⟨231/5,1057/20⟩⟩
    (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨9/40,23/96⟩,⟨231/5,1057/20⟩⟩ checkLeaf030) (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨23/96,61/240⟩,⟨231/5,1057/20⟩⟩ checkLeaf031) (by decide +kernel) (by decide +kernel)
  have part29 := Witness.ratioRows (9/2) ⟨⟨1/10,21/200⟩,⟨61/240,17/60⟩,⟨231/5,1057/20⟩⟩
    (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨61/240,43/160⟩,⟨231/5,1057/20⟩⟩ checkLeaf032) (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨43/160,17/60⟩,⟨231/5,1057/20⟩⟩ checkLeaf033) (by decide +kernel) (by decide +kernel)
  have part30 := Witness.ratioRows (9/2) ⟨⟨1/10,21/200⟩,⟨9/40,17/60⟩,⟨231/5,1057/20⟩⟩
    (part28) (part29) (by decide +kernel) (by decide +kernel)
  have part31 := Witness.ratioRows (9/2) ⟨⟨1/10,21/200⟩,⟨1/6,17/60⟩,⟨231/5,1057/20⟩⟩
    (part27) (part30) (by decide +kernel) (by decide +kernel)
  have part32 := Witness.ratioRows (9/2) ⟨⟨1/10,21/200⟩,⟨1/6,2/5⟩,⟨231/5,1057/20⟩⟩
    (part31) (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨17/60,2/5⟩,⟨231/5,1057/20⟩⟩ checkLeaf034) (by decide +kernel) (by decide +kernel)
  have part33 := Witness.massRows (9/2) ⟨⟨1/10,21/200⟩,⟨1/6,2/5⟩,⟨791/20,1057/20⟩⟩
    (part24) (part32) (by decide +kernel) (by decide +kernel)
  have part34 := Witness.massRows (9/2) ⟨⟨1/10,21/200⟩,⟨1/6,47/240⟩,⟨1057/20,1323/20⟩⟩
    (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨1/6,47/240⟩,⟨1057/20,119/2⟩⟩ checkLeaf035) (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨1/6,47/240⟩,⟨119/2,1323/20⟩⟩ checkLeaf036) (by decide +kernel) (by decide +kernel)
  have part35 := Witness.ratioRows (9/2) ⟨⟨1/10,21/200⟩,⟨1/6,9/40⟩,⟨1057/20,1323/20⟩⟩
    (part34) (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨47/240,9/40⟩,⟨1057/20,1323/20⟩⟩ checkLeaf037) (by decide +kernel) (by decide +kernel)
  have part36 := Witness.ratioRows (9/2) ⟨⟨1/10,21/200⟩,⟨61/240,17/60⟩,⟨1057/20,1323/20⟩⟩
    (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨61/240,43/160⟩,⟨1057/20,1323/20⟩⟩ checkLeaf039) (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨43/160,17/60⟩,⟨1057/20,1323/20⟩⟩ checkLeaf040) (by decide +kernel) (by decide +kernel)
  have part37 := Witness.ratioRows (9/2) ⟨⟨1/10,21/200⟩,⟨9/40,17/60⟩,⟨1057/20,1323/20⟩⟩
    (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨9/40,61/240⟩,⟨1057/20,1323/20⟩⟩ checkLeaf038) (part36) (by decide +kernel) (by decide +kernel)
  have part38 := Witness.ratioRows (9/2) ⟨⟨1/10,21/200⟩,⟨1/6,17/60⟩,⟨1057/20,1323/20⟩⟩
    (part35) (part37) (by decide +kernel) (by decide +kernel)
  have part39 := Witness.ratioRows (9/2) ⟨⟨1/10,21/200⟩,⟨1/6,2/5⟩,⟨1057/20,1323/20⟩⟩
    (part38) (Witness.leaf (9/2) ⟨⟨1/10,21/200⟩,⟨17/60,2/5⟩,⟨1057/20,1323/20⟩⟩ checkLeaf041) (by decide +kernel) (by decide +kernel)
  have part40 := Witness.massRows (9/2) ⟨⟨1/10,21/200⟩,⟨1/6,2/5⟩,⟨791/20,1323/20⟩⟩
    (part33) (part39) (by decide +kernel) (by decide +kernel)
  exact part40

theorem box1 : ∃ c : Cover, c.check (7/2) ⟨⟨1/10,21/200⟩,⟨2/5,3/5⟩,⟨791/20,1323/20⟩⟩ = true := by
  have part0 := Witness.massRows (7/2) ⟨⟨1/10,21/200⟩,⟨2/5,3/5⟩,⟨791/20,1323/20⟩⟩
    (Witness.leaf (7/2) ⟨⟨1/10,21/200⟩,⟨2/5,3/5⟩,⟨791/20,1057/20⟩⟩ checkLeaf042) (Witness.leaf (7/2) ⟨⟨1/10,21/200⟩,⟨2/5,3/5⟩,⟨1057/20,1323/20⟩⟩ checkLeaf043) (by decide +kernel) (by decide +kernel)
  exact part0

end Borcea.InnerRatioGrid
