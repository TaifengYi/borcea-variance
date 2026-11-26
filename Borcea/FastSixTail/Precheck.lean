import Borcea.LowDegreeGeneralInputs
import Borcea.SixScalar.PackedTables
import Borcea.Degree6Ordinary.Table
import Borcea.FastSixTail.Geometry

namespace Borcea.LowDegreeCover.FastSixTail
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

private def trialLeaf : Hint → Cell → Bool := degreeChecks SixScalar.tables Degree6Ordinary.table

#eval do
  let mut count := 0
  for i in [:7276] do
    let e := bank.get i
    if !(trialLeaf ⟨e.hint⟩ e.region.val) then
      IO.println s!"bad scalar region {i}"
      count := count+1
  IO.println s!"failing scalar regions {count}"

private def tiles : Array (Tree × Region) := #[(tree114,region114),(tree115,region115),(tree116,region116),(tree117,region117),(tree118,region118),(tree119,region119),(tree120,region120),(tree121,region121),(tree122,region122),(tree123,region123),(tree124,region124),(tree125,region125),(tree126,region126),(tree127,region127),(tree128,region128),(tree129,region129),(tree130,region130),(tree131,region131),(tree132,region132),(tree133,region133),(tree134,region134),(tree135,region135),(tree136,region136),(tree137,region137),(tree138,region138),(tree139,region139),(tree140,region140),(tree141,region141),(tree142,region142),(tree143,region143),(tree144,region144),(tree145,region145),(tree146,region146),(tree147,region147),(tree148,region148),(tree149,region149),(tree150,region150),(tree151,region151),(tree152,region152),(tree153,region153),(tree154,region154),(tree155,region155),(tree156,region156),(tree157,region157),(tree158,region158),(tree159,region159),(tree160,region160),(tree161,region161),(tree162,region162),(tree163,region163),(tree164,region164),(tree165,region165),(tree166,region166),(tree167,region167),(tree168,region168),(tree169,region169),(tree170,region170),(tree171,region171),(tree172,region172),(tree173,region173),(tree174,region174),(tree175,region175),(tree176,region176),(tree177,region177),(tree178,region178),(tree179,region179),(tree180,region180),(tree181,region181),(tree182,region182),(tree183,region183),(tree184,region184),(tree185,region185),(tree186,region186),(tree187,region187),(tree188,region188),(tree189,region189),(tree190,region190),(tree191,region191),(tree192,region192),(tree193,region193),(tree194,region194),(tree195,region195),(tree196,region196),(tree197,region197),(tree198,region198),(tree199,region199),(tree200,region200),(tree201,region201),(tree202,region202),(tree203,region203),(tree204,region204),(tree205,region205),(tree206,region206),(tree207,region207),(tree208,region208),(tree209,region209),(tree210,region210),(tree211,region211),(tree212,region212),(tree213,region213),(tree214,region214),(tree215,region215),(tree216,region216),(tree217,region217),(tree218,region218),(tree219,region219),(tree220,region220)]

#eval do
  let mut count := 0
  let mut i := 0
  for (t,b) in tiles do
    if !check (fun j => (bank.get j).region) t b then
      IO.println s!"bad subdivision tile {i}"
      count := count+1
    i := i+1
  IO.println s!"failing subdivision tiles {count}"

end Borcea.LowDegreeCover.FastSixTail
