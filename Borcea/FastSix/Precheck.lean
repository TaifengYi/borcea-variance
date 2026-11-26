import Borcea.LowDegreeGeneralInputs
import Borcea.SixScalar.PackedTables
import Borcea.Degree6Ordinary.Table
import Borcea.FastSix.Geometry

namespace Borcea.LowDegreeCover.FastSix
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

private def trialLeaf : Hint → Cell → Bool := degreeChecks SixScalar.tables Degree6Ordinary.table

#eval do
  let mut count := 0
  for i in [:20600] do
    let e := bank.get i
    if !(trialLeaf ⟨e.hint⟩ e.region.val) then
      IO.println s!"bad scalar region {i}"
      count := count+1
  IO.println s!"failing scalar regions {count}"

private def tiles : Array (Tree × Region) := #[(tree0,region0),(tree1,region1),(tree2,region2),(tree3,region3),(tree4,region4),(tree5,region5),(tree6,region6),(tree7,region7),(tree8,region8),(tree9,region9),(tree10,region10),(tree11,region11),(tree12,region12),(tree13,region13),(tree14,region14),(tree15,region15),(tree16,region16),(tree17,region17),(tree18,region18),(tree19,region19),(tree20,region20),(tree21,region21),(tree22,region22),(tree23,region23),(tree24,region24),(tree25,region25),(tree26,region26),(tree27,region27),(tree28,region28),(tree29,region29),(tree30,region30),(tree31,region31),(tree32,region32),(tree33,region33),(tree34,region34),(tree35,region35),(tree36,region36),(tree37,region37),(tree38,region38),(tree39,region39),(tree40,region40),(tree41,region41),(tree42,region42),(tree43,region43),(tree44,region44),(tree45,region45),(tree46,region46),(tree47,region47),(tree48,region48),(tree49,region49),(tree50,region50),(tree51,region51),(tree52,region52),(tree53,region53),(tree54,region54),(tree55,region55),(tree56,region56),(tree57,region57),(tree58,region58),(tree59,region59),(tree60,region60),(tree61,region61),(tree62,region62),(tree63,region63),(tree64,region64),(tree65,region65),(tree66,region66),(tree67,region67),(tree68,region68),(tree69,region69),(tree70,region70),(tree71,region71),(tree72,region72),(tree73,region73),(tree74,region74),(tree75,region75),(tree76,region76),(tree77,region77),(tree78,region78),(tree79,region79),(tree80,region80),(tree81,region81),(tree82,region82),(tree83,region83),(tree84,region84),(tree85,region85),(tree86,region86),(tree87,region87),(tree88,region88),(tree89,region89),(tree90,region90),(tree91,region91),(tree92,region92),(tree93,region93),(tree94,region94),(tree95,region95),(tree96,region96),(tree97,region97),(tree98,region98),(tree99,region99),(tree100,region100),(tree101,region101),(tree102,region102),(tree103,region103),(tree104,region104),(tree105,region105),(tree106,region106),(tree107,region107),(tree108,region108),(tree109,region109),(tree110,region110),(tree111,region111),(tree112,region112),(tree113,region113),(tree114,region114),(tree115,region115),(tree116,region116),(tree117,region117),(tree118,region118),(tree119,region119),(tree120,region120),(tree121,region121),(tree122,region122),(tree123,region123),(tree124,region124),(tree125,region125),(tree126,region126),(tree127,region127),(tree128,region128),(tree129,region129),(tree130,region130),(tree131,region131),(tree132,region132),(tree133,region133),(tree134,region134),(tree135,region135),(tree136,region136),(tree137,region137),(tree138,region138),(tree139,region139),(tree140,region140),(tree141,region141),(tree142,region142),(tree143,region143),(tree144,region144),(tree145,region145),(tree146,region146),(tree147,region147),(tree148,region148),(tree149,region149),(tree150,region150),(tree151,region151),(tree152,region152),(tree153,region153),(tree154,region154),(tree155,region155),(tree156,region156),(tree157,region157),(tree158,region158),(tree159,region159),(tree160,region160),(tree161,region161),(tree162,region162),(tree163,region163),(tree164,region164),(tree165,region165),(tree166,region166),(tree167,region167),(tree168,region168),(tree169,region169),(tree170,region170),(tree171,region171),(tree172,region172),(tree173,region173),(tree174,region174),(tree175,region175),(tree176,region176),(tree177,region177),(tree178,region178),(tree179,region179),(tree180,region180),(tree181,region181),(tree182,region182),(tree183,region183),(tree184,region184),(tree185,region185),(tree186,region186),(tree187,region187),(tree188,region188),(tree189,region189),(tree190,region190),(tree191,region191),(tree192,region192),(tree193,region193),(tree194,region194),(tree195,region195),(tree196,region196),(tree197,region197),(tree198,region198),(tree199,region199),(tree200,region200),(tree201,region201),(tree202,region202),(tree203,region203),(tree204,region204),(tree205,region205),(tree206,region206),(tree207,region207),(tree208,region208),(tree209,region209),(tree210,region210),(tree211,region211),(tree212,region212),(tree213,region213),(tree214,region214),(tree215,region215),(tree216,region216),(tree217,region217),(tree218,region218),(tree219,region219),(tree220,region220)]

#eval do
  let mut count := 0
  let mut i := 0
  for (t,b) in tiles do
    if !check (fun j => (bank.get j).region) t b then
      IO.println s!"bad subdivision tile {i}"
      count := count+1
    i := i+1
  IO.println s!"failing subdivision tiles {count}"

end Borcea.LowDegreeCover.FastSix
