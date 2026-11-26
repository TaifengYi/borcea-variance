import Borcea.SmallTwentyThree.Tile0000
import Borcea.SmallTwentyThree.Tile0001
import Borcea.SmallTwentyThree.Tile0002
import Borcea.SmallTwentyThree.Tile0003
import Borcea.SmallTwentyThree.Tile0004
import Borcea.SmallTwentyThree.Tile0005
import Borcea.SmallTwentyThree.Tile0006
import Borcea.SmallTwentyThree.Tile0007
import Borcea.SmallTwentyThree.Tile0008
import Borcea.SmallTwentyThree.Tile0009
import Borcea.SmallTwentyThree.Tile0010
import Borcea.SmallTwentyThree.Tile0011
import Borcea.SmallTwentyThree.Tile0012
import Borcea.SmallTwentyThree.Tile0013
import Borcea.SmallTwentyThree.Tile0014
import Borcea.SmallTwentyThree.Tile0015
import Borcea.SmallTwentyThree.Tile0016
import Borcea.SmallTwentyThree.Tile0017
import Borcea.SmallTwentyThree.Tile0018
import Borcea.SmallTwentyThree.Tile0019
import Borcea.SmallTwentyThree.Tile0020
import Borcea.SmallTwentyThree.Tile0021
import Borcea.SmallTwentyThree.Tile0022
import Borcea.SmallTwentyThree.Tile0023
import Borcea.SmallTwentyThree.Tile0024
import Borcea.SmallTwentyThree.Tile0025
import Borcea.SmallTwentyThree.Tile0026
import Borcea.SmallTwentyThree.Tile0027
import Borcea.SmallTwentyThree.Tile0028
import Borcea.SmallTwentyThree.Tile0029
import Borcea.SmallTwentyThree.Tile0030
import Borcea.SmallTwentyThree.Tile0031
import Borcea.SmallTwentyThree.Tile0032
import Borcea.SmallTwentyThree.Tile0033
import Borcea.SmallTwentyThree.Tile0034
import Borcea.SmallTwentyThree.Tile0035
import Borcea.SmallTwentyThree.Tile0036
import Borcea.SmallTwentyThree.Tile0037
import Borcea.SmallTwentyThree.Tile0038
import Borcea.SmallTwentyThree.Tile0039
import Borcea.SmallTwentyThree.Tile0040
import Borcea.SmallTwentyThree.Tile0041
import Borcea.SmallTwentyThree.Tile0042
import Borcea.SmallTwentyThree.Tile0043
import Borcea.SmallTwentyThree.Tile0044
import Borcea.SmallTwentyThree.Tile0045
import Borcea.SmallTwentyThree.Tile0046
import Borcea.SmallTwentyThree.Tile0047
import Borcea.SmallTwentyThree.Tile0048
import Borcea.SmallTwentyThree.Tile0049
import Borcea.SmallTwentyThree.Tile0050
import Borcea.SmallTwentyThree.Tile0051
import Borcea.SmallTwentyThree.Tile0052
import Borcea.SmallTwentyThree.Tile0053
import Borcea.SmallTwentyThree.Tile0054
import Borcea.SmallTwentyThree.Tile0055
import Borcea.SmallTwentyThree.Tile0056
import Borcea.SmallTwentyThree.Tile0057
import Borcea.SmallTwentyThree.Tile0058
import Borcea.SmallTwentyThree.Tile0059
import Borcea.SmallTwentyThree.Tile0060
import Borcea.SmallTwentyThree.Tile0061
import Borcea.SmallTwentyThree.Tile0062
import Borcea.SmallTwentyThree.Tile0063
import Borcea.SmallTwentyThree.Tile0064
import Borcea.SmallTwentyThree.Tile0065
import Borcea.SmallTwentyThree.Tile0066
import Borcea.SmallTwentyThree.Tile0067
import Borcea.SmallTwentyThree.Tile0068
import Borcea.SmallTwentyThree.Tile0069
import Borcea.SmallTwentyThree.Tile0070
import Borcea.SmallTwentyThree.Tile0071
import Borcea.SmallTwentyThree.Tile0072
import Borcea.SmallTwentyThree.Tile0073
import Borcea.SmallTwentyThree.Tile0074
import Borcea.SmallTwentyThree.Tile0075
import Borcea.SmallTwentyThree.Tile0076
import Borcea.SmallTwentyThree.Tile0077
import Borcea.SmallTwentyThree.Tile0078
import Borcea.SmallTwentyThree.Tile0079
import Borcea.SmallTwentyThree.Tile0080
import Borcea.SmallTwentyThree.Tile0081
import Borcea.SmallTwentyThree.Tile0082

namespace Borcea.LowDegreeCover.SmallTwentyThree

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private theorem join0 : SmallCovered 22 ⟨⟨(5/16),(5/8)⟩,⟨(1/4),(1/2)⟩,⟨(3/4),1⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .s tile4 tile5 (by decide +kernel) (by decide +kernel)
private theorem join1 : SmallCovered 22 ⟨⟨(5/16),(5/8)⟩,⟨(1/4),(1/2)⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .m join0 tile6 (by decide +kernel) (by decide +kernel)
private theorem join2 : SmallCovered 22 ⟨⟨0,(5/8)⟩,⟨(1/4),(1/2)⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .a tile3 join1 (by decide +kernel) (by decide +kernel)
private theorem join3 : SmallCovered 22 ⟨⟨0,(5/8)⟩,⟨0,(1/2)⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .r tile2 join2 (by decide +kernel) (by decide +kernel)
private theorem join4 : SmallCovered 22 ⟨⟨0,(5/8)⟩,⟨0,(1/2)⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .s tile1 join3 (by decide +kernel) (by decide +kernel)
private theorem join5 : SmallCovered 22 ⟨⟨(5/8),(5/4)⟩,⟨0,(1/4)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .a tile7 tile8 (by decide +kernel) (by decide +kernel)
private theorem join6 : SmallCovered 22 ⟨⟨(5/8),(15/16)⟩,⟨(1/4),(1/2)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .r tile10 tile11 (by decide +kernel) (by decide +kernel)
private theorem join7 : SmallCovered 22 ⟨⟨(5/8),(15/16)⟩,⟨(1/4),(1/2)⟩,⟨(1/2),(3/4)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .s tile9 join6 (by decide +kernel) (by decide +kernel)
private theorem join8 : SmallCovered 22 ⟨⟨(5/8),(15/16)⟩,⟨(1/4),(1/2)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .m join7 tile12 (by decide +kernel) (by decide +kernel)
private theorem join9 : SmallCovered 22 ⟨⟨(15/16),(5/4)⟩,⟨(1/4),(1/2)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .r tile13 tile14 (by decide +kernel) (by decide +kernel)
private theorem join10 : SmallCovered 22 ⟨⟨(15/16),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/4)⟩⟩ := SmallCovered.checkedJoin _ .s tile16 tile17 (by decide +kernel) (by decide +kernel)
private theorem join11 : SmallCovered 22 ⟨⟨(15/16),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .m join10 tile18 (by decide +kernel) (by decide +kernel)
private theorem join12 : SmallCovered 22 ⟨⟨(35/32),(5/4)⟩,⟨(3/8),(1/2)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/4)⟩⟩ := SmallCovered.checkedJoin _ .s tile19 tile20 (by decide +kernel) (by decide +kernel)
private theorem join13 : SmallCovered 22 ⟨⟨(35/32),(5/4)⟩,⟨(3/8),(1/2)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .m join12 tile21 (by decide +kernel) (by decide +kernel)
private theorem join14 : SmallCovered 22 ⟨⟨(15/16),(5/4)⟩,⟨(3/8),(1/2)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .a join11 join13 (by decide +kernel) (by decide +kernel)
private theorem join15 : SmallCovered 22 ⟨⟨(15/16),(5/4)⟩,⟨(1/4),(1/2)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .r tile15 join14 (by decide +kernel) (by decide +kernel)
private theorem join16 : SmallCovered 22 ⟨⟨(15/16),(5/4)⟩,⟨(1/4),(1/2)⟩,⟨(1/2),(3/4)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .s join9 join15 (by decide +kernel) (by decide +kernel)
private theorem join17 : SmallCovered 22 ⟨⟨(15/16),(5/4)⟩,⟨(1/4),(1/2)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .m join16 tile22 (by decide +kernel) (by decide +kernel)
private theorem join18 : SmallCovered 22 ⟨⟨(5/8),(5/4)⟩,⟨(1/4),(1/2)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .a join8 join17 (by decide +kernel) (by decide +kernel)
private theorem join19 : SmallCovered 22 ⟨⟨(5/8),(5/4)⟩,⟨0,(1/2)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .r join5 join18 (by decide +kernel) (by decide +kernel)
private theorem join20 : SmallCovered 22 ⟨⟨(25/32),(15/16)⟩,⟨(3/8),(1/2)⟩,⟨(3/4),(7/8)⟩,⟨0,(1/4)⟩⟩ := SmallCovered.checkedJoin _ .s tile26 tile27 (by decide +kernel) (by decide +kernel)
private theorem join21 : SmallCovered 22 ⟨⟨(25/32),(15/16)⟩,⟨(3/8),(1/2)⟩,⟨(3/4),(7/8)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .m join20 tile28 (by decide +kernel) (by decide +kernel)
private theorem join22 : SmallCovered 22 ⟨⟨(5/8),(15/16)⟩,⟨(3/8),(1/2)⟩,⟨(3/4),(7/8)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .a tile25 join21 (by decide +kernel) (by decide +kernel)
private theorem join23 : SmallCovered 22 ⟨⟨(5/8),(15/16)⟩,⟨(1/4),(1/2)⟩,⟨(3/4),(7/8)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .r tile24 join22 (by decide +kernel) (by decide +kernel)
private theorem join24 : SmallCovered 22 ⟨⟨(5/8),(15/16)⟩,⟨(1/4),(1/2)⟩,⟨(3/4),1⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .s join23 tile29 (by decide +kernel) (by decide +kernel)
private theorem join25 : SmallCovered 22 ⟨⟨(5/8),(15/16)⟩,⟨(1/4),(1/2)⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .m join24 tile30 (by decide +kernel) (by decide +kernel)
private theorem join26 : SmallCovered 22 ⟨⟨(5/8),(5/4)⟩,⟨(1/4),(1/2)⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .a join25 tile31 (by decide +kernel) (by decide +kernel)
private theorem join27 : SmallCovered 22 ⟨⟨(5/8),(5/4)⟩,⟨0,(1/2)⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .r tile23 join26 (by decide +kernel) (by decide +kernel)
private theorem join28 : SmallCovered 22 ⟨⟨(5/8),(5/4)⟩,⟨0,(1/2)⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .s join19 join27 (by decide +kernel) (by decide +kernel)
private theorem join29 : SmallCovered 22 ⟨⟨0,(5/4)⟩,⟨0,(1/2)⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .a join4 join28 (by decide +kernel) (by decide +kernel)
private theorem join30 : SmallCovered 22 ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(5/8)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .a tile35 tile36 (by decide +kernel) (by decide +kernel)
private theorem join31 : SmallCovered 22 ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .r join30 tile37 (by decide +kernel) (by decide +kernel)
private theorem join32 : SmallCovered 22 ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .s tile34 join31 (by decide +kernel) (by decide +kernel)
private theorem join33 : SmallCovered 22 ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .m join32 tile38 (by decide +kernel) (by decide +kernel)
private theorem join34 : SmallCovered 22 ⟨⟨(5/8),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .a tile33 join33 (by decide +kernel) (by decide +kernel)
private theorem join35 : SmallCovered 22 ⟨⟨(5/8),(5/4)⟩,⟨(1/2),1⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .r join34 tile39 (by decide +kernel) (by decide +kernel)
private theorem join36 : SmallCovered 22 ⟨⟨(5/8),(5/4)⟩,⟨(1/2),1⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .s join35 tile40 (by decide +kernel) (by decide +kernel)
private theorem join37 : SmallCovered 22 ⟨⟨0,(5/4)⟩,⟨(1/2),1⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .a tile32 join36 (by decide +kernel) (by decide +kernel)
private theorem join38 : SmallCovered 22 ⟨⟨0,(5/4)⟩,⟨0,1⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .r join29 join37 (by decide +kernel) (by decide +kernel)
private theorem join39 : SmallCovered 22 ⟨⟨0,(5/4)⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .s tile0 join38 (by decide +kernel) (by decide +kernel)
private theorem join40 : SmallCovered 22 ⟨⟨(5/4),(25/16)⟩,⟨(1/4),(1/2)⟩,⟨(3/8),(1/2)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .r tile44 tile45 (by decide +kernel) (by decide +kernel)
private theorem join41 : SmallCovered 22 ⟨⟨(5/4),(25/16)⟩,⟨(1/4),(1/2)⟩,⟨(1/4),(1/2)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .s tile43 join40 (by decide +kernel) (by decide +kernel)
private theorem join42 : SmallCovered 22 ⟨⟨(5/4),(25/16)⟩,⟨(1/4),(1/2)⟩,⟨(1/4),(1/2)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .m join41 tile46 (by decide +kernel) (by decide +kernel)
private theorem join43 : SmallCovered 22 ⟨⟨(25/16),(15/8)⟩,⟨(3/8),(1/2)⟩,⟨(3/8),(1/2)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .a tile49 tile50 (by decide +kernel) (by decide +kernel)
private theorem join44 : SmallCovered 22 ⟨⟨(25/16),(15/8)⟩,⟨(1/4),(1/2)⟩,⟨(3/8),(1/2)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .r tile48 join43 (by decide +kernel) (by decide +kernel)
private theorem join45 : SmallCovered 22 ⟨⟨(25/16),(15/8)⟩,⟨(1/4),(1/2)⟩,⟨(1/4),(1/2)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .s tile47 join44 (by decide +kernel) (by decide +kernel)
private theorem join46 : SmallCovered 22 ⟨⟨(25/16),(15/8)⟩,⟨(1/4),(1/2)⟩,⟨(1/4),(1/2)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .m join45 tile51 (by decide +kernel) (by decide +kernel)
private theorem join47 : SmallCovered 22 ⟨⟨(5/4),(15/8)⟩,⟨(1/4),(1/2)⟩,⟨(1/4),(1/2)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .a join42 join46 (by decide +kernel) (by decide +kernel)
private theorem join48 : SmallCovered 22 ⟨⟨(5/4),(15/8)⟩,⟨0,(1/2)⟩,⟨(1/4),(1/2)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .r tile42 join47 (by decide +kernel) (by decide +kernel)
private theorem join49 : SmallCovered 22 ⟨⟨(5/4),(15/8)⟩,⟨0,(1/2)⟩,⟨0,(1/2)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .s tile41 join48 (by decide +kernel) (by decide +kernel)
private theorem join50 : SmallCovered 22 ⟨⟨(15/8),(35/16)⟩,⟨(1/4),(1/2)⟩,⟨(3/8),(1/2)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .r tile55 tile56 (by decide +kernel) (by decide +kernel)
private theorem join51 : SmallCovered 22 ⟨⟨(15/8),(35/16)⟩,⟨(1/4),(1/2)⟩,⟨(1/4),(1/2)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .s tile54 join50 (by decide +kernel) (by decide +kernel)
private theorem join52 : SmallCovered 22 ⟨⟨(15/8),(35/16)⟩,⟨(1/4),(1/2)⟩,⟨(1/4),(1/2)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .m join51 tile57 (by decide +kernel) (by decide +kernel)
private theorem join53 : SmallCovered 22 ⟨⟨(15/8),(5/2)⟩,⟨(1/4),(1/2)⟩,⟨(1/4),(1/2)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .a join52 tile58 (by decide +kernel) (by decide +kernel)
private theorem join54 : SmallCovered 22 ⟨⟨(15/8),(5/2)⟩,⟨0,(1/2)⟩,⟨(1/4),(1/2)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .r tile53 join53 (by decide +kernel) (by decide +kernel)
private theorem join55 : SmallCovered 22 ⟨⟨(15/8),(5/2)⟩,⟨0,(1/2)⟩,⟨0,(1/2)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .s tile52 join54 (by decide +kernel) (by decide +kernel)
private theorem join56 : SmallCovered 22 ⟨⟨(5/4),(5/2)⟩,⟨0,(1/2)⟩,⟨0,(1/2)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .a join49 join55 (by decide +kernel) (by decide +kernel)
private theorem join57 : SmallCovered 22 ⟨⟨(5/4),(5/2)⟩,⟨0,1⟩,⟨0,(1/2)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .r join56 tile59 (by decide +kernel) (by decide +kernel)
private theorem join58 : SmallCovered 22 ⟨⟨(5/4),(45/32)⟩,⟨(3/8),(1/2)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/4)⟩⟩ := SmallCovered.checkedJoin _ .s tile62 tile63 (by decide +kernel) (by decide +kernel)
private theorem join59 : SmallCovered 22 ⟨⟨(5/4),(45/32)⟩,⟨(3/8),(1/2)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .m join58 tile64 (by decide +kernel) (by decide +kernel)
private theorem join60 : SmallCovered 22 ⟨⟨(45/32),(25/16)⟩,⟨(3/8),(1/2)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/4)⟩⟩ := SmallCovered.checkedJoin _ .s tile65 tile66 (by decide +kernel) (by decide +kernel)
private theorem join61 : SmallCovered 22 ⟨⟨(45/32),(25/16)⟩,⟨(3/8),(1/2)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .m join60 tile67 (by decide +kernel) (by decide +kernel)
private theorem join62 : SmallCovered 22 ⟨⟨(5/4),(25/16)⟩,⟨(3/8),(1/2)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .a join59 join61 (by decide +kernel) (by decide +kernel)
private theorem join63 : SmallCovered 22 ⟨⟨(5/4),(25/16)⟩,⟨(1/4),(1/2)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .r tile61 join62 (by decide +kernel) (by decide +kernel)
private theorem join64 : SmallCovered 22 ⟨⟨(5/4),(25/16)⟩,⟨(1/4),(1/2)⟩,⟨(1/2),(3/4)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .s join63 tile68 (by decide +kernel) (by decide +kernel)
private theorem join65 : SmallCovered 22 ⟨⟨(5/4),(25/16)⟩,⟨(1/4),(1/2)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .m join64 tile69 (by decide +kernel) (by decide +kernel)
private theorem join66 : SmallCovered 22 ⟨⟨(5/4),(15/8)⟩,⟨(1/4),(1/2)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .a join65 tile70 (by decide +kernel) (by decide +kernel)
private theorem join67 : SmallCovered 22 ⟨⟨(5/4),(15/8)⟩,⟨0,(1/2)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .r tile60 join66 (by decide +kernel) (by decide +kernel)
private theorem join68 : SmallCovered 22 ⟨⟨(5/4),(15/8)⟩,⟨0,(1/2)⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .s join67 tile71 (by decide +kernel) (by decide +kernel)
private theorem join69 : SmallCovered 22 ⟨⟨(5/4),(5/2)⟩,⟨0,(1/2)⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .a join68 tile72 (by decide +kernel) (by decide +kernel)
private theorem join70 : SmallCovered 22 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .a tile73 tile74 (by decide +kernel) (by decide +kernel)
private theorem join71 : SmallCovered 22 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .r join70 tile75 (by decide +kernel) (by decide +kernel)
private theorem join72 : SmallCovered 22 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .s join71 tile76 (by decide +kernel) (by decide +kernel)
private theorem join73 : SmallCovered 22 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .m join72 tile77 (by decide +kernel) (by decide +kernel)
private theorem join74 : SmallCovered 22 ⟨⟨(5/4),(15/8)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .a join73 tile78 (by decide +kernel) (by decide +kernel)
private theorem join75 : SmallCovered 22 ⟨⟨(5/4),(15/8)⟩,⟨(1/2),1⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .r join74 tile79 (by decide +kernel) (by decide +kernel)
private theorem join76 : SmallCovered 22 ⟨⟨(5/4),(15/8)⟩,⟨(1/2),1⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .s join75 tile80 (by decide +kernel) (by decide +kernel)
private theorem join77 : SmallCovered 22 ⟨⟨(5/4),(5/2)⟩,⟨(1/2),1⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .a join76 tile81 (by decide +kernel) (by decide +kernel)
private theorem join78 : SmallCovered 22 ⟨⟨(5/4),(5/2)⟩,⟨0,1⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .r join69 join77 (by decide +kernel) (by decide +kernel)
private theorem join79 : SmallCovered 22 ⟨⟨(5/4),(5/2)⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .s join57 join78 (by decide +kernel) (by decide +kernel)
private theorem join80 : SmallCovered 22 ⟨⟨0,(5/2)⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .a join39 join79 (by decide +kernel) (by decide +kernel)
private theorem join81 : SmallCovered 22 ⟨⟨0,5⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .a join80 tile82 (by decide +kernel) (by decide +kernel)

theorem covered : SmallCovered 22 inner := join81

theorem degreeBound {p : ℝ} (hp : 17/10≤p) : DegreeBound 23 p := covered.degreeBound (by decide) (by decide) hp

end Borcea.LowDegreeCover.SmallTwentyThree
