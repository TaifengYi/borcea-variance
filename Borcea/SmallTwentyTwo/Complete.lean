import Borcea.SmallTwentyTwo.Tile0000
import Borcea.SmallTwentyTwo.Tile0001
import Borcea.SmallTwentyTwo.Tile0002
import Borcea.SmallTwentyTwo.Tile0003
import Borcea.SmallTwentyTwo.Tile0004
import Borcea.SmallTwentyTwo.Tile0005
import Borcea.SmallTwentyTwo.Tile0006
import Borcea.SmallTwentyTwo.Tile0007
import Borcea.SmallTwentyTwo.Tile0008
import Borcea.SmallTwentyTwo.Tile0009
import Borcea.SmallTwentyTwo.Tile0010
import Borcea.SmallTwentyTwo.Tile0011
import Borcea.SmallTwentyTwo.Tile0012
import Borcea.SmallTwentyTwo.Tile0013
import Borcea.SmallTwentyTwo.Tile0014
import Borcea.SmallTwentyTwo.Tile0015
import Borcea.SmallTwentyTwo.Tile0016
import Borcea.SmallTwentyTwo.Tile0017
import Borcea.SmallTwentyTwo.Tile0018
import Borcea.SmallTwentyTwo.Tile0019
import Borcea.SmallTwentyTwo.Tile0020
import Borcea.SmallTwentyTwo.Tile0021
import Borcea.SmallTwentyTwo.Tile0022
import Borcea.SmallTwentyTwo.Tile0023
import Borcea.SmallTwentyTwo.Tile0024
import Borcea.SmallTwentyTwo.Tile0025
import Borcea.SmallTwentyTwo.Tile0026
import Borcea.SmallTwentyTwo.Tile0027
import Borcea.SmallTwentyTwo.Tile0028
import Borcea.SmallTwentyTwo.Tile0029
import Borcea.SmallTwentyTwo.Tile0030
import Borcea.SmallTwentyTwo.Tile0031
import Borcea.SmallTwentyTwo.Tile0032
import Borcea.SmallTwentyTwo.Tile0033
import Borcea.SmallTwentyTwo.Tile0034
import Borcea.SmallTwentyTwo.Tile0035
import Borcea.SmallTwentyTwo.Tile0036
import Borcea.SmallTwentyTwo.Tile0037
import Borcea.SmallTwentyTwo.Tile0038
import Borcea.SmallTwentyTwo.Tile0039
import Borcea.SmallTwentyTwo.Tile0040
import Borcea.SmallTwentyTwo.Tile0041
import Borcea.SmallTwentyTwo.Tile0042
import Borcea.SmallTwentyTwo.Tile0043
import Borcea.SmallTwentyTwo.Tile0044
import Borcea.SmallTwentyTwo.Tile0045
import Borcea.SmallTwentyTwo.Tile0046
import Borcea.SmallTwentyTwo.Tile0047
import Borcea.SmallTwentyTwo.Tile0048
import Borcea.SmallTwentyTwo.Tile0049
import Borcea.SmallTwentyTwo.Tile0050
import Borcea.SmallTwentyTwo.Tile0051
import Borcea.SmallTwentyTwo.Tile0052
import Borcea.SmallTwentyTwo.Tile0053
import Borcea.SmallTwentyTwo.Tile0054
import Borcea.SmallTwentyTwo.Tile0055
import Borcea.SmallTwentyTwo.Tile0056
import Borcea.SmallTwentyTwo.Tile0057
import Borcea.SmallTwentyTwo.Tile0058
import Borcea.SmallTwentyTwo.Tile0059
import Borcea.SmallTwentyTwo.Tile0060
import Borcea.SmallTwentyTwo.Tile0061
import Borcea.SmallTwentyTwo.Tile0062
import Borcea.SmallTwentyTwo.Tile0063
import Borcea.SmallTwentyTwo.Tile0064
import Borcea.SmallTwentyTwo.Tile0065
import Borcea.SmallTwentyTwo.Tile0066
import Borcea.SmallTwentyTwo.Tile0067
import Borcea.SmallTwentyTwo.Tile0068
import Borcea.SmallTwentyTwo.Tile0069
import Borcea.SmallTwentyTwo.Tile0070
import Borcea.SmallTwentyTwo.Tile0071
import Borcea.SmallTwentyTwo.Tile0072
import Borcea.SmallTwentyTwo.Tile0073
import Borcea.SmallTwentyTwo.Tile0074
import Borcea.SmallTwentyTwo.Tile0075
import Borcea.SmallTwentyTwo.Tile0076
import Borcea.SmallTwentyTwo.Tile0077
import Borcea.SmallTwentyTwo.Tile0078
import Borcea.SmallTwentyTwo.Tile0079
import Borcea.SmallTwentyTwo.Tile0080
import Borcea.SmallTwentyTwo.Tile0081
import Borcea.SmallTwentyTwo.Tile0082
import Borcea.SmallTwentyTwo.Tile0083
import Borcea.SmallTwentyTwo.Tile0084
import Borcea.SmallTwentyTwo.Tile0085
import Borcea.SmallTwentyTwo.Tile0086
import Borcea.SmallTwentyTwo.Tile0087
import Borcea.SmallTwentyTwo.Tile0088
import Borcea.SmallTwentyTwo.Tile0089
import Borcea.SmallTwentyTwo.Tile0090
import Borcea.SmallTwentyTwo.Tile0091
import Borcea.SmallTwentyTwo.Tile0092
import Borcea.SmallTwentyTwo.Tile0093
import Borcea.SmallTwentyTwo.Tile0094

namespace Borcea.LowDegreeCover.SmallTwentyTwo

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private theorem join0 : SmallCovered 21 ⟨⟨(5/16),(5/8)⟩,⟨(1/4),(1/2)⟩,⟨(3/4),1⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .s tile4 tile5 (by decide +kernel) (by decide +kernel)
private theorem join1 : SmallCovered 21 ⟨⟨(5/16),(5/8)⟩,⟨(1/4),(1/2)⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .m join0 tile6 (by decide +kernel) (by decide +kernel)
private theorem join2 : SmallCovered 21 ⟨⟨0,(5/8)⟩,⟨(1/4),(1/2)⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .a tile3 join1 (by decide +kernel) (by decide +kernel)
private theorem join3 : SmallCovered 21 ⟨⟨0,(5/8)⟩,⟨0,(1/2)⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .r tile2 join2 (by decide +kernel) (by decide +kernel)
private theorem join4 : SmallCovered 21 ⟨⟨0,(5/8)⟩,⟨0,(1/2)⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .s tile1 join3 (by decide +kernel) (by decide +kernel)
private theorem join5 : SmallCovered 21 ⟨⟨(5/8),(15/16)⟩,⟨(1/4),(1/2)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .r tile9 tile10 (by decide +kernel) (by decide +kernel)
private theorem join6 : SmallCovered 21 ⟨⟨(5/8),(15/16)⟩,⟨(1/4),(1/2)⟩,⟨(1/2),(3/4)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .s tile8 join5 (by decide +kernel) (by decide +kernel)
private theorem join7 : SmallCovered 21 ⟨⟨(5/8),(15/16)⟩,⟨(1/4),(1/2)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .m join6 tile11 (by decide +kernel) (by decide +kernel)
private theorem join8 : SmallCovered 21 ⟨⟨(15/16),(5/4)⟩,⟨(1/4),(1/2)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .r tile12 tile13 (by decide +kernel) (by decide +kernel)
private theorem join9 : SmallCovered 21 ⟨⟨(15/16),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .m tile15 tile16 (by decide +kernel) (by decide +kernel)
private theorem join10 : SmallCovered 21 ⟨⟨(35/32),(5/4)⟩,⟨(3/8),(1/2)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/4)⟩⟩ := SmallCovered.checkedJoin _ .s tile17 tile18 (by decide +kernel) (by decide +kernel)
private theorem join11 : SmallCovered 21 ⟨⟨(35/32),(5/4)⟩,⟨(3/8),(1/2)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .m join10 tile19 (by decide +kernel) (by decide +kernel)
private theorem join12 : SmallCovered 21 ⟨⟨(15/16),(5/4)⟩,⟨(3/8),(1/2)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .a join9 join11 (by decide +kernel) (by decide +kernel)
private theorem join13 : SmallCovered 21 ⟨⟨(15/16),(5/4)⟩,⟨(1/4),(1/2)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .r tile14 join12 (by decide +kernel) (by decide +kernel)
private theorem join14 : SmallCovered 21 ⟨⟨(15/16),(5/4)⟩,⟨(1/4),(1/2)⟩,⟨(1/2),(3/4)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .s join8 join13 (by decide +kernel) (by decide +kernel)
private theorem join15 : SmallCovered 21 ⟨⟨(15/16),(5/4)⟩,⟨(1/4),(1/2)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .m join14 tile20 (by decide +kernel) (by decide +kernel)
private theorem join16 : SmallCovered 21 ⟨⟨(5/8),(5/4)⟩,⟨(1/4),(1/2)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .a join7 join15 (by decide +kernel) (by decide +kernel)
private theorem join17 : SmallCovered 21 ⟨⟨(5/8),(5/4)⟩,⟨0,(1/2)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .r tile7 join16 (by decide +kernel) (by decide +kernel)
private theorem join18 : SmallCovered 21 ⟨⟨(25/32),(15/16)⟩,⟨(3/8),(1/2)⟩,⟨(3/4),(7/8)⟩,⟨0,(1/4)⟩⟩ := SmallCovered.checkedJoin _ .s tile24 tile25 (by decide +kernel) (by decide +kernel)
private theorem join19 : SmallCovered 21 ⟨⟨(25/32),(15/16)⟩,⟨(3/8),(1/2)⟩,⟨(3/4),(7/8)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .m join18 tile26 (by decide +kernel) (by decide +kernel)
private theorem join20 : SmallCovered 21 ⟨⟨(5/8),(15/16)⟩,⟨(3/8),(1/2)⟩,⟨(3/4),(7/8)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .a tile23 join19 (by decide +kernel) (by decide +kernel)
private theorem join21 : SmallCovered 21 ⟨⟨(5/8),(15/16)⟩,⟨(1/4),(1/2)⟩,⟨(3/4),(7/8)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .r tile22 join20 (by decide +kernel) (by decide +kernel)
private theorem join22 : SmallCovered 21 ⟨⟨(5/8),(15/16)⟩,⟨(1/4),(1/2)⟩,⟨(3/4),1⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .s join21 tile27 (by decide +kernel) (by decide +kernel)
private theorem join23 : SmallCovered 21 ⟨⟨(5/8),(15/16)⟩,⟨(1/4),(1/2)⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .m join22 tile28 (by decide +kernel) (by decide +kernel)
private theorem join24 : SmallCovered 21 ⟨⟨(5/8),(5/4)⟩,⟨(1/4),(1/2)⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .a join23 tile29 (by decide +kernel) (by decide +kernel)
private theorem join25 : SmallCovered 21 ⟨⟨(5/8),(5/4)⟩,⟨0,(1/2)⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .r tile21 join24 (by decide +kernel) (by decide +kernel)
private theorem join26 : SmallCovered 21 ⟨⟨(5/8),(5/4)⟩,⟨0,(1/2)⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .s join17 join25 (by decide +kernel) (by decide +kernel)
private theorem join27 : SmallCovered 21 ⟨⟨0,(5/4)⟩,⟨0,(1/2)⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .a join4 join26 (by decide +kernel) (by decide +kernel)
private theorem join28 : SmallCovered 21 ⟨⟨(15/16),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/4)⟩⟩ := SmallCovered.checkedJoin _ .s tile33 tile34 (by decide +kernel) (by decide +kernel)
private theorem join29 : SmallCovered 21 ⟨⟨(15/16),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .m join28 tile35 (by decide +kernel) (by decide +kernel)
private theorem join30 : SmallCovered 21 ⟨⟨(35/32),(5/4)⟩,⟨(1/2),(5/8)⟩,⟨(5/8),(11/16)⟩,⟨0,(1/4)⟩⟩ := SmallCovered.checkedJoin _ .r tile36 tile37 (by decide +kernel) (by decide +kernel)
private theorem join31 : SmallCovered 21 ⟨⟨(35/32),(5/4)⟩,⟨(1/2),(5/8)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/4)⟩⟩ := SmallCovered.checkedJoin _ .s join30 tile38 (by decide +kernel) (by decide +kernel)
private theorem join32 : SmallCovered 21 ⟨⟨(35/32),(5/4)⟩,⟨(1/2),(5/8)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .m join31 tile39 (by decide +kernel) (by decide +kernel)
private theorem join33 : SmallCovered 21 ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(5/8)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .a join29 join32 (by decide +kernel) (by decide +kernel)
private theorem join34 : SmallCovered 21 ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .r join33 tile40 (by decide +kernel) (by decide +kernel)
private theorem join35 : SmallCovered 21 ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .s tile32 join34 (by decide +kernel) (by decide +kernel)
private theorem join36 : SmallCovered 21 ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .m join35 tile41 (by decide +kernel) (by decide +kernel)
private theorem join37 : SmallCovered 21 ⟨⟨(5/8),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .a tile31 join36 (by decide +kernel) (by decide +kernel)
private theorem join38 : SmallCovered 21 ⟨⟨(5/8),(5/4)⟩,⟨(1/2),1⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .r join37 tile42 (by decide +kernel) (by decide +kernel)
private theorem join39 : SmallCovered 21 ⟨⟨(5/8),(5/4)⟩,⟨(1/2),1⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .s join38 tile43 (by decide +kernel) (by decide +kernel)
private theorem join40 : SmallCovered 21 ⟨⟨0,(5/4)⟩,⟨(1/2),1⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .a tile30 join39 (by decide +kernel) (by decide +kernel)
private theorem join41 : SmallCovered 21 ⟨⟨0,(5/4)⟩,⟨0,1⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .r join27 join40 (by decide +kernel) (by decide +kernel)
private theorem join42 : SmallCovered 21 ⟨⟨0,(5/4)⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .s tile0 join41 (by decide +kernel) (by decide +kernel)
private theorem join43 : SmallCovered 21 ⟨⟨(5/4),(25/16)⟩,⟨(1/4),(1/2)⟩,⟨(3/8),(1/2)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .r tile47 tile48 (by decide +kernel) (by decide +kernel)
private theorem join44 : SmallCovered 21 ⟨⟨(5/4),(25/16)⟩,⟨(1/4),(1/2)⟩,⟨(1/4),(1/2)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .s tile46 join43 (by decide +kernel) (by decide +kernel)
private theorem join45 : SmallCovered 21 ⟨⟨(5/4),(25/16)⟩,⟨(1/4),(1/2)⟩,⟨(1/4),(1/2)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .m join44 tile49 (by decide +kernel) (by decide +kernel)
private theorem join46 : SmallCovered 21 ⟨⟨(25/16),(15/8)⟩,⟨(3/8),(1/2)⟩,⟨(3/8),(1/2)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .a tile52 tile53 (by decide +kernel) (by decide +kernel)
private theorem join47 : SmallCovered 21 ⟨⟨(25/16),(15/8)⟩,⟨(1/4),(1/2)⟩,⟨(3/8),(1/2)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .r tile51 join46 (by decide +kernel) (by decide +kernel)
private theorem join48 : SmallCovered 21 ⟨⟨(25/16),(15/8)⟩,⟨(1/4),(1/2)⟩,⟨(1/4),(1/2)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .s tile50 join47 (by decide +kernel) (by decide +kernel)
private theorem join49 : SmallCovered 21 ⟨⟨(25/16),(15/8)⟩,⟨(1/4),(1/2)⟩,⟨(1/4),(1/2)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .m join48 tile54 (by decide +kernel) (by decide +kernel)
private theorem join50 : SmallCovered 21 ⟨⟨(5/4),(15/8)⟩,⟨(1/4),(1/2)⟩,⟨(1/4),(1/2)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .a join45 join49 (by decide +kernel) (by decide +kernel)
private theorem join51 : SmallCovered 21 ⟨⟨(5/4),(15/8)⟩,⟨0,(1/2)⟩,⟨(1/4),(1/2)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .r tile45 join50 (by decide +kernel) (by decide +kernel)
private theorem join52 : SmallCovered 21 ⟨⟨(5/4),(15/8)⟩,⟨0,(1/2)⟩,⟨0,(1/2)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .s tile44 join51 (by decide +kernel) (by decide +kernel)
private theorem join53 : SmallCovered 21 ⟨⟨(15/8),(35/16)⟩,⟨(1/4),(1/2)⟩,⟨(3/8),(1/2)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .r tile58 tile59 (by decide +kernel) (by decide +kernel)
private theorem join54 : SmallCovered 21 ⟨⟨(15/8),(35/16)⟩,⟨(1/4),(1/2)⟩,⟨(1/4),(1/2)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .s tile57 join53 (by decide +kernel) (by decide +kernel)
private theorem join55 : SmallCovered 21 ⟨⟨(15/8),(35/16)⟩,⟨(1/4),(1/2)⟩,⟨(1/4),(1/2)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .m join54 tile60 (by decide +kernel) (by decide +kernel)
private theorem join56 : SmallCovered 21 ⟨⟨(15/8),(5/2)⟩,⟨(1/4),(1/2)⟩,⟨(1/4),(1/2)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .a join55 tile61 (by decide +kernel) (by decide +kernel)
private theorem join57 : SmallCovered 21 ⟨⟨(15/8),(5/2)⟩,⟨0,(1/2)⟩,⟨(1/4),(1/2)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .r tile56 join56 (by decide +kernel) (by decide +kernel)
private theorem join58 : SmallCovered 21 ⟨⟨(15/8),(5/2)⟩,⟨0,(1/2)⟩,⟨0,(1/2)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .s tile55 join57 (by decide +kernel) (by decide +kernel)
private theorem join59 : SmallCovered 21 ⟨⟨(5/4),(5/2)⟩,⟨0,(1/2)⟩,⟨0,(1/2)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .a join52 join58 (by decide +kernel) (by decide +kernel)
private theorem join60 : SmallCovered 21 ⟨⟨(5/4),(5/2)⟩,⟨0,1⟩,⟨0,(1/2)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .r join59 tile62 (by decide +kernel) (by decide +kernel)
private theorem join61 : SmallCovered 21 ⟨⟨(5/4),(45/32)⟩,⟨(3/8),(1/2)⟩,⟨(9/16),(5/8)⟩,⟨0,(1/4)⟩⟩ := SmallCovered.checkedJoin _ .r tile66 tile67 (by decide +kernel) (by decide +kernel)
private theorem join62 : SmallCovered 21 ⟨⟨(5/4),(45/32)⟩,⟨(3/8),(1/2)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/4)⟩⟩ := SmallCovered.checkedJoin _ .s tile65 join61 (by decide +kernel) (by decide +kernel)
private theorem join63 : SmallCovered 21 ⟨⟨(5/4),(45/32)⟩,⟨(3/8),(1/2)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .m join62 tile68 (by decide +kernel) (by decide +kernel)
private theorem join64 : SmallCovered 21 ⟨⟨(45/32),(25/16)⟩,⟨(3/8),(1/2)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/4)⟩⟩ := SmallCovered.checkedJoin _ .s tile69 tile70 (by decide +kernel) (by decide +kernel)
private theorem join65 : SmallCovered 21 ⟨⟨(45/32),(25/16)⟩,⟨(3/8),(1/2)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .m join64 tile71 (by decide +kernel) (by decide +kernel)
private theorem join66 : SmallCovered 21 ⟨⟨(5/4),(25/16)⟩,⟨(3/8),(1/2)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .a join63 join65 (by decide +kernel) (by decide +kernel)
private theorem join67 : SmallCovered 21 ⟨⟨(5/4),(25/16)⟩,⟨(1/4),(1/2)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .r tile64 join66 (by decide +kernel) (by decide +kernel)
private theorem join68 : SmallCovered 21 ⟨⟨(5/4),(25/16)⟩,⟨(1/4),(1/2)⟩,⟨(1/2),(3/4)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .s join67 tile72 (by decide +kernel) (by decide +kernel)
private theorem join69 : SmallCovered 21 ⟨⟨(5/4),(25/16)⟩,⟨(1/4),(1/2)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .m join68 tile73 (by decide +kernel) (by decide +kernel)
private theorem join70 : SmallCovered 21 ⟨⟨(25/16),(15/8)⟩,⟨(1/4),(1/2)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .r tile74 tile75 (by decide +kernel) (by decide +kernel)
private theorem join71 : SmallCovered 21 ⟨⟨(25/16),(15/8)⟩,⟨(1/4),(1/2)⟩,⟨(1/2),(3/4)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .s join70 tile76 (by decide +kernel) (by decide +kernel)
private theorem join72 : SmallCovered 21 ⟨⟨(25/16),(15/8)⟩,⟨(1/4),(1/2)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .m join71 tile77 (by decide +kernel) (by decide +kernel)
private theorem join73 : SmallCovered 21 ⟨⟨(5/4),(15/8)⟩,⟨(1/4),(1/2)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .a join69 join72 (by decide +kernel) (by decide +kernel)
private theorem join74 : SmallCovered 21 ⟨⟨(5/4),(15/8)⟩,⟨0,(1/2)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .r tile63 join73 (by decide +kernel) (by decide +kernel)
private theorem join75 : SmallCovered 21 ⟨⟨(5/4),(15/8)⟩,⟨0,(1/2)⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .s join74 tile78 (by decide +kernel) (by decide +kernel)
private theorem join76 : SmallCovered 21 ⟨⟨(5/4),(5/2)⟩,⟨0,(1/2)⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .a join75 tile79 (by decide +kernel) (by decide +kernel)
private theorem join77 : SmallCovered 21 ⟨⟨(5/4),(45/32)⟩,⟨(1/2),(9/16)⟩,⟨(9/16),(5/8)⟩,⟨0,(1/4)⟩⟩ := SmallCovered.checkedJoin _ .a tile81 tile82 (by decide +kernel) (by decide +kernel)
private theorem join78 : SmallCovered 21 ⟨⟨(5/4),(45/32)⟩,⟨(1/2),(5/8)⟩,⟨(9/16),(5/8)⟩,⟨0,(1/4)⟩⟩ := SmallCovered.checkedJoin _ .r join77 tile83 (by decide +kernel) (by decide +kernel)
private theorem join79 : SmallCovered 21 ⟨⟨(5/4),(45/32)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/4)⟩⟩ := SmallCovered.checkedJoin _ .s tile80 join78 (by decide +kernel) (by decide +kernel)
private theorem join80 : SmallCovered 21 ⟨⟨(5/4),(45/32)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .m join79 tile84 (by decide +kernel) (by decide +kernel)
private theorem join81 : SmallCovered 21 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .a join80 tile85 (by decide +kernel) (by decide +kernel)
private theorem join82 : SmallCovered 21 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .r join81 tile86 (by decide +kernel) (by decide +kernel)
private theorem join83 : SmallCovered 21 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,(1/2)⟩⟩ := SmallCovered.checkedJoin _ .s join82 tile87 (by decide +kernel) (by decide +kernel)
private theorem join84 : SmallCovered 21 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .m join83 tile88 (by decide +kernel) (by decide +kernel)
private theorem join85 : SmallCovered 21 ⟨⟨(5/4),(15/8)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .a join84 tile89 (by decide +kernel) (by decide +kernel)
private theorem join86 : SmallCovered 21 ⟨⟨(5/4),(15/8)⟩,⟨(1/2),1⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .r join85 tile90 (by decide +kernel) (by decide +kernel)
private theorem join87 : SmallCovered 21 ⟨⟨(5/4),(15/8)⟩,⟨(1/2),1⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .s join86 tile91 (by decide +kernel) (by decide +kernel)
private theorem join88 : SmallCovered 21 ⟨⟨(5/4),(5/2)⟩,⟨(1/2),1⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .a join87 tile92 (by decide +kernel) (by decide +kernel)
private theorem join89 : SmallCovered 21 ⟨⟨(5/4),(5/2)⟩,⟨0,1⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .r join76 join88 (by decide +kernel) (by decide +kernel)
private theorem join90 : SmallCovered 21 ⟨⟨(5/4),(5/2)⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .s join60 join89 (by decide +kernel) (by decide +kernel)
private theorem join91 : SmallCovered 21 ⟨⟨0,(5/2)⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .a join42 join90 (by decide +kernel) (by decide +kernel)
private theorem join92 : SmallCovered 21 ⟨⟨(5/2),5⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .a tile93 tile94 (by decide +kernel) (by decide +kernel)
private theorem join93 : SmallCovered 21 ⟨⟨0,5⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩ := SmallCovered.checkedJoin _ .a join91 join92 (by decide +kernel) (by decide +kernel)

theorem covered : SmallCovered 21 inner := join93

theorem degreeBound {p : ℝ} (hp : 17/10≤p) : DegreeBound 22 p := covered.degreeBound (by decide) (by decide) hp

end Borcea.LowDegreeCover.SmallTwentyTwo
