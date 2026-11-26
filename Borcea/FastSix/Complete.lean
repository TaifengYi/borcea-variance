import Borcea.FastSix.Bank
import Borcea.FastSix.Geometry

namespace Borcea.LowDegreeCover.FastSix
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

theorem tile0 : DegreeCovered 5 ⟨⟨0,(5/4)⟩,⟨0,1⟩,⟨0,(1/2)⟩,⟨0,1⟩⟩ :=
  resolve bank bank_ok tree0 region0 (by decide +kernel)

theorem tile1 : DegreeCovered 5 ⟨⟨0,(5/4)⟩,⟨0,(1/2)⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ :=
  resolve bank bank_ok tree1 region1 (by decide +kernel)

theorem tile2 : DegreeCovered 5 ⟨⟨0,(5/8)⟩,⟨(1/2),1⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ :=
  resolve bank bank_ok tree2 region2 (by decide +kernel)

theorem tile3 : DegreeCovered 5 ⟨⟨(5/8),(15/16)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ :=
  resolve bank bank_ok tree3 region3 (by decide +kernel)

theorem tile4 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ :=
  resolve bank bank_ok tree4 region4 (by decide +kernel)

theorem tile5 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(5/8)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ :=
  resolve bank bank_ok tree5 region5 (by decide +kernel)

theorem tile6 : DegreeCovered 5 ⟨⟨(15/16),(35/32)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ :=
  resolve bank bank_ok tree6 region6 (by decide +kernel)

theorem tile7 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/4)⟩⟩ :=
  resolve bank bank_ok tree7 region7 (by decide +kernel)

theorem tile8 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(1/4),(1/2)⟩⟩ :=
  resolve bank bank_ok tree8 region8 (by decide +kernel)

theorem tile9 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),1⟩⟩ :=
  resolve bank bank_ok tree9 region9 (by decide +kernel)

theorem tile10 : DegreeCovered 5 ⟨⟨(5/8),(5/4)⟩,⟨(3/4),1⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ :=
  resolve bank bank_ok tree10 region10 (by decide +kernel)

theorem tile11 : DegreeCovered 5 ⟨⟨(5/8),(15/16)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ :=
  resolve bank bank_ok tree11 region11 (by decide +kernel)

theorem tile12 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(5/8)⟩,⟨(3/4),(7/8)⟩,⟨0,(1/2)⟩⟩ :=
  resolve bank bank_ok tree12 region12 (by decide +kernel)

theorem tile13 : DegreeCovered 5 ⟨⟨(15/16),(35/32)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨0,(1/4)⟩⟩ :=
  resolve bank bank_ok tree13 region13 (by decide +kernel)

theorem tile14 : DegreeCovered 5 ⟨⟨(15/16),(35/32)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨(1/4),(1/2)⟩⟩ :=
  resolve bank bank_ok tree14 region14 (by decide +kernel)

theorem tile15 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(11/16)⟩,⟨(3/4),(13/16)⟩,⟨0,(1/4)⟩⟩ :=
  resolve bank bank_ok tree15 region15 (by decide +kernel)

theorem tile16 : DegreeCovered 5 ⟨⟨(35/32),(75/64)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨0,(1/4)⟩⟩ :=
  resolve bank bank_ok tree16 region16 (by decide +kernel)

theorem tile17 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨0,(1/8)⟩⟩ :=
  resolve bank bank_ok tree17 region17 (by decide +kernel)

theorem tile18 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(25/32)⟩,⟨(1/8),(1/4)⟩⟩ :=
  resolve bank bank_ok tree18 region18 (by decide +kernel)

theorem tile19 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(25/32),(13/16)⟩,⟨(1/8),(1/4)⟩⟩ :=
  resolve bank bank_ok tree19 region19 (by decide +kernel)

theorem tile20 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨0,(1/4)⟩⟩ :=
  resolve bank bank_ok tree20 region20 (by decide +kernel)

theorem tile21 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(11/16)⟩,⟨(3/4),(13/16)⟩,⟨(1/4),(1/2)⟩⟩ :=
  resolve bank bank_ok tree21 region21 (by decide +kernel)

theorem tile22 : DegreeCovered 5 ⟨⟨(35/32),(75/64)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(1/4),(1/2)⟩⟩ :=
  resolve bank bank_ok tree22 region22 (by decide +kernel)

theorem tile23 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(25/32)⟩,⟨(1/4),(3/8)⟩⟩ :=
  resolve bank bank_ok tree23 region23 (by decide +kernel)

theorem tile24 : DegreeCovered 5 ⟨⟨(75/64),(155/128)⟩,⟨(11/16),(23/32)⟩,⟨(25/32),(13/16)⟩,⟨(1/4),(3/8)⟩⟩ :=
  resolve bank bank_ok tree24 region24 (by decide +kernel)

theorem tile25 : DegreeCovered 5 ⟨⟨(155/128),(5/4)⟩,⟨(11/16),(23/32)⟩,⟨(25/32),(13/16)⟩,⟨(1/4),(3/8)⟩⟩ :=
  resolve bank bank_ok tree25 region25 (by decide +kernel)

theorem tile26 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(23/32),(3/4)⟩,⟨(25/32),(13/16)⟩,⟨(1/4),(3/8)⟩⟩ :=
  resolve bank bank_ok tree26 region26 (by decide +kernel)

theorem tile27 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(25/32)⟩,⟨(3/8),(1/2)⟩⟩ :=
  resolve bank bank_ok tree27 region27 (by decide +kernel)

theorem tile28 : DegreeCovered 5 ⟨⟨(75/64),(155/128)⟩,⟨(11/16),(23/32)⟩,⟨(25/32),(13/16)⟩,⟨(3/8),(1/2)⟩⟩ :=
  resolve bank bank_ok tree28 region28 (by decide +kernel)

theorem tile29 : DegreeCovered 5 ⟨⟨(155/128),(5/4)⟩,⟨(11/16),(23/32)⟩,⟨(25/32),(13/16)⟩,⟨(3/8),(1/2)⟩⟩ :=
  resolve bank bank_ok tree29 region29 (by decide +kernel)

theorem tile30 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(23/32),(3/4)⟩,⟨(25/32),(13/16)⟩,⟨(3/8),(1/2)⟩⟩ :=
  resolve bank bank_ok tree30 region30 (by decide +kernel)

theorem tile31 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(11/16)⟩,⟨(13/16),(7/8)⟩,⟨(1/4),(1/2)⟩⟩ :=
  resolve bank bank_ok tree31 region31 (by decide +kernel)

theorem tile32 : DegreeCovered 5 ⟨⟨(35/32),(75/64)⟩,⟨(11/16),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(1/4),(3/8)⟩⟩ :=
  resolve bank bank_ok tree32 region32 (by decide +kernel)

theorem tile33 : DegreeCovered 5 ⟨⟨(35/32),(75/64)⟩,⟨(11/16),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(3/8),(1/2)⟩⟩ :=
  resolve bank bank_ok tree33 region33 (by decide +kernel)

theorem tile34 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(1/4),(3/8)⟩⟩ :=
  resolve bank bank_ok tree34 region34 (by decide +kernel)

theorem tile35 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(3/8),(1/2)⟩⟩ :=
  resolve bank bank_ok tree35 region35 (by decide +kernel)

theorem tile36 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(7/8),1⟩,⟨0,(1/2)⟩⟩ :=
  resolve bank bank_ok tree36 region36 (by decide +kernel)

theorem tile37 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(5/8)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ :=
  resolve bank bank_ok tree37 region37 (by decide +kernel)

theorem tile38 : DegreeCovered 5 ⟨⟨(15/16),(35/32)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),(3/4)⟩⟩ :=
  resolve bank bank_ok tree38 region38 (by decide +kernel)

theorem tile39 : DegreeCovered 5 ⟨⟨(15/16),(35/32)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),1⟩⟩ :=
  resolve bank bank_ok tree39 region39 (by decide +kernel)

theorem tile40 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(11/16)⟩,⟨(3/4),(13/16)⟩,⟨(1/2),(3/4)⟩⟩ :=
  resolve bank bank_ok tree40 region40 (by decide +kernel)

theorem tile41 : DegreeCovered 5 ⟨⟨(35/32),(75/64)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(1/2),(3/4)⟩⟩ :=
  resolve bank bank_ok tree41 region41 (by decide +kernel)

theorem tile42 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(25/32)⟩,⟨(1/2),(5/8)⟩⟩ :=
  resolve bank bank_ok tree42 region42 (by decide +kernel)

theorem tile43 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(23/32)⟩,⟨(25/32),(13/16)⟩,⟨(1/2),(5/8)⟩⟩ :=
  resolve bank bank_ok tree43 region43 (by decide +kernel)

theorem tile44 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(23/32),(3/4)⟩,⟨(25/32),(13/16)⟩,⟨(1/2),(5/8)⟩⟩ :=
  resolve bank bank_ok tree44 region44 (by decide +kernel)

theorem tile45 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(25/32)⟩,⟨(5/8),(3/4)⟩⟩ :=
  resolve bank bank_ok tree45 region45 (by decide +kernel)

theorem tile46 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(25/32),(13/16)⟩,⟨(5/8),(3/4)⟩⟩ :=
  resolve bank bank_ok tree46 region46 (by decide +kernel)

theorem tile47 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(11/16)⟩,⟨(13/16),(7/8)⟩,⟨(1/2),(3/4)⟩⟩ :=
  resolve bank bank_ok tree47 region47 (by decide +kernel)

theorem tile48 : DegreeCovered 5 ⟨⟨(35/32),(75/64)⟩,⟨(11/16),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(1/2),(5/8)⟩⟩ :=
  resolve bank bank_ok tree48 region48 (by decide +kernel)

theorem tile49 : DegreeCovered 5 ⟨⟨(35/32),(75/64)⟩,⟨(11/16),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(5/8),(3/4)⟩⟩ :=
  resolve bank bank_ok tree49 region49 (by decide +kernel)

theorem tile50 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(1/2),(5/8)⟩⟩ :=
  resolve bank bank_ok tree50 region50 (by decide +kernel)

theorem tile51 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(5/8),(3/4)⟩⟩ :=
  resolve bank bank_ok tree51 region51 (by decide +kernel)

theorem tile52 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(11/16)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),1⟩⟩ :=
  resolve bank bank_ok tree52 region52 (by decide +kernel)

theorem tile53 : DegreeCovered 5 ⟨⟨(35/32),(75/64)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),1⟩⟩ :=
  resolve bank bank_ok tree53 region53 (by decide +kernel)

theorem tile54 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),(7/8)⟩⟩ :=
  resolve bank bank_ok tree54 region54 (by decide +kernel)

theorem tile55 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(7/8),1⟩⟩ :=
  resolve bank bank_ok tree55 region55 (by decide +kernel)

theorem tile56 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(11/16)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),1⟩⟩ :=
  resolve bank bank_ok tree56 region56 (by decide +kernel)

theorem tile57 : DegreeCovered 5 ⟨⟨(35/32),(75/64)⟩,⟨(11/16),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),1⟩⟩ :=
  resolve bank bank_ok tree57 region57 (by decide +kernel)

theorem tile58 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),(7/8)⟩⟩ :=
  resolve bank bank_ok tree58 region58 (by decide +kernel)

theorem tile59 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(7/8),1⟩⟩ :=
  resolve bank bank_ok tree59 region59 (by decide +kernel)

theorem tile60 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(7/8),1⟩,⟨(1/2),1⟩⟩ :=
  resolve bank bank_ok tree60 region60 (by decide +kernel)

theorem tile61 : DegreeCovered 5 ⟨⟨(5/8),(15/16)⟩,⟨(3/4),1⟩,⟨(3/4),1⟩,⟨0,(1/2)⟩⟩ :=
  resolve bank bank_ok tree61 region61 (by decide +kernel)

theorem tile62 : DegreeCovered 5 ⟨⟨(5/8),(15/16)⟩,⟨(3/4),1⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ :=
  resolve bank bank_ok tree62 region62 (by decide +kernel)

theorem tile63 : DegreeCovered 5 ⟨⟨(5/8),(25/32)⟩,⟨(3/4),(7/8)⟩,⟨(7/8),1⟩,⟨(1/2),1⟩⟩ :=
  resolve bank bank_ok tree63 region63 (by decide +kernel)

theorem tile64 : DegreeCovered 5 ⟨⟨(25/32),(15/16)⟩,⟨(3/4),(7/8)⟩,⟨(7/8),1⟩,⟨(1/2),(3/4)⟩⟩ :=
  resolve bank bank_ok tree64 region64 (by decide +kernel)

theorem tile65 : DegreeCovered 5 ⟨⟨(25/32),(15/16)⟩,⟨(3/4),(7/8)⟩,⟨(7/8),(15/16)⟩,⟨(3/4),1⟩⟩ :=
  resolve bank bank_ok tree65 region65 (by decide +kernel)

theorem tile66 : DegreeCovered 5 ⟨⟨(25/32),(15/16)⟩,⟨(3/4),(13/16)⟩,⟨(15/16),1⟩,⟨(3/4),1⟩⟩ :=
  resolve bank bank_ok tree66 region66 (by decide +kernel)

theorem tile67 : DegreeCovered 5 ⟨⟨(25/32),(55/64)⟩,⟨(13/16),(7/8)⟩,⟨(15/16),1⟩,⟨(3/4),(7/8)⟩⟩ :=
  resolve bank bank_ok tree67 region67 (by decide +kernel)

theorem tile68 : DegreeCovered 5 ⟨⟨(25/32),(55/64)⟩,⟨(13/16),(7/8)⟩,⟨(15/16),(31/32)⟩,⟨(7/8),1⟩⟩ :=
  resolve bank bank_ok tree68 region68 (by decide +kernel)

theorem tile69 : DegreeCovered 5 ⟨⟨(25/32),(105/128)⟩,⟨(13/16),(27/32)⟩,⟨(31/32),1⟩,⟨(7/8),1⟩⟩ :=
  resolve bank bank_ok tree69 region69 (by decide +kernel)

theorem tile70 : DegreeCovered 5 ⟨⟨(105/128),(55/64)⟩,⟨(13/16),(27/32)⟩,⟨(31/32),1⟩,⟨(7/8),(15/16)⟩⟩ :=
  resolve bank bank_ok tree70 region70 (by decide +kernel)

theorem tile71 : DegreeCovered 5 ⟨⟨(105/128),(55/64)⟩,⟨(13/16),(27/32)⟩,⟨(31/32),1⟩,⟨(15/16),1⟩⟩ :=
  resolve bank bank_ok tree71 region71 (by decide +kernel)

theorem tile72 : DegreeCovered 5 ⟨⟨(25/32),(55/64)⟩,⟨(27/32),(7/8)⟩,⟨(31/32),1⟩,⟨(7/8),1⟩⟩ :=
  resolve bank bank_ok tree72 region72 (by decide +kernel)

theorem tile73 : DegreeCovered 5 ⟨⟨(55/64),(15/16)⟩,⟨(13/16),(7/8)⟩,⟨(15/16),1⟩,⟨(3/4),(7/8)⟩⟩ :=
  resolve bank bank_ok tree73 region73 (by decide +kernel)

theorem tile74 : DegreeCovered 5 ⟨⟨(55/64),(15/16)⟩,⟨(13/16),(7/8)⟩,⟨(15/16),(31/32)⟩,⟨(7/8),1⟩⟩ :=
  resolve bank bank_ok tree74 region74 (by decide +kernel)

theorem tile75 : DegreeCovered 5 ⟨⟨(55/64),(15/16)⟩,⟨(13/16),(27/32)⟩,⟨(31/32),1⟩,⟨(7/8),1⟩⟩ :=
  resolve bank bank_ok tree75 region75 (by decide +kernel)

theorem tile76 : DegreeCovered 5 ⟨⟨(55/64),(115/128)⟩,⟨(27/32),(7/8)⟩,⟨(31/32),1⟩,⟨(7/8),(15/16)⟩⟩ :=
  resolve bank bank_ok tree76 region76 (by decide +kernel)

theorem tile77 : DegreeCovered 5 ⟨⟨(55/64),(115/128)⟩,⟨(27/32),(7/8)⟩,⟨(31/32),(63/64)⟩,⟨(15/16),1⟩⟩ :=
  resolve bank bank_ok tree77 region77 (by decide +kernel)

theorem tile78 : DegreeCovered 5 ⟨⟨(55/64),(115/128)⟩,⟨(27/32),(7/8)⟩,⟨(63/64),1⟩,⟨(15/16),1⟩⟩ :=
  resolve bank bank_ok tree78 region78 (by decide +kernel)

theorem tile79 : DegreeCovered 5 ⟨⟨(115/128),(15/16)⟩,⟨(27/32),(7/8)⟩,⟨(31/32),1⟩,⟨(7/8),1⟩⟩ :=
  resolve bank bank_ok tree79 region79 (by decide +kernel)

theorem tile80 : DegreeCovered 5 ⟨⟨(5/8),(25/32)⟩,⟨(7/8),1⟩,⟨(7/8),1⟩,⟨(1/2),1⟩⟩ :=
  resolve bank bank_ok tree80 region80 (by decide +kernel)

theorem tile81 : DegreeCovered 5 ⟨⟨(25/32),(15/16)⟩,⟨(7/8),1⟩,⟨(7/8),1⟩,⟨(1/2),(3/4)⟩⟩ :=
  resolve bank bank_ok tree81 region81 (by decide +kernel)

theorem tile82 : DegreeCovered 5 ⟨⟨(25/32),(15/16)⟩,⟨(7/8),1⟩,⟨(7/8),(15/16)⟩,⟨(3/4),1⟩⟩ :=
  resolve bank bank_ok tree82 region82 (by decide +kernel)

theorem tile83 : DegreeCovered 5 ⟨⟨(25/32),(15/16)⟩,⟨(7/8),(15/16)⟩,⟨(15/16),1⟩,⟨(3/4),1⟩⟩ :=
  resolve bank bank_ok tree83 region83 (by decide +kernel)

theorem tile84 : DegreeCovered 5 ⟨⟨(25/32),(15/16)⟩,⟨(15/16),1⟩,⟨(15/16),1⟩,⟨(3/4),1⟩⟩ :=
  resolve bank bank_ok tree84 region84 (by decide +kernel)

theorem tile85 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(3/4),1⟩,⟨(3/4),1⟩,⟨0,(1/2)⟩⟩ :=
  resolve bank bank_ok tree85 region85 (by decide +kernel)

theorem tile86 : DegreeCovered 5 ⟨⟨(15/16),(35/32)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ :=
  resolve bank bank_ok tree86 region86 (by decide +kernel)

theorem tile87 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),(3/4)⟩⟩ :=
  resolve bank bank_ok tree87 region87 (by decide +kernel)

theorem tile88 : DegreeCovered 5 ⟨⟨(35/32),(75/64)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),1⟩⟩ :=
  resolve bank bank_ok tree88 region88 (by decide +kernel)

theorem tile89 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),(7/8)⟩⟩ :=
  resolve bank bank_ok tree89 region89 (by decide +kernel)

theorem tile90 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),(13/16)⟩,⟨(7/8),1⟩⟩ :=
  resolve bank bank_ok tree90 region90 (by decide +kernel)

theorem tile91 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),1⟩⟩ :=
  resolve bank bank_ok tree91 region91 (by decide +kernel)

theorem tile92 : DegreeCovered 5 ⟨⟨(35/32),(75/64)⟩,⟨(3/4),(13/16)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),(7/8)⟩⟩ :=
  resolve bank bank_ok tree92 region92 (by decide +kernel)

theorem tile93 : DegreeCovered 5 ⟨⟨(35/32),(75/64)⟩,⟨(3/4),(13/16)⟩,⟨(13/16),(7/8)⟩,⟨(7/8),1⟩⟩ :=
  resolve bank bank_ok tree93 region93 (by decide +kernel)

theorem tile94 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(3/4),(13/16)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),(7/8)⟩⟩ :=
  resolve bank bank_ok tree94 region94 (by decide +kernel)

theorem tile95 : DegreeCovered 5 ⟨⟨(75/64),(155/128)⟩,⟨(3/4),(25/32)⟩,⟨(13/16),(27/32)⟩,⟨(7/8),(15/16)⟩⟩ :=
  resolve bank bank_ok tree95 region95 (by decide +kernel)

theorem tile96 : DegreeCovered 5 ⟨⟨(75/64),(155/128)⟩,⟨(3/4),(25/32)⟩,⟨(13/16),(27/32)⟩,⟨(15/16),1⟩⟩ :=
  resolve bank bank_ok tree96 region96 (by decide +kernel)

theorem tile97 : DegreeCovered 5 ⟨⟨(155/128),(5/4)⟩,⟨(3/4),(25/32)⟩,⟨(13/16),(27/32)⟩,⟨(7/8),(15/16)⟩⟩ :=
  resolve bank bank_ok tree97 region97 (by decide +kernel)

theorem tile98 : DegreeCovered 5 ⟨⟨(155/128),(5/4)⟩,⟨(3/4),(25/32)⟩,⟨(13/16),(27/32)⟩,⟨(15/16),1⟩⟩ :=
  resolve bank bank_ok tree98 region98 (by decide +kernel)

theorem tile99 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(25/32),(13/16)⟩,⟨(13/16),(27/32)⟩,⟨(7/8),1⟩⟩ :=
  resolve bank bank_ok tree99 region99 (by decide +kernel)

theorem tile100 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(3/4),(13/16)⟩,⟨(27/32),(7/8)⟩,⟨(7/8),1⟩⟩ :=
  resolve bank bank_ok tree100 region100 (by decide +kernel)

theorem tile101 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(13/16),(7/8)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),1⟩⟩ :=
  resolve bank bank_ok tree101 region101 (by decide +kernel)

theorem tile102 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(7/8),1⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ :=
  resolve bank bank_ok tree102 region102 (by decide +kernel)

theorem tile103 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(3/4),1⟩,⟨(7/8),1⟩,⟨(1/2),1⟩⟩ :=
  resolve bank bank_ok tree103 region103 (by decide +kernel)

theorem tile104 : DegreeCovered 5 ⟨⟨(5/4),(5/2)⟩,⟨0,(1/2)⟩,⟨0,(1/2)⟩,⟨0,1⟩⟩ :=
  resolve bank bank_ok tree104 region104 (by decide +kernel)

theorem tile105 : DegreeCovered 5 ⟨⟨(5/4),(15/8)⟩,⟨(1/2),1⟩,⟨0,(1/2)⟩,⟨0,1⟩⟩ :=
  resolve bank bank_ok tree105 region105 (by decide +kernel)

theorem tile106 : DegreeCovered 5 ⟨⟨(15/8),(5/2)⟩,⟨(1/2),1⟩,⟨0,(1/4)⟩,⟨0,1⟩⟩ :=
  resolve bank bank_ok tree106 region106 (by decide +kernel)

theorem tile107 : DegreeCovered 5 ⟨⟨(15/8),(35/16)⟩,⟨(1/2),(3/4)⟩,⟨(1/4),(1/2)⟩,⟨0,(1/2)⟩⟩ :=
  resolve bank bank_ok tree107 region107 (by decide +kernel)

theorem tile108 : DegreeCovered 5 ⟨⟨(15/8),(35/16)⟩,⟨(1/2),(3/4)⟩,⟨(1/4),(1/2)⟩,⟨(1/2),1⟩⟩ :=
  resolve bank bank_ok tree108 region108 (by decide +kernel)

theorem tile109 : DegreeCovered 5 ⟨⟨(35/16),(5/2)⟩,⟨(1/2),(3/4)⟩,⟨(1/4),(1/2)⟩,⟨0,1⟩⟩ :=
  resolve bank bank_ok tree109 region109 (by decide +kernel)

theorem tile110 : DegreeCovered 5 ⟨⟨(15/8),(5/2)⟩,⟨(3/4),1⟩,⟨(1/4),(1/2)⟩,⟨0,1⟩⟩ :=
  resolve bank bank_ok tree110 region110 (by decide +kernel)

theorem tile111 : DegreeCovered 5 ⟨⟨(5/4),(5/2)⟩,⟨0,(1/2)⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ :=
  resolve bank bank_ok tree111 region111 (by decide +kernel)

theorem tile112 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ :=
  resolve bank bank_ok tree112 region112 (by decide +kernel)

theorem tile113 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(5/8)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ :=
  resolve bank bank_ok tree113 region113 (by decide +kernel)

theorem tile114 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(11/16)⟩,⟨0,(1/4)⟩⟩ :=
  resolve bank bank_ok tree114 region114 (by decide +kernel)

theorem tile115 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(11/16),(3/4)⟩,⟨0,(1/4)⟩⟩ :=
  resolve bank bank_ok tree115 region115 (by decide +kernel)

theorem tile116 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(11/16)⟩,⟨(1/4),(1/2)⟩⟩ :=
  resolve bank bank_ok tree116 region116 (by decide +kernel)

theorem tile117 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(11/16),(3/4)⟩,⟨(1/4),(1/2)⟩⟩ :=
  resolve bank bank_ok tree117 region117 (by decide +kernel)

theorem tile118 : DegreeCovered 5 ⟨⟨(45/32),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(11/16)⟩,⟨0,(1/4)⟩⟩ :=
  resolve bank bank_ok tree118 region118 (by decide +kernel)

theorem tile119 : DegreeCovered 5 ⟨⟨(45/32),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(11/16),(3/4)⟩,⟨0,(1/4)⟩⟩ :=
  resolve bank bank_ok tree119 region119 (by decide +kernel)

theorem tile120 : DegreeCovered 5 ⟨⟨(45/32),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(11/16)⟩,⟨(1/4),(1/2)⟩⟩ :=
  resolve bank bank_ok tree120 region120 (by decide +kernel)

theorem tile121 : DegreeCovered 5 ⟨⟨(45/32),(25/16)⟩,⟨(5/8),(11/16)⟩,⟨(11/16),(3/4)⟩,⟨(1/4),(1/2)⟩⟩ :=
  resolve bank bank_ok tree121 region121 (by decide +kernel)

theorem tile122 : DegreeCovered 5 ⟨⟨(45/32),(25/16)⟩,⟨(11/16),(3/4)⟩,⟨(11/16),(3/4)⟩,⟨(1/4),(1/2)⟩⟩ :=
  resolve bank bank_ok tree122 region122 (by decide +kernel)

theorem tile123 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),1⟩⟩ :=
  resolve bank bank_ok tree123 region123 (by decide +kernel)

theorem tile124 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(5/8)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),1⟩⟩ :=
  resolve bank bank_ok tree124 region124 (by decide +kernel)

theorem tile125 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(11/16)⟩,⟨(1/2),(3/4)⟩⟩ :=
  resolve bank bank_ok tree125 region125 (by decide +kernel)

theorem tile126 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(11/16),(3/4)⟩,⟨(1/2),(3/4)⟩⟩ :=
  resolve bank bank_ok tree126 region126 (by decide +kernel)

theorem tile127 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),1⟩⟩ :=
  resolve bank bank_ok tree127 region127 (by decide +kernel)

theorem tile128 : DegreeCovered 5 ⟨⟨(45/32),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(11/16)⟩,⟨(1/2),(3/4)⟩⟩ :=
  resolve bank bank_ok tree128 region128 (by decide +kernel)

theorem tile129 : DegreeCovered 5 ⟨⟨(45/32),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(11/16),(3/4)⟩,⟨(1/2),(3/4)⟩⟩ :=
  resolve bank bank_ok tree129 region129 (by decide +kernel)

theorem tile130 : DegreeCovered 5 ⟨⟨(45/32),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(11/16)⟩,⟨(3/4),1⟩⟩ :=
  resolve bank bank_ok tree130 region130 (by decide +kernel)

theorem tile131 : DegreeCovered 5 ⟨⟨(45/32),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),1⟩⟩ :=
  resolve bank bank_ok tree131 region131 (by decide +kernel)

theorem tile132 : DegreeCovered 5 ⟨⟨(25/16),(15/8)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ :=
  resolve bank bank_ok tree132 region132 (by decide +kernel)

theorem tile133 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/4)⟩⟩ :=
  resolve bank bank_ok tree133 region133 (by decide +kernel)

theorem tile134 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨(1/4),(1/2)⟩⟩ :=
  resolve bank bank_ok tree134 region134 (by decide +kernel)

theorem tile135 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(9/16)⟩,⟨0,(1/4)⟩⟩ :=
  resolve bank bank_ok tree135 region135 (by decide +kernel)

theorem tile136 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(11/16)⟩,⟨(9/16),(5/8)⟩,⟨0,(1/4)⟩⟩ :=
  resolve bank bank_ok tree136 region136 (by decide +kernel)

theorem tile137 : DegreeCovered 5 ⟨⟨(55/32),(115/64)⟩,⟨(11/16),(3/4)⟩,⟨(9/16),(5/8)⟩,⟨0,(1/4)⟩⟩ :=
  resolve bank bank_ok tree137 region137 (by decide +kernel)

theorem tile138 : DegreeCovered 5 ⟨⟨(115/64),(15/8)⟩,⟨(11/16),(3/4)⟩,⟨(9/16),(5/8)⟩,⟨0,(1/4)⟩⟩ :=
  resolve bank bank_ok tree138 region138 (by decide +kernel)

theorem tile139 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(9/16)⟩,⟨(1/4),(1/2)⟩⟩ :=
  resolve bank bank_ok tree139 region139 (by decide +kernel)

theorem tile140 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(11/16)⟩,⟨(9/16),(5/8)⟩,⟨(1/4),(1/2)⟩⟩ :=
  resolve bank bank_ok tree140 region140 (by decide +kernel)

theorem tile141 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(11/16),(3/4)⟩,⟨(9/16),(5/8)⟩,⟨(1/4),(1/2)⟩⟩ :=
  resolve bank bank_ok tree141 region141 (by decide +kernel)

theorem tile142 : DegreeCovered 5 ⟨⟨(25/16),(15/8)⟩,⟨(1/2),(5/8)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ :=
  resolve bank bank_ok tree142 region142 (by decide +kernel)

theorem tile143 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(11/16)⟩,⟨(5/8),(11/16)⟩,⟨0,(1/4)⟩⟩ :=
  resolve bank bank_ok tree143 region143 (by decide +kernel)

theorem tile144 : DegreeCovered 5 ⟨⟨(25/16),(105/64)⟩,⟨(11/16),(3/4)⟩,⟨(5/8),(11/16)⟩,⟨0,(1/4)⟩⟩ :=
  resolve bank bank_ok tree144 region144 (by decide +kernel)

theorem tile145 : DegreeCovered 5 ⟨⟨(105/64),(55/32)⟩,⟨(11/16),(3/4)⟩,⟨(5/8),(11/16)⟩,⟨0,(1/4)⟩⟩ :=
  resolve bank bank_ok tree145 region145 (by decide +kernel)

theorem tile146 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(3/4)⟩,⟨(11/16),(3/4)⟩,⟨0,(1/4)⟩⟩ :=
  resolve bank bank_ok tree146 region146 (by decide +kernel)

theorem tile147 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(11/16)⟩,⟨(5/8),(11/16)⟩,⟨(1/4),(1/2)⟩⟩ :=
  resolve bank bank_ok tree147 region147 (by decide +kernel)

theorem tile148 : DegreeCovered 5 ⟨⟨(25/16),(105/64)⟩,⟨(11/16),(3/4)⟩,⟨(5/8),(11/16)⟩,⟨(1/4),(1/2)⟩⟩ :=
  resolve bank bank_ok tree148 region148 (by decide +kernel)

theorem tile149 : DegreeCovered 5 ⟨⟨(105/64),(55/32)⟩,⟨(11/16),(3/4)⟩,⟨(5/8),(11/16)⟩,⟨(1/4),(1/2)⟩⟩ :=
  resolve bank bank_ok tree149 region149 (by decide +kernel)

theorem tile150 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(3/4)⟩,⟨(11/16),(3/4)⟩,⟨(1/4),(1/2)⟩⟩ :=
  resolve bank bank_ok tree150 region150 (by decide +kernel)

theorem tile151 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/4)⟩⟩ :=
  resolve bank bank_ok tree151 region151 (by decide +kernel)

theorem tile152 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(1/4),(1/2)⟩⟩ :=
  resolve bank bank_ok tree152 region152 (by decide +kernel)

theorem tile153 : DegreeCovered 5 ⟨⟨(25/16),(15/8)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),1⟩⟩ :=
  resolve bank bank_ok tree153 region153 (by decide +kernel)

theorem tile154 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),(3/4)⟩⟩ :=
  resolve bank bank_ok tree154 region154 (by decide +kernel)

theorem tile155 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨(3/4),1⟩⟩ :=
  resolve bank bank_ok tree155 region155 (by decide +kernel)

theorem tile156 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(9/16)⟩,⟨(1/2),(3/4)⟩⟩ :=
  resolve bank bank_ok tree156 region156 (by decide +kernel)

theorem tile157 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(9/16),(5/8)⟩,⟨(1/2),(3/4)⟩⟩ :=
  resolve bank bank_ok tree157 region157 (by decide +kernel)

theorem tile158 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨(3/4),1⟩⟩ :=
  resolve bank bank_ok tree158 region158 (by decide +kernel)

theorem tile159 : DegreeCovered 5 ⟨⟨(25/16),(15/8)⟩,⟨(1/2),(5/8)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),1⟩⟩ :=
  resolve bank bank_ok tree159 region159 (by decide +kernel)

theorem tile160 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(11/16)⟩,⟨(1/2),(3/4)⟩⟩ :=
  resolve bank bank_ok tree160 region160 (by decide +kernel)

theorem tile161 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(3/4)⟩,⟨(11/16),(3/4)⟩,⟨(1/2),(3/4)⟩⟩ :=
  resolve bank bank_ok tree161 region161 (by decide +kernel)

theorem tile162 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),1⟩⟩ :=
  resolve bank bank_ok tree162 region162 (by decide +kernel)

theorem tile163 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),1⟩⟩ :=
  resolve bank bank_ok tree163 region163 (by decide +kernel)

theorem tile164 : DegreeCovered 5 ⟨⟨(5/4),(15/8)⟩,⟨(3/4),1⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ :=
  resolve bank bank_ok tree164 region164 (by decide +kernel)

theorem tile165 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(5/8)⟩,⟨(3/4),(7/8)⟩,⟨0,(1/2)⟩⟩ :=
  resolve bank bank_ok tree165 region165 (by decide +kernel)

theorem tile166 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨0,(1/4)⟩⟩ :=
  resolve bank bank_ok tree166 region166 (by decide +kernel)

theorem tile167 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(1/4),(1/2)⟩⟩ :=
  resolve bank bank_ok tree167 region167 (by decide +kernel)

theorem tile168 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(1/4),(1/2)⟩⟩ :=
  resolve bank bank_ok tree168 region168 (by decide +kernel)

theorem tile169 : DegreeCovered 5 ⟨⟨(45/32),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨0,(1/2)⟩⟩ :=
  resolve bank bank_ok tree169 region169 (by decide +kernel)

theorem tile170 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(3/4)⟩,⟨(7/8),1⟩,⟨0,(1/2)⟩⟩ :=
  resolve bank bank_ok tree170 region170 (by decide +kernel)

theorem tile171 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(5/8)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ :=
  resolve bank bank_ok tree171 region171 (by decide +kernel)

theorem tile172 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(11/16)⟩,⟨(3/4),(13/16)⟩,⟨(1/2),(3/4)⟩⟩ :=
  resolve bank bank_ok tree172 region172 (by decide +kernel)

theorem tile173 : DegreeCovered 5 ⟨⟨(5/4),(85/64)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(1/2),(3/4)⟩⟩ :=
  resolve bank bank_ok tree173 region173 (by decide +kernel)

theorem tile174 : DegreeCovered 5 ⟨⟨(85/64),(45/32)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(1/2),(3/4)⟩⟩ :=
  resolve bank bank_ok tree174 region174 (by decide +kernel)

theorem tile175 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(1/2),(3/4)⟩⟩ :=
  resolve bank bank_ok tree175 region175 (by decide +kernel)

theorem tile176 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(11/16)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),1⟩⟩ :=
  resolve bank bank_ok tree176 region176 (by decide +kernel)

theorem tile177 : DegreeCovered 5 ⟨⟨(5/4),(85/64)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),(7/8)⟩⟩ :=
  resolve bank bank_ok tree177 region177 (by decide +kernel)

theorem tile178 : DegreeCovered 5 ⟨⟨(5/4),(85/64)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(7/8),1⟩⟩ :=
  resolve bank bank_ok tree178 region178 (by decide +kernel)

theorem tile179 : DegreeCovered 5 ⟨⟨(85/64),(45/32)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),1⟩⟩ :=
  resolve bank bank_ok tree179 region179 (by decide +kernel)

theorem tile180 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),1⟩⟩ :=
  resolve bank bank_ok tree180 region180 (by decide +kernel)

theorem tile181 : DegreeCovered 5 ⟨⟨(45/32),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ :=
  resolve bank bank_ok tree181 region181 (by decide +kernel)

theorem tile182 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(3/4)⟩,⟨(7/8),1⟩,⟨(1/2),1⟩⟩ :=
  resolve bank bank_ok tree182 region182 (by decide +kernel)

theorem tile183 : DegreeCovered 5 ⟨⟨(25/16),(15/8)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ :=
  resolve bank bank_ok tree183 region183 (by decide +kernel)

theorem tile184 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(3/4),1⟩,⟨(3/4),1⟩,⟨0,(1/2)⟩⟩ :=
  resolve bank bank_ok tree184 region184 (by decide +kernel)

theorem tile185 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),(3/4)⟩⟩ :=
  resolve bank bank_ok tree185 region185 (by decide +kernel)

theorem tile186 : DegreeCovered 5 ⟨⟨(5/4),(85/64)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),(7/8)⟩⟩ :=
  resolve bank bank_ok tree186 region186 (by decide +kernel)

theorem tile187 : DegreeCovered 5 ⟨⟨(5/4),(85/64)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),(25/32)⟩,⟨(7/8),1⟩⟩ :=
  resolve bank bank_ok tree187 region187 (by decide +kernel)

theorem tile188 : DegreeCovered 5 ⟨⟨(5/4),(165/128)⟩,⟨(3/4),(25/32)⟩,⟨(25/32),(13/16)⟩,⟨(7/8),(15/16)⟩⟩ :=
  resolve bank bank_ok tree188 region188 (by decide +kernel)

theorem tile189 : DegreeCovered 5 ⟨⟨(5/4),(165/128)⟩,⟨(3/4),(25/32)⟩,⟨(25/32),(13/16)⟩,⟨(15/16),1⟩⟩ :=
  resolve bank bank_ok tree189 region189 (by decide +kernel)

theorem tile190 : DegreeCovered 5 ⟨⟨(165/128),(85/64)⟩,⟨(3/4),(25/32)⟩,⟨(25/32),(13/16)⟩,⟨(7/8),1⟩⟩ :=
  resolve bank bank_ok tree190 region190 (by decide +kernel)

theorem tile191 : DegreeCovered 5 ⟨⟨(5/4),(85/64)⟩,⟨(25/32),(13/16)⟩,⟨(25/32),(13/16)⟩,⟨(7/8),1⟩⟩ :=
  resolve bank bank_ok tree191 region191 (by decide +kernel)

theorem tile192 : DegreeCovered 5 ⟨⟨(85/64),(45/32)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),1⟩⟩ :=
  resolve bank bank_ok tree192 region192 (by decide +kernel)

theorem tile193 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),1⟩⟩ :=
  resolve bank bank_ok tree193 region193 (by decide +kernel)

theorem tile194 : DegreeCovered 5 ⟨⟨(5/4),(85/64)⟩,⟨(3/4),(13/16)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),(7/8)⟩⟩ :=
  resolve bank bank_ok tree194 region194 (by decide +kernel)

theorem tile195 : DegreeCovered 5 ⟨⟨(5/4),(85/64)⟩,⟨(3/4),(13/16)⟩,⟨(13/16),(7/8)⟩,⟨(7/8),1⟩⟩ :=
  resolve bank bank_ok tree195 region195 (by decide +kernel)

theorem tile196 : DegreeCovered 5 ⟨⟨(85/64),(45/32)⟩,⟨(3/4),(13/16)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),1⟩⟩ :=
  resolve bank bank_ok tree196 region196 (by decide +kernel)

theorem tile197 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(13/16),(7/8)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),1⟩⟩ :=
  resolve bank bank_ok tree197 region197 (by decide +kernel)

theorem tile198 : DegreeCovered 5 ⟨⟨(45/32),(25/16)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ :=
  resolve bank bank_ok tree198 region198 (by decide +kernel)

theorem tile199 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(7/8),1⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ :=
  resolve bank bank_ok tree199 region199 (by decide +kernel)

theorem tile200 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(3/4),1⟩,⟨(7/8),1⟩,⟨(1/2),1⟩⟩ :=
  resolve bank bank_ok tree200 region200 (by decide +kernel)

theorem tile201 : DegreeCovered 5 ⟨⟨(25/16),(15/8)⟩,⟨(3/4),1⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ :=
  resolve bank bank_ok tree201 region201 (by decide +kernel)

theorem tile202 : DegreeCovered 5 ⟨⟨(15/8),(35/16)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ :=
  resolve bank bank_ok tree202 region202 (by decide +kernel)

theorem tile203 : DegreeCovered 5 ⟨⟨(15/8),(65/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(9/16)⟩,⟨0,(1/4)⟩⟩ :=
  resolve bank bank_ok tree203 region203 (by decide +kernel)

theorem tile204 : DegreeCovered 5 ⟨⟨(15/8),(65/32)⟩,⟨(5/8),(11/16)⟩,⟨(9/16),(5/8)⟩,⟨0,(1/4)⟩⟩ :=
  resolve bank bank_ok tree204 region204 (by decide +kernel)

theorem tile205 : DegreeCovered 5 ⟨⟨(15/8),(125/64)⟩,⟨(11/16),(3/4)⟩,⟨(9/16),(5/8)⟩,⟨0,(1/4)⟩⟩ :=
  resolve bank bank_ok tree205 region205 (by decide +kernel)

theorem tile206 : DegreeCovered 5 ⟨⟨(125/64),(65/32)⟩,⟨(11/16),(3/4)⟩,⟨(9/16),(5/8)⟩,⟨0,(1/4)⟩⟩ :=
  resolve bank bank_ok tree206 region206 (by decide +kernel)

theorem tile207 : DegreeCovered 5 ⟨⟨(15/8),(65/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(9/16)⟩,⟨(1/4),(1/2)⟩⟩ :=
  resolve bank bank_ok tree207 region207 (by decide +kernel)

theorem tile208 : DegreeCovered 5 ⟨⟨(15/8),(65/32)⟩,⟨(5/8),(11/16)⟩,⟨(9/16),(5/8)⟩,⟨(1/4),(1/2)⟩⟩ :=
  resolve bank bank_ok tree208 region208 (by decide +kernel)

theorem tile209 : DegreeCovered 5 ⟨⟨(15/8),(65/32)⟩,⟨(11/16),(3/4)⟩,⟨(9/16),(5/8)⟩,⟨(1/4),(1/2)⟩⟩ :=
  resolve bank bank_ok tree209 region209 (by decide +kernel)

theorem tile210 : DegreeCovered 5 ⟨⟨(65/32),(35/16)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ :=
  resolve bank bank_ok tree210 region210 (by decide +kernel)

theorem tile211 : DegreeCovered 5 ⟨⟨(15/8),(35/16)⟩,⟨(1/2),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ :=
  resolve bank bank_ok tree211 region211 (by decide +kernel)

theorem tile212 : DegreeCovered 5 ⟨⟨(15/8),(35/16)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),1⟩⟩ :=
  resolve bank bank_ok tree212 region212 (by decide +kernel)

theorem tile213 : DegreeCovered 5 ⟨⟨(15/8),(65/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),(3/4)⟩⟩ :=
  resolve bank bank_ok tree213 region213 (by decide +kernel)

theorem tile214 : DegreeCovered 5 ⟨⟨(15/8),(65/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨(3/4),1⟩⟩ :=
  resolve bank bank_ok tree214 region214 (by decide +kernel)

theorem tile215 : DegreeCovered 5 ⟨⟨(65/32),(35/16)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),1⟩⟩ :=
  resolve bank bank_ok tree215 region215 (by decide +kernel)

theorem tile216 : DegreeCovered 5 ⟨⟨(15/8),(35/16)⟩,⟨(1/2),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),1⟩⟩ :=
  resolve bank bank_ok tree216 region216 (by decide +kernel)

theorem tile217 : DegreeCovered 5 ⟨⟨(35/16),(5/2)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ :=
  resolve bank bank_ok tree217 region217 (by decide +kernel)

theorem tile218 : DegreeCovered 5 ⟨⟨(15/8),(5/2)⟩,⟨(3/4),1⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ :=
  resolve bank bank_ok tree218 region218 (by decide +kernel)

theorem tile219 : DegreeCovered 5 ⟨⟨(15/8),(5/2)⟩,⟨(1/2),1⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ :=
  resolve bank bank_ok tree219 region219 (by decide +kernel)

theorem tile220 : DegreeCovered 5 ⟨⟨(5/2),5⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩ :=
  resolve bank bank_ok tree220 region220 (by decide +kernel)

private theorem join0 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := DegreeCovered.join _ .m tile7 tile8
private theorem join1 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := DegreeCovered.join _ .a tile6 join0
private theorem join2 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := DegreeCovered.join _ .r tile5 join1
private theorem join3 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,(1/2)⟩⟩ := DegreeCovered.join _ .s tile4 join2
private theorem join4 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := DegreeCovered.join _ .m join3 tile9
private theorem join5 : DegreeCovered 5 ⟨⟨(5/8),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := DegreeCovered.join _ .a tile3 join4
private theorem join6 : DegreeCovered 5 ⟨⟨(5/8),(5/4)⟩,⟨(1/2),1⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := DegreeCovered.join _ .r join5 tile10
private theorem join7 : DegreeCovered 5 ⟨⟨(15/16),(35/32)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨0,(1/2)⟩⟩ := DegreeCovered.join _ .m tile13 tile14
private theorem join8 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(1/8),(1/4)⟩⟩ := DegreeCovered.join _ .s tile18 tile19
private theorem join9 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨0,(1/4)⟩⟩ := DegreeCovered.join _ .m tile17 join8
private theorem join10 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨0,(1/4)⟩⟩ := DegreeCovered.join _ .a tile16 join9
private theorem join11 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨0,(1/4)⟩⟩ := DegreeCovered.join _ .r tile15 join10
private theorem join12 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨0,(1/4)⟩⟩ := DegreeCovered.join _ .s join11 tile20
private theorem join13 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(23/32)⟩,⟨(25/32),(13/16)⟩,⟨(1/4),(3/8)⟩⟩ := DegreeCovered.join _ .a tile24 tile25
private theorem join14 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(25/32),(13/16)⟩,⟨(1/4),(3/8)⟩⟩ := DegreeCovered.join _ .r join13 tile26
private theorem join15 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(1/4),(3/8)⟩⟩ := DegreeCovered.join _ .s tile23 join14
private theorem join16 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(23/32)⟩,⟨(25/32),(13/16)⟩,⟨(3/8),(1/2)⟩⟩ := DegreeCovered.join _ .a tile28 tile29
private theorem join17 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(25/32),(13/16)⟩,⟨(3/8),(1/2)⟩⟩ := DegreeCovered.join _ .r join16 tile30
private theorem join18 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(3/8),(1/2)⟩⟩ := DegreeCovered.join _ .s tile27 join17
private theorem join19 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(1/4),(1/2)⟩⟩ := DegreeCovered.join _ .m join15 join18
private theorem join20 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(1/4),(1/2)⟩⟩ := DegreeCovered.join _ .a tile22 join19
private theorem join21 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(1/4),(1/2)⟩⟩ := DegreeCovered.join _ .r tile21 join20
private theorem join22 : DegreeCovered 5 ⟨⟨(35/32),(75/64)⟩,⟨(11/16),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(1/4),(1/2)⟩⟩ := DegreeCovered.join _ .m tile32 tile33
private theorem join23 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(1/4),(1/2)⟩⟩ := DegreeCovered.join _ .m tile34 tile35
private theorem join24 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(1/4),(1/2)⟩⟩ := DegreeCovered.join _ .a join22 join23
private theorem join25 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(1/4),(1/2)⟩⟩ := DegreeCovered.join _ .r tile31 join24
private theorem join26 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨(1/4),(1/2)⟩⟩ := DegreeCovered.join _ .s join21 join25
private theorem join27 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨0,(1/2)⟩⟩ := DegreeCovered.join _ .m join12 join26
private theorem join28 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨0,(1/2)⟩⟩ := DegreeCovered.join _ .a join7 join27
private theorem join29 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨0,(1/2)⟩⟩ := DegreeCovered.join _ .r tile12 join28
private theorem join30 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),1⟩,⟨0,(1/2)⟩⟩ := DegreeCovered.join _ .s join29 tile36
private theorem join31 : DegreeCovered 5 ⟨⟨(15/16),(35/32)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .m tile38 tile39
private theorem join32 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(25/32),(13/16)⟩,⟨(1/2),(5/8)⟩⟩ := DegreeCovered.join _ .r tile43 tile44
private theorem join33 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(1/2),(5/8)⟩⟩ := DegreeCovered.join _ .s tile42 join32
private theorem join34 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(5/8),(3/4)⟩⟩ := DegreeCovered.join _ .s tile45 tile46
private theorem join35 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(1/2),(3/4)⟩⟩ := DegreeCovered.join _ .m join33 join34
private theorem join36 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(1/2),(3/4)⟩⟩ := DegreeCovered.join _ .a tile41 join35
private theorem join37 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(1/2),(3/4)⟩⟩ := DegreeCovered.join _ .r tile40 join36
private theorem join38 : DegreeCovered 5 ⟨⟨(35/32),(75/64)⟩,⟨(11/16),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(1/2),(3/4)⟩⟩ := DegreeCovered.join _ .m tile48 tile49
private theorem join39 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(1/2),(3/4)⟩⟩ := DegreeCovered.join _ .m tile50 tile51
private theorem join40 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(1/2),(3/4)⟩⟩ := DegreeCovered.join _ .a join38 join39
private theorem join41 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(1/2),(3/4)⟩⟩ := DegreeCovered.join _ .r tile47 join40
private theorem join42 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),(3/4)⟩⟩ := DegreeCovered.join _ .s join37 join41
private theorem join43 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),1⟩⟩ := DegreeCovered.join _ .m tile54 tile55
private theorem join44 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),1⟩⟩ := DegreeCovered.join _ .a tile53 join43
private theorem join45 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),1⟩⟩ := DegreeCovered.join _ .r tile52 join44
private theorem join46 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),1⟩⟩ := DegreeCovered.join _ .m tile58 tile59
private theorem join47 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),1⟩⟩ := DegreeCovered.join _ .a tile57 join46
private theorem join48 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),1⟩⟩ := DegreeCovered.join _ .r tile56 join47
private theorem join49 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),1⟩⟩ := DegreeCovered.join _ .s join45 join48
private theorem join50 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .m join42 join49
private theorem join51 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .a join31 join50
private theorem join52 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .r tile37 join51
private theorem join53 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),1⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .s join52 tile60
private theorem join54 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ := DegreeCovered.join _ .m join30 join53
private theorem join55 : DegreeCovered 5 ⟨⟨(5/8),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ := DegreeCovered.join _ .a tile11 join54
private theorem join56 : DegreeCovered 5 ⟨⟨(105/128),(55/64)⟩,⟨(13/16),(27/32)⟩,⟨(31/32),1⟩,⟨(7/8),1⟩⟩ := DegreeCovered.join _ .m tile70 tile71
private theorem join57 : DegreeCovered 5 ⟨⟨(25/32),(55/64)⟩,⟨(13/16),(27/32)⟩,⟨(31/32),1⟩,⟨(7/8),1⟩⟩ := DegreeCovered.join _ .a tile69 join56
private theorem join58 : DegreeCovered 5 ⟨⟨(25/32),(55/64)⟩,⟨(13/16),(7/8)⟩,⟨(31/32),1⟩,⟨(7/8),1⟩⟩ := DegreeCovered.join _ .r join57 tile72
private theorem join59 : DegreeCovered 5 ⟨⟨(25/32),(55/64)⟩,⟨(13/16),(7/8)⟩,⟨(15/16),1⟩,⟨(7/8),1⟩⟩ := DegreeCovered.join _ .s tile68 join58
private theorem join60 : DegreeCovered 5 ⟨⟨(25/32),(55/64)⟩,⟨(13/16),(7/8)⟩,⟨(15/16),1⟩,⟨(3/4),1⟩⟩ := DegreeCovered.join _ .m tile67 join59
private theorem join61 : DegreeCovered 5 ⟨⟨(55/64),(115/128)⟩,⟨(27/32),(7/8)⟩,⟨(31/32),1⟩,⟨(15/16),1⟩⟩ := DegreeCovered.join _ .s tile77 tile78
private theorem join62 : DegreeCovered 5 ⟨⟨(55/64),(115/128)⟩,⟨(27/32),(7/8)⟩,⟨(31/32),1⟩,⟨(7/8),1⟩⟩ := DegreeCovered.join _ .m tile76 join61
private theorem join63 : DegreeCovered 5 ⟨⟨(55/64),(15/16)⟩,⟨(27/32),(7/8)⟩,⟨(31/32),1⟩,⟨(7/8),1⟩⟩ := DegreeCovered.join _ .a join62 tile79
private theorem join64 : DegreeCovered 5 ⟨⟨(55/64),(15/16)⟩,⟨(13/16),(7/8)⟩,⟨(31/32),1⟩,⟨(7/8),1⟩⟩ := DegreeCovered.join _ .r tile75 join63
private theorem join65 : DegreeCovered 5 ⟨⟨(55/64),(15/16)⟩,⟨(13/16),(7/8)⟩,⟨(15/16),1⟩,⟨(7/8),1⟩⟩ := DegreeCovered.join _ .s tile74 join64
private theorem join66 : DegreeCovered 5 ⟨⟨(55/64),(15/16)⟩,⟨(13/16),(7/8)⟩,⟨(15/16),1⟩,⟨(3/4),1⟩⟩ := DegreeCovered.join _ .m tile73 join65
private theorem join67 : DegreeCovered 5 ⟨⟨(25/32),(15/16)⟩,⟨(13/16),(7/8)⟩,⟨(15/16),1⟩,⟨(3/4),1⟩⟩ := DegreeCovered.join _ .a join60 join66
private theorem join68 : DegreeCovered 5 ⟨⟨(25/32),(15/16)⟩,⟨(3/4),(7/8)⟩,⟨(15/16),1⟩,⟨(3/4),1⟩⟩ := DegreeCovered.join _ .r tile66 join67
private theorem join69 : DegreeCovered 5 ⟨⟨(25/32),(15/16)⟩,⟨(3/4),(7/8)⟩,⟨(7/8),1⟩,⟨(3/4),1⟩⟩ := DegreeCovered.join _ .s tile65 join68
private theorem join70 : DegreeCovered 5 ⟨⟨(25/32),(15/16)⟩,⟨(3/4),(7/8)⟩,⟨(7/8),1⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .m tile64 join69
private theorem join71 : DegreeCovered 5 ⟨⟨(5/8),(15/16)⟩,⟨(3/4),(7/8)⟩,⟨(7/8),1⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .a tile63 join70
private theorem join72 : DegreeCovered 5 ⟨⟨(25/32),(15/16)⟩,⟨(7/8),1⟩,⟨(15/16),1⟩,⟨(3/4),1⟩⟩ := DegreeCovered.join _ .r tile83 tile84
private theorem join73 : DegreeCovered 5 ⟨⟨(25/32),(15/16)⟩,⟨(7/8),1⟩,⟨(7/8),1⟩,⟨(3/4),1⟩⟩ := DegreeCovered.join _ .s tile82 join72
private theorem join74 : DegreeCovered 5 ⟨⟨(25/32),(15/16)⟩,⟨(7/8),1⟩,⟨(7/8),1⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .m tile81 join73
private theorem join75 : DegreeCovered 5 ⟨⟨(5/8),(15/16)⟩,⟨(7/8),1⟩,⟨(7/8),1⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .a tile80 join74
private theorem join76 : DegreeCovered 5 ⟨⟨(5/8),(15/16)⟩,⟨(3/4),1⟩,⟨(7/8),1⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .r join71 join75
private theorem join77 : DegreeCovered 5 ⟨⟨(5/8),(15/16)⟩,⟨(3/4),1⟩,⟨(3/4),1⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .s tile62 join76
private theorem join78 : DegreeCovered 5 ⟨⟨(5/8),(15/16)⟩,⟨(3/4),1⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ := DegreeCovered.join _ .m tile61 join77
private theorem join79 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),1⟩⟩ := DegreeCovered.join _ .m tile89 tile90
private theorem join80 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),1⟩⟩ := DegreeCovered.join _ .a tile88 join79
private theorem join81 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),1⟩⟩ := DegreeCovered.join _ .r join80 tile91
private theorem join82 : DegreeCovered 5 ⟨⟨(35/32),(75/64)⟩,⟨(3/4),(13/16)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),1⟩⟩ := DegreeCovered.join _ .m tile92 tile93
private theorem join83 : DegreeCovered 5 ⟨⟨(75/64),(155/128)⟩,⟨(3/4),(25/32)⟩,⟨(13/16),(27/32)⟩,⟨(7/8),1⟩⟩ := DegreeCovered.join _ .m tile95 tile96
private theorem join84 : DegreeCovered 5 ⟨⟨(155/128),(5/4)⟩,⟨(3/4),(25/32)⟩,⟨(13/16),(27/32)⟩,⟨(7/8),1⟩⟩ := DegreeCovered.join _ .m tile97 tile98
private theorem join85 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(3/4),(25/32)⟩,⟨(13/16),(27/32)⟩,⟨(7/8),1⟩⟩ := DegreeCovered.join _ .a join83 join84
private theorem join86 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(3/4),(13/16)⟩,⟨(13/16),(27/32)⟩,⟨(7/8),1⟩⟩ := DegreeCovered.join _ .r join85 tile99
private theorem join87 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(3/4),(13/16)⟩,⟨(13/16),(7/8)⟩,⟨(7/8),1⟩⟩ := DegreeCovered.join _ .s join86 tile100
private theorem join88 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(3/4),(13/16)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),1⟩⟩ := DegreeCovered.join _ .m tile94 join87
private theorem join89 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(3/4),(13/16)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),1⟩⟩ := DegreeCovered.join _ .a join82 join88
private theorem join90 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(3/4),(7/8)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),1⟩⟩ := DegreeCovered.join _ .r join89 tile101
private theorem join91 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),1⟩⟩ := DegreeCovered.join _ .s join81 join90
private theorem join92 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .m tile87 join91
private theorem join93 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .a tile86 join92
private theorem join94 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(3/4),1⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .r join93 tile102
private theorem join95 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(3/4),1⟩,⟨(3/4),1⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .s join94 tile103
private theorem join96 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(3/4),1⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ := DegreeCovered.join _ .m tile85 join95
private theorem join97 : DegreeCovered 5 ⟨⟨(5/8),(5/4)⟩,⟨(3/4),1⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ := DegreeCovered.join _ .a join78 join96
private theorem join98 : DegreeCovered 5 ⟨⟨(5/8),(5/4)⟩,⟨(1/2),1⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ := DegreeCovered.join _ .r join55 join97
private theorem join99 : DegreeCovered 5 ⟨⟨(5/8),(5/4)⟩,⟨(1/2),1⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := DegreeCovered.join _ .s join6 join98
private theorem join100 : DegreeCovered 5 ⟨⟨0,(5/4)⟩,⟨(1/2),1⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := DegreeCovered.join _ .a tile2 join99
private theorem join101 : DegreeCovered 5 ⟨⟨0,(5/4)⟩,⟨0,1⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := DegreeCovered.join _ .r tile1 join100
private theorem join102 : DegreeCovered 5 ⟨⟨0,(5/4)⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩ := DegreeCovered.join _ .s tile0 join101
private theorem join103 : DegreeCovered 5 ⟨⟨(15/8),(35/16)⟩,⟨(1/2),(3/4)⟩,⟨(1/4),(1/2)⟩,⟨0,1⟩⟩ := DegreeCovered.join _ .m tile107 tile108
private theorem join104 : DegreeCovered 5 ⟨⟨(15/8),(5/2)⟩,⟨(1/2),(3/4)⟩,⟨(1/4),(1/2)⟩,⟨0,1⟩⟩ := DegreeCovered.join _ .a join103 tile109
private theorem join105 : DegreeCovered 5 ⟨⟨(15/8),(5/2)⟩,⟨(1/2),1⟩,⟨(1/4),(1/2)⟩,⟨0,1⟩⟩ := DegreeCovered.join _ .r join104 tile110
private theorem join106 : DegreeCovered 5 ⟨⟨(15/8),(5/2)⟩,⟨(1/2),1⟩,⟨0,(1/2)⟩,⟨0,1⟩⟩ := DegreeCovered.join _ .s tile106 join105
private theorem join107 : DegreeCovered 5 ⟨⟨(5/4),(5/2)⟩,⟨(1/2),1⟩,⟨0,(1/2)⟩,⟨0,1⟩⟩ := DegreeCovered.join _ .a tile105 join106
private theorem join108 : DegreeCovered 5 ⟨⟨(5/4),(5/2)⟩,⟨0,1⟩,⟨0,(1/2)⟩,⟨0,1⟩⟩ := DegreeCovered.join _ .r tile104 join107
private theorem join109 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/4)⟩⟩ := DegreeCovered.join _ .s tile114 tile115
private theorem join110 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(1/4),(1/2)⟩⟩ := DegreeCovered.join _ .s tile116 tile117
private theorem join111 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := DegreeCovered.join _ .m join109 join110
private theorem join112 : DegreeCovered 5 ⟨⟨(45/32),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/4)⟩⟩ := DegreeCovered.join _ .s tile118 tile119
private theorem join113 : DegreeCovered 5 ⟨⟨(45/32),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(11/16),(3/4)⟩,⟨(1/4),(1/2)⟩⟩ := DegreeCovered.join _ .r tile121 tile122
private theorem join114 : DegreeCovered 5 ⟨⟨(45/32),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(1/4),(1/2)⟩⟩ := DegreeCovered.join _ .s tile120 join113
private theorem join115 : DegreeCovered 5 ⟨⟨(45/32),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := DegreeCovered.join _ .m join112 join114
private theorem join116 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := DegreeCovered.join _ .a join111 join115
private theorem join117 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := DegreeCovered.join _ .r tile113 join116
private theorem join118 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,(1/2)⟩⟩ := DegreeCovered.join _ .s tile112 join117
private theorem join119 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(3/4)⟩⟩ := DegreeCovered.join _ .s tile125 tile126
private theorem join120 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .m join119 tile127
private theorem join121 : DegreeCovered 5 ⟨⟨(45/32),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(3/4)⟩⟩ := DegreeCovered.join _ .s tile128 tile129
private theorem join122 : DegreeCovered 5 ⟨⟨(45/32),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),1⟩⟩ := DegreeCovered.join _ .s tile130 tile131
private theorem join123 : DegreeCovered 5 ⟨⟨(45/32),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .m join121 join122
private theorem join124 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .a join120 join123
private theorem join125 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .r tile124 join124
private theorem join126 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .s tile123 join125
private theorem join127 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := DegreeCovered.join _ .m join118 join126
private theorem join128 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ := DegreeCovered.join _ .m tile133 tile134
private theorem join129 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(11/16),(3/4)⟩,⟨(9/16),(5/8)⟩,⟨0,(1/4)⟩⟩ := DegreeCovered.join _ .a tile137 tile138
private theorem join130 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(9/16),(5/8)⟩,⟨0,(1/4)⟩⟩ := DegreeCovered.join _ .r tile136 join129
private theorem join131 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/4)⟩⟩ := DegreeCovered.join _ .s tile135 join130
private theorem join132 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(9/16),(5/8)⟩,⟨(1/4),(1/2)⟩⟩ := DegreeCovered.join _ .r tile140 tile141
private theorem join133 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨(1/4),(1/2)⟩⟩ := DegreeCovered.join _ .s tile139 join132
private theorem join134 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ := DegreeCovered.join _ .m join131 join133
private theorem join135 : DegreeCovered 5 ⟨⟨(25/16),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ := DegreeCovered.join _ .a join128 join134
private theorem join136 : DegreeCovered 5 ⟨⟨(25/16),(15/8)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ := DegreeCovered.join _ .r tile132 join135
private theorem join137 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(11/16),(3/4)⟩,⟨(5/8),(11/16)⟩,⟨0,(1/4)⟩⟩ := DegreeCovered.join _ .a tile144 tile145
private theorem join138 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(11/16)⟩,⟨0,(1/4)⟩⟩ := DegreeCovered.join _ .r tile143 join137
private theorem join139 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/4)⟩⟩ := DegreeCovered.join _ .s join138 tile146
private theorem join140 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(11/16),(3/4)⟩,⟨(5/8),(11/16)⟩,⟨(1/4),(1/2)⟩⟩ := DegreeCovered.join _ .a tile148 tile149
private theorem join141 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(11/16)⟩,⟨(1/4),(1/2)⟩⟩ := DegreeCovered.join _ .r tile147 join140
private theorem join142 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(1/4),(1/2)⟩⟩ := DegreeCovered.join _ .s join141 tile150
private theorem join143 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := DegreeCovered.join _ .m join139 join142
private theorem join144 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := DegreeCovered.join _ .m tile151 tile152
private theorem join145 : DegreeCovered 5 ⟨⟨(25/16),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := DegreeCovered.join _ .a join143 join144
private theorem join146 : DegreeCovered 5 ⟨⟨(25/16),(15/8)⟩,⟨(1/2),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := DegreeCovered.join _ .r tile142 join145
private theorem join147 : DegreeCovered 5 ⟨⟨(25/16),(15/8)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,(1/2)⟩⟩ := DegreeCovered.join _ .s join136 join146
private theorem join148 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .m tile154 tile155
private theorem join149 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),(3/4)⟩⟩ := DegreeCovered.join _ .s tile156 tile157
private theorem join150 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .m join149 tile158
private theorem join151 : DegreeCovered 5 ⟨⟨(25/16),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .a join148 join150
private theorem join152 : DegreeCovered 5 ⟨⟨(25/16),(15/8)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .r tile153 join151
private theorem join153 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(3/4)⟩⟩ := DegreeCovered.join _ .s tile160 tile161
private theorem join154 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .m join153 tile162
private theorem join155 : DegreeCovered 5 ⟨⟨(25/16),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .a join154 tile163
private theorem join156 : DegreeCovered 5 ⟨⟨(25/16),(15/8)⟩,⟨(1/2),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .r tile159 join155
private theorem join157 : DegreeCovered 5 ⟨⟨(25/16),(15/8)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .s join152 join156
private theorem join158 : DegreeCovered 5 ⟨⟨(25/16),(15/8)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := DegreeCovered.join _ .m join147 join157
private theorem join159 : DegreeCovered 5 ⟨⟨(5/4),(15/8)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := DegreeCovered.join _ .a join127 join158
private theorem join160 : DegreeCovered 5 ⟨⟨(5/4),(15/8)⟩,⟨(1/2),1⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := DegreeCovered.join _ .r join159 tile164
private theorem join161 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨(1/4),(1/2)⟩⟩ := DegreeCovered.join _ .s tile167 tile168
private theorem join162 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨0,(1/2)⟩⟩ := DegreeCovered.join _ .m tile166 join161
private theorem join163 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨0,(1/2)⟩⟩ := DegreeCovered.join _ .a join162 tile169
private theorem join164 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨0,(1/2)⟩⟩ := DegreeCovered.join _ .r tile165 join163
private theorem join165 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),1⟩,⟨0,(1/2)⟩⟩ := DegreeCovered.join _ .s join164 tile170
private theorem join166 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(1/2),(3/4)⟩⟩ := DegreeCovered.join _ .a tile173 tile174
private theorem join167 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(1/2),(3/4)⟩⟩ := DegreeCovered.join _ .r tile172 join166
private theorem join168 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),(3/4)⟩⟩ := DegreeCovered.join _ .s join167 tile175
private theorem join169 : DegreeCovered 5 ⟨⟨(5/4),(85/64)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),1⟩⟩ := DegreeCovered.join _ .m tile177 tile178
private theorem join170 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),1⟩⟩ := DegreeCovered.join _ .a join169 tile179
private theorem join171 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),1⟩⟩ := DegreeCovered.join _ .r tile176 join170
private theorem join172 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),1⟩⟩ := DegreeCovered.join _ .s join171 tile180
private theorem join173 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .m join168 join172
private theorem join174 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .a join173 tile181
private theorem join175 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .r tile171 join174
private theorem join176 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),1⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .s join175 tile182
private theorem join177 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ := DegreeCovered.join _ .m join165 join176
private theorem join178 : DegreeCovered 5 ⟨⟨(5/4),(15/8)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ := DegreeCovered.join _ .a join177 tile183
private theorem join179 : DegreeCovered 5 ⟨⟨(5/4),(165/128)⟩,⟨(3/4),(25/32)⟩,⟨(25/32),(13/16)⟩,⟨(7/8),1⟩⟩ := DegreeCovered.join _ .m tile188 tile189
private theorem join180 : DegreeCovered 5 ⟨⟨(5/4),(85/64)⟩,⟨(3/4),(25/32)⟩,⟨(25/32),(13/16)⟩,⟨(7/8),1⟩⟩ := DegreeCovered.join _ .a join179 tile190
private theorem join181 : DegreeCovered 5 ⟨⟨(5/4),(85/64)⟩,⟨(3/4),(13/16)⟩,⟨(25/32),(13/16)⟩,⟨(7/8),1⟩⟩ := DegreeCovered.join _ .r join180 tile191
private theorem join182 : DegreeCovered 5 ⟨⟨(5/4),(85/64)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),(13/16)⟩,⟨(7/8),1⟩⟩ := DegreeCovered.join _ .s tile187 join181
private theorem join183 : DegreeCovered 5 ⟨⟨(5/4),(85/64)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),1⟩⟩ := DegreeCovered.join _ .m tile186 join182
private theorem join184 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),1⟩⟩ := DegreeCovered.join _ .a join183 tile192
private theorem join185 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),1⟩⟩ := DegreeCovered.join _ .r join184 tile193
private theorem join186 : DegreeCovered 5 ⟨⟨(5/4),(85/64)⟩,⟨(3/4),(13/16)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),1⟩⟩ := DegreeCovered.join _ .m tile194 tile195
private theorem join187 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(3/4),(13/16)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),1⟩⟩ := DegreeCovered.join _ .a join186 tile196
private theorem join188 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(3/4),(7/8)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),1⟩⟩ := DegreeCovered.join _ .r join187 tile197
private theorem join189 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),1⟩⟩ := DegreeCovered.join _ .s join185 join188
private theorem join190 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .m tile185 join189
private theorem join191 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .a join190 tile198
private theorem join192 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(3/4),1⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .r join191 tile199
private theorem join193 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(3/4),1⟩,⟨(3/4),1⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .s join192 tile200
private theorem join194 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(3/4),1⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ := DegreeCovered.join _ .m tile184 join193
private theorem join195 : DegreeCovered 5 ⟨⟨(5/4),(15/8)⟩,⟨(3/4),1⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ := DegreeCovered.join _ .a join194 tile201
private theorem join196 : DegreeCovered 5 ⟨⟨(5/4),(15/8)⟩,⟨(1/2),1⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ := DegreeCovered.join _ .r join178 join195
private theorem join197 : DegreeCovered 5 ⟨⟨(5/4),(15/8)⟩,⟨(1/2),1⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := DegreeCovered.join _ .s join160 join196
private theorem join198 : DegreeCovered 5 ⟨⟨(15/8),(65/32)⟩,⟨(11/16),(3/4)⟩,⟨(9/16),(5/8)⟩,⟨0,(1/4)⟩⟩ := DegreeCovered.join _ .a tile205 tile206
private theorem join199 : DegreeCovered 5 ⟨⟨(15/8),(65/32)⟩,⟨(5/8),(3/4)⟩,⟨(9/16),(5/8)⟩,⟨0,(1/4)⟩⟩ := DegreeCovered.join _ .r tile204 join198
private theorem join200 : DegreeCovered 5 ⟨⟨(15/8),(65/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/4)⟩⟩ := DegreeCovered.join _ .s tile203 join199
private theorem join201 : DegreeCovered 5 ⟨⟨(15/8),(65/32)⟩,⟨(5/8),(3/4)⟩,⟨(9/16),(5/8)⟩,⟨(1/4),(1/2)⟩⟩ := DegreeCovered.join _ .r tile208 tile209
private theorem join202 : DegreeCovered 5 ⟨⟨(15/8),(65/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨(1/4),(1/2)⟩⟩ := DegreeCovered.join _ .s tile207 join201
private theorem join203 : DegreeCovered 5 ⟨⟨(15/8),(65/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ := DegreeCovered.join _ .m join200 join202
private theorem join204 : DegreeCovered 5 ⟨⟨(15/8),(35/16)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ := DegreeCovered.join _ .a join203 tile210
private theorem join205 : DegreeCovered 5 ⟨⟨(15/8),(35/16)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ := DegreeCovered.join _ .r tile202 join204
private theorem join206 : DegreeCovered 5 ⟨⟨(15/8),(35/16)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,(1/2)⟩⟩ := DegreeCovered.join _ .s join205 tile211
private theorem join207 : DegreeCovered 5 ⟨⟨(15/8),(65/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .m tile213 tile214
private theorem join208 : DegreeCovered 5 ⟨⟨(15/8),(35/16)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .a join207 tile215
private theorem join209 : DegreeCovered 5 ⟨⟨(15/8),(35/16)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .r tile212 join208
private theorem join210 : DegreeCovered 5 ⟨⟨(15/8),(35/16)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),1⟩⟩ := DegreeCovered.join _ .s join209 tile216
private theorem join211 : DegreeCovered 5 ⟨⟨(15/8),(35/16)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := DegreeCovered.join _ .m join206 join210
private theorem join212 : DegreeCovered 5 ⟨⟨(15/8),(5/2)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := DegreeCovered.join _ .a join211 tile217
private theorem join213 : DegreeCovered 5 ⟨⟨(15/8),(5/2)⟩,⟨(1/2),1⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := DegreeCovered.join _ .r join212 tile218
private theorem join214 : DegreeCovered 5 ⟨⟨(15/8),(5/2)⟩,⟨(1/2),1⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := DegreeCovered.join _ .s join213 tile219
private theorem join215 : DegreeCovered 5 ⟨⟨(5/4),(5/2)⟩,⟨(1/2),1⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := DegreeCovered.join _ .a join197 join214
private theorem join216 : DegreeCovered 5 ⟨⟨(5/4),(5/2)⟩,⟨0,1⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := DegreeCovered.join _ .r tile111 join215
private theorem join217 : DegreeCovered 5 ⟨⟨(5/4),(5/2)⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩ := DegreeCovered.join _ .s join108 join216
private theorem join218 : DegreeCovered 5 ⟨⟨0,(5/2)⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩ := DegreeCovered.join _ .a join102 join217
private theorem join219 : DegreeCovered 5 ⟨⟨0,5⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩ := DegreeCovered.join _ .a join218 tile220

theorem covered : DegreeCovered 5 inner := join219

end Borcea.LowDegreeCover.FastSix
