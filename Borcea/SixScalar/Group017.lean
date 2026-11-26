import Borcea.LowDegreeGeneralInputs
import Borcea.Degree6Ordinary.Table
import Borcea.SixScalar.PackedTables

namespace Borcea.LowDegreeCover.SixScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem joinChecked (b : Cell) (ax : Axis) {l r : Cell}
    (hl : DegreeCovered 5 l) (hr : DegreeCovered 5 r)
    (el : b.halve Interval.left ax = l) (er : b.halve Interval.right ax = r) :
    DegreeCovered 5 b := DegreeCovered.join b ax (el.symm ▸ hl) (er.symm ▸ hr)

private def tile77part2Tree : Tree := lowDegreeTree%
  "5961418887179 5377303334923 a 5377303334923 r 5961418887184 5970008969232 5970008969232 5970008969232 r s m 5377303334923 5377303334928 s 5978598903824 5978598903824 5978598903824 r s m a 5961418887179 5970008969227 5970008969232 s m 5377303334923 5978598903819 5978598903824 s m a r s"

private theorem tile77part2 : DegreeCovered 5 ⟨⟨(55/64),(225/256)⟩,⟨(27/32),(55/64)⟩,⟨(31/32),(63/64)⟩,⟨(15/16),(31/32)⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile77part2Tree _ (by decide +kernel)

private def tile77part4Tree : Tree := lowDegreeTree%
  "5987188809739 5987188809744 s 6116037861392 6116037861392 6116037861392 r s m 5995778744331 5995778744336 s 6004368711696 6004368711691 r 6004368711696 6004368711696 r s m a 5987188809739 6116037861387 6116037861392 s m 5995778744331 6004368711691 6004368711696 6004368711696 r s m a r"

private theorem tile77part4 : DegreeCovered 5 ⟨⟨(55/64),(225/256)⟩,⟨(27/32),(55/64)⟩,⟨(31/32),(125/128)⟩,⟨(31/32),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile77part4Tree _ (by decide +kernel)

private def tile77part6Tree : Tree := lowDegreeTree%
  "5987188809744 5987188809744 r 5987188809744 5987188809744 r s 6116037861392 6116037861392 r 6124627795984 6116037861392 a 6124627795984 6116037861392 a r s m 5995778744336 5995778744336 r 6201937174544 4399108 a 5995778744336 r s 6141807665168 6004368711696 a 6004368711696 r 6141807665168 4431876 a 6141807665168 6004368711696 a r s m a"

private theorem tile77part6 : DegreeCovered 5 ⟨⟨(55/64),(225/256)⟩,⟨(27/32),(109/128)⟩,⟨(125/128),(63/64)⟩,⟨(31/32),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile77part6Tree _ (by decide +kernel)

private def tile77part7Tree : Tree := lowDegreeTree%
  "5987188809744 5987188809744 5987188809744 r s 6116037861392 6116037861392 r 6116037861392 6116037861392 r s m 5995778744336 5995778744336 5995778744336 r s 6004368711696 6004368711696 r 6141807665168 6004368711696 a 6004368711696 r s m a"

private theorem tile77part7 : DegreeCovered 5 ⟨⟨(55/64),(225/256)⟩,⟨(109/128),(55/64)⟩,⟨(125/128),(63/64)⟩,⟨(31/32),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile77part7Tree _ (by decide +kernel)

private theorem tile77part5 : DegreeCovered 5 ⟨⟨(55/64),(225/256)⟩,⟨(27/32),(55/64)⟩,⟨(125/128),(63/64)⟩,⟨(31/32),1⟩⟩ :=
  joinChecked _ .r tile77part6 tile77part7 (by decide +kernel) (by decide +kernel)

private theorem tile77part3 : DegreeCovered 5 ⟨⟨(55/64),(225/256)⟩,⟨(27/32),(55/64)⟩,⟨(31/32),(63/64)⟩,⟨(31/32),1⟩⟩ :=
  joinChecked _ .s tile77part4 tile77part5 (by decide +kernel) (by decide +kernel)

private theorem tile77part1 : DegreeCovered 5 ⟨⟨(55/64),(225/256)⟩,⟨(27/32),(55/64)⟩,⟨(31/32),(63/64)⟩,⟨(15/16),1⟩⟩ :=
  joinChecked _ .m tile77part2 tile77part3 (by decide +kernel) (by decide +kernel)

private def tile77part9Tree : Tree := lowDegreeTree%
  "6012958494736 5111015362571 6210527137803 4427780 s m a 5111015362571 r 6012958494731 6012958494736 s 6038728445968 6038728445968 r 4427780 6038728445968 r s m 4280324 a 6012958494736 6038728445968 6038728445968 s m 5111015362576 6210527137808 4427780 s m a r s"

private theorem tile77part9 : DegreeCovered 5 ⟨⟨(225/256),(115/128)⟩,⟨(27/32),(55/64)⟩,⟨(31/32),(63/64)⟩,⟨(15/16),(31/32)⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile77part9Tree _ (by decide +kernel)

private def tile77part11Tree : Tree := lowDegreeTree%
  "5952829071376 5952829071376 5952829071376 r s 6021548580880 6021548580880 r 6021548580880 6021548580880 r s m 5385893388304 4399108 s 6030138515472 6030138515472 r 4431876 s m a 5952829071376 6021548580880 6021548580880 6021548580880 r s m 5385893388299 5385893388304 s 6030138515472 6030138515472 6030138515472 r s m a r"

private theorem tile77part11 : DegreeCovered 5 ⟨⟨(225/256),(115/128)⟩,⟨(27/32),(55/64)⟩,⟨(31/32),(125/128)⟩,⟨(31/32),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile77part11Tree _ (by decide +kernel)

private def tile77part12Tree : Tree := lowDegreeTree%
  "5952829071376 5952829071376 r 4399108 5952829071376 r s 4431876 4431876 a 6219117076496 4431876 a r 4431876 4431876 4431876 a r s m 4399108 a 5952829071376 5952829071376 r 5952829071376 5952829071376 r s 6021548580880 6021548580880 r 6219117076496 4431876 a 6219117076496 4431876 a r s m 4399108 5385893388304 r 4399108 s 4431876 6030138515472 r 4431876 s m a r"

private theorem tile77part12 : DegreeCovered 5 ⟨⟨(225/256),(115/128)⟩,⟨(27/32),(55/64)⟩,⟨(125/128),(63/64)⟩,⟨(31/32),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile77part12Tree _ (by decide +kernel)

private theorem tile77part10 : DegreeCovered 5 ⟨⟨(225/256),(115/128)⟩,⟨(27/32),(55/64)⟩,⟨(31/32),(63/64)⟩,⟨(31/32),1⟩⟩ :=
  joinChecked _ .s tile77part11 tile77part12 (by decide +kernel) (by decide +kernel)

private theorem tile77part8 : DegreeCovered 5 ⟨⟨(225/256),(115/128)⟩,⟨(27/32),(55/64)⟩,⟨(31/32),(63/64)⟩,⟨(15/16),1⟩⟩ :=
  joinChecked _ .m tile77part9 tile77part10 (by decide +kernel) (by decide +kernel)

private theorem tile77part0 : DegreeCovered 5 ⟨⟨(55/64),(115/128)⟩,⟨(27/32),(55/64)⟩,⟨(31/32),(63/64)⟩,⟨(15/16),1⟩⟩ :=
  joinChecked _ .a tile77part1 tile77part8 (by decide +kernel) (by decide +kernel)

private def tile77part14Tree : Tree := lowDegreeTree%
  "5377303334923 5961418887179 5377303334928 a 5377303334923 r s 5987188809739 5995778744336 a 5995778744331 r 5987188809739 5987188809744 s 6116037861392 6116037861392 6116037861392 r s m 5995778744331 5995778744336 s 6004368711696 6004368711696 r 6004368711696 6004368711696 r s m a 5987188809744 6116037861387 6116037861392 s m 5995778744336 6004368711696 6004368711696 6004368711696 r s m a r s m"

private theorem tile77part14 : DegreeCovered 5 ⟨⟨(55/64),(225/256)⟩,⟨(55/64),(7/8)⟩,⟨(31/32),(63/64)⟩,⟨(15/16),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile77part14Tree _ (by decide +kernel)

private def tile77part16Tree : Tree := lowDegreeTree%
  "5111015362571 6012958494736 5111015362576 a 6012958494731 5111015362571 a r s"

private theorem tile77part16 : DegreeCovered 5 ⟨⟨(225/256),(115/128)⟩,⟨(55/64),(7/8)⟩,⟨(31/32),(63/64)⟩,⟨(15/16),(31/32)⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile77part16Tree _ (by decide +kernel)

private def tile77part17Tree : Tree := lowDegreeTree%
  "5952829071371 6021548580875 6021548580880 s m 5385893388299 6030138515467 6030138515472 s m a 5952829071371 5385893388299 a r 5952829071376 5952829071376 5952829071376 r s 6021548580880 6021548580880 r 6021548580880 6021548580880 r s m 5385893388304 5385893388304 5385893388304 r s 6030138515472 6030138515472 r 6030138515472 6030138515472 r s m a 5952829071376 6021548580880 6021548580880 6021548580880 r s m 5385893388299 5385893388304 s 6030138515472 6030138515472 6030138515472 r s m a r s"

private theorem tile77part17 : DegreeCovered 5 ⟨⟨(225/256),(115/128)⟩,⟨(55/64),(7/8)⟩,⟨(31/32),(63/64)⟩,⟨(31/32),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile77part17Tree _ (by decide +kernel)

private theorem tile77part15 : DegreeCovered 5 ⟨⟨(225/256),(115/128)⟩,⟨(55/64),(7/8)⟩,⟨(31/32),(63/64)⟩,⟨(15/16),1⟩⟩ :=
  joinChecked _ .m tile77part16 tile77part17 (by decide +kernel) (by decide +kernel)

private theorem tile77part13 : DegreeCovered 5 ⟨⟨(55/64),(115/128)⟩,⟨(55/64),(7/8)⟩,⟨(31/32),(63/64)⟩,⟨(15/16),1⟩⟩ :=
  joinChecked _ .a tile77part14 tile77part15 (by decide +kernel) (by decide +kernel)

theorem tile77 : DegreeCovered 5 ⟨⟨(55/64),(115/128)⟩,⟨(27/32),(7/8)⟩,⟨(31/32),(63/64)⟩,⟨(15/16),1⟩⟩ :=
  joinChecked _ .r tile77part0 tile77part13 (by decide +kernel) (by decide +kernel)

private def tile78part4Tree : Tree := lowDegreeTree%
  "5961418887184 5961418887184 r 5961418887184 5961418887184 r s 5970008969232 5970008969232 r 6133217726480 4427780 a 6133217726480 5970008969232 a r s m 5377303334928 5377303334928 r 4280324 5377303334928 r s 5978598903824 5978598903824 r 4427780 4427780 4427780 a r s m a"

private theorem tile78part4 : DegreeCovered 5 ⟨⟨(55/64),(225/256)⟩,⟨(27/32),(109/128)⟩,⟨(63/64),(127/128)⟩,⟨(15/16),(31/32)⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile78part4Tree _ (by decide +kernel)

private def tile78part5Tree : Tree := lowDegreeTree%
  "5961418887184 5961418887184 5961418887184 r s 5970008969232 5970008969232 r 5970008969232 5970008969232 r s m 5377303334928 5377303334928 5377303334928 r s 5978598903824 5978598903824 r 5978598903824 5978598903824 r s m a"

private theorem tile78part5 : DegreeCovered 5 ⟨⟨(55/64),(225/256)⟩,⟨(109/128),(55/64)⟩,⟨(63/64),(127/128)⟩,⟨(15/16),(31/32)⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile78part5Tree _ (by decide +kernel)

private theorem tile78part3 : DegreeCovered 5 ⟨⟨(55/64),(225/256)⟩,⟨(27/32),(55/64)⟩,⟨(63/64),(127/128)⟩,⟨(15/16),(31/32)⟩⟩ :=
  joinChecked _ .r tile78part4 tile78part5 (by decide +kernel) (by decide +kernel)

private def tile78part7Tree : Tree := lowDegreeTree%
  "4280324 4280324 a 5961418887184 r 4280324 4280324 4280324 a r s 4427780 4427780 a 6133217726480 4427780 a r 4427780 4427780 4427780 a r s m 4280324 a"

private theorem tile78part7 : DegreeCovered 5 ⟨⟨(55/64),(225/256)⟩,⟨(27/32),(109/128)⟩,⟨(127/128),1⟩,⟨(15/16),(31/32)⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile78part7Tree _ (by decide +kernel)

private def tile78part8Tree : Tree := lowDegreeTree%
  "5961418887184 5961418887184 r 6227706859536 4280324 a 5961418887184 r s 6133217726480 5970008969232 a 6133217726480 5970008969232 a r 6133217726480 4427780 a 6133217726480 5970008969232 a r s m 5377303334928 5377303334928 r 4280324 s 4427780 4427780 a 6236296941584 4427780 a r 4427780 s m a"

private theorem tile78part8 : DegreeCovered 5 ⟨⟨(55/64),(225/256)⟩,⟨(109/128),(55/64)⟩,⟨(127/128),1⟩,⟨(15/16),(31/32)⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile78part8Tree _ (by decide +kernel)

private theorem tile78part6 : DegreeCovered 5 ⟨⟨(55/64),(225/256)⟩,⟨(27/32),(55/64)⟩,⟨(127/128),1⟩,⟨(15/16),(31/32)⟩⟩ :=
  joinChecked _ .r tile78part7 tile78part8 (by decide +kernel) (by decide +kernel)

private theorem tile78part2 : DegreeCovered 5 ⟨⟨(55/64),(225/256)⟩,⟨(27/32),(55/64)⟩,⟨(63/64),1⟩,⟨(15/16),(31/32)⟩⟩ :=
  joinChecked _ .s tile78part3 tile78part6 (by decide +kernel) (by decide +kernel)

private def tile78part12Tree : Tree := lowDegreeTree%
  "6107447894032 5987188809744 a 6107447894032 5987188809744 a r 6107447894032 4399108 a 6107447894032 5987188809744 a r s 6124627795984 6116037861392 6244886884368 6244886884368 s m a 6124627795984 6116037861392 a r 6124627795984 6124627795984 s 6150397603856 4435972 6150397603856 r s m 4431876 a 6124627795984 6150397603856 6150397603856 s m 6116037861392 6244886884368 4435972 6244886884368 r s m a r s m"

private theorem tile78part12 : DegreeCovered 5 ⟨⟨(55/64),(445/512)⟩,⟨(27/32),(109/128)⟩,⟨(63/64),(127/128)⟩,⟨(31/32),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile78part12Tree _ (by decide +kernel)

private def tile78part13Tree : Tree := lowDegreeTree%
  "4399108 4399108 a 6201937174544 4399108 a r 4399108 4399108 4399108 a r s 4431876 4431876 a 6141807665168 4431876 a r 4431876 4431876 4431876 a r s m"

private theorem tile78part13 : DegreeCovered 5 ⟨⟨(445/512),(225/256)⟩,⟨(27/32),(109/128)⟩,⟨(63/64),(127/128)⟩,⟨(31/32),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile78part13Tree _ (by decide +kernel)

private theorem tile78part11 : DegreeCovered 5 ⟨⟨(55/64),(225/256)⟩,⟨(27/32),(109/128)⟩,⟨(63/64),(127/128)⟩,⟨(31/32),1⟩⟩ :=
  joinChecked _ .a tile78part12 tile78part13 (by decide +kernel) (by decide +kernel)

private def tile78part15Tree : Tree := lowDegreeTree%
  "5987188809744 5987188809744 r 6107447894032 5987188809744 a 6107447894032 5987188809744 a r s 6124627795984 6116037861392 a 6124627795984 6116037861392 a r 6124627795984 6150397603856 6150397603856 s m 6116037861392 6244886884368 6244886884368 s m a 6124627795984 6116037861392 a r s m"

private theorem tile78part15 : DegreeCovered 5 ⟨⟨(55/64),(445/512)⟩,⟨(109/128),(55/64)⟩,⟨(63/64),(127/128)⟩,⟨(31/32),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile78part15Tree _ (by decide +kernel)

private def tile78part16Tree : Tree := lowDegreeTree%
  "6201937174544 5995778744336 a 5995778744336 r 6201937174544 4399108 a 6201937174544 5995778744336 a r s 6141807665168 6004368711696 a 6141807665168 6004368711696 a r 6141807665168 6253476818960 4435972 s m 4431876 a 6141807665168 6004368711696 6262066753552 4435972 s m a r s m"

private theorem tile78part16 : DegreeCovered 5 ⟨⟨(445/512),(225/256)⟩,⟨(109/128),(55/64)⟩,⟨(63/64),(127/128)⟩,⟨(31/32),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile78part16Tree _ (by decide +kernel)

private theorem tile78part14 : DegreeCovered 5 ⟨⟨(55/64),(225/256)⟩,⟨(109/128),(55/64)⟩,⟨(63/64),(127/128)⟩,⟨(31/32),1⟩⟩ :=
  joinChecked _ .a tile78part15 tile78part16 (by decide +kernel) (by decide +kernel)

private theorem tile78part10 : DegreeCovered 5 ⟨⟨(55/64),(225/256)⟩,⟨(27/32),(55/64)⟩,⟨(63/64),(127/128)⟩,⟨(31/32),1⟩⟩ :=
  joinChecked _ .r tile78part11 tile78part14 (by decide +kernel) (by decide +kernel)

private def tile78part18Tree : Tree := lowDegreeTree%
  "4399108 4399108 a 6107447894032 6158987546640 6158987546640 s m 4399108 a r 4399108 4399108 4399108 a r s 4431876 4431876 a 6124627795984 4431876 6124627795984 r s 6150397603856 6150397603856 r 4435972 6150397603856 r s m 4431876 a r 4431876 4431876 4431876 a r s m 4399108 a"

private theorem tile78part18 : DegreeCovered 5 ⟨⟨(55/64),(225/256)⟩,⟨(27/32),(109/128)⟩,⟨(127/128),1⟩,⟨(31/32),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile78part18Tree _ (by decide +kernel)

private def tile78part21Tree : Tree := lowDegreeTree%
  "6107447894032 5987188809744 a 6107447894032 5987188809744 a r 6107447894032 6107447894032 s 6158987546640 4444164 6158987546640 r s m 4399108 a 6107447894032 6158987546640 6158987546640 s m 5987188809744 6270656696336 4444164 s m a r s"

private theorem tile78part21 : DegreeCovered 5 ⟨⟨(55/64),(445/512)⟩,⟨(109/128),(55/64)⟩,⟨(127/128),1⟩,⟨(31/32),(63/64)⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile78part21Tree _ (by decide +kernel)

private def tile78part23Tree : Tree := lowDegreeTree%
  "6124627795984 6124627795984 s 6150397603856 6150397603856 r 6150397603856 6150397603856 r s m 6116037861392 4431876 6116037861392 r s 6244886884368 6244886884368 r 4435972 6244886884368 r s m a 6124627795984 6150397603856 6150397603856 6150397603856 r s m 6116037861392 6116037861392 s 6244886884368 6244886884368 6244886884368 r s m a r"

private theorem tile78part23 : DegreeCovered 5 ⟨⟨(55/64),(445/512)⟩,⟨(109/128),(55/64)⟩,⟨(127/128),(255/256)⟩,⟨(63/64),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile78part23Tree _ (by decide +kernel)

private def tile78part24Tree : Tree := lowDegreeTree%
  "6124627795984 6124627795984 r 4431876 6124627795984 r s 6150397603856 6150397603856 r 4435972 4435972 4435972 a r s m 4431876 a 6124627795984 6124627795984 r 6124627795984 6124627795984 r s 6150397603856 6150397603856 r 6279246622736 4435972 a 6150397603856 r s m 6116037861392 6116037861392 r 4431876 s 6244886884368 6244886884368 r 4435972 s m a r"

private theorem tile78part24 : DegreeCovered 5 ⟨⟨(55/64),(445/512)⟩,⟨(109/128),(55/64)⟩,⟨(255/256),1⟩,⟨(63/64),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile78part24Tree _ (by decide +kernel)

private theorem tile78part22 : DegreeCovered 5 ⟨⟨(55/64),(445/512)⟩,⟨(109/128),(55/64)⟩,⟨(127/128),1⟩,⟨(63/64),1⟩⟩ :=
  joinChecked _ .s tile78part23 tile78part24 (by decide +kernel) (by decide +kernel)

private theorem tile78part20 : DegreeCovered 5 ⟨⟨(55/64),(445/512)⟩,⟨(109/128),(55/64)⟩,⟨(127/128),1⟩,⟨(31/32),1⟩⟩ :=
  joinChecked _ .m tile78part21 tile78part22 (by decide +kernel) (by decide +kernel)

private def tile78part25Tree : Tree := lowDegreeTree%
  "4399108 4399108 a 6201937174544 4399108 a r 4399108 s 4431876 4431876 a 6141807665168 4431876 s 4435972 6253476818960 r 4435972 s m 4431876 a r 4431876 s m"

private theorem tile78part25 : DegreeCovered 5 ⟨⟨(445/512),(225/256)⟩,⟨(109/128),(55/64)⟩,⟨(127/128),1⟩,⟨(31/32),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile78part25Tree _ (by decide +kernel)

private theorem tile78part19 : DegreeCovered 5 ⟨⟨(55/64),(225/256)⟩,⟨(109/128),(55/64)⟩,⟨(127/128),1⟩,⟨(31/32),1⟩⟩ :=
  joinChecked _ .a tile78part20 tile78part25 (by decide +kernel) (by decide +kernel)

private theorem tile78part17 : DegreeCovered 5 ⟨⟨(55/64),(225/256)⟩,⟨(27/32),(55/64)⟩,⟨(127/128),1⟩,⟨(31/32),1⟩⟩ :=
  joinChecked _ .r tile78part18 tile78part19 (by decide +kernel) (by decide +kernel)

private theorem tile78part9 : DegreeCovered 5 ⟨⟨(55/64),(225/256)⟩,⟨(27/32),(55/64)⟩,⟨(63/64),1⟩,⟨(31/32),1⟩⟩ :=
  joinChecked _ .s tile78part10 tile78part17 (by decide +kernel) (by decide +kernel)

private theorem tile78part1 : DegreeCovered 5 ⟨⟨(55/64),(225/256)⟩,⟨(27/32),(55/64)⟩,⟨(63/64),1⟩,⟨(15/16),1⟩⟩ :=
  joinChecked _ .m tile78part2 tile78part9 (by decide +kernel) (by decide +kernel)

private def tile78part26Tree : Tree := lowDegreeTree%
  "4280324 4280324 a 6012958494736 4280324 s 4427780 6038728445968 r 4427780 s m 4280324 a r 4280324 s 4399108 4399108 a 4399108 5952829071376 r 4399108 s 4431876 6219117076496 4431876 a r 4431876 s m 4399108 a r 4399108 s m"

private theorem tile78part26 : DegreeCovered 5 ⟨⟨(225/256),(115/128)⟩,⟨(27/32),(55/64)⟩,⟨(63/64),1⟩,⟨(15/16),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile78part26Tree _ (by decide +kernel)

private theorem tile78part0 : DegreeCovered 5 ⟨⟨(55/64),(115/128)⟩,⟨(27/32),(55/64)⟩,⟨(63/64),1⟩,⟨(15/16),1⟩⟩ :=
  joinChecked _ .a tile78part1 tile78part26 (by decide +kernel) (by decide +kernel)

private def tile78part30Tree : Tree := lowDegreeTree%
  "5961418887184 5970008969232 5970008969232 5970008969232 r s m 5377303334923 5377303334928 s 5978598903824 5978598903824 5978598903824 r s m a 5961418887179 5970008969227 5970008969232 s m 5377303334928 5978598903824 5978598903824 s m a r"

private theorem tile78part30 : DegreeCovered 5 ⟨⟨(55/64),(225/256)⟩,⟨(55/64),(7/8)⟩,⟨(63/64),(127/128)⟩,⟨(15/16),(31/32)⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile78part30Tree _ (by decide +kernel)

private def tile78part32Tree : Tree := lowDegreeTree%
  "5961418887184 5961418887184 r 5961418887184 5961418887184 r s 5970008969232 5970008969232 r 6133217726480 5970008969232 a 6133217726480 5970008969232 a r s m 5377303334928 5377303334928 r 5377303334928 5377303334928 r s 5978598903824 5978598903824 r 6236296941584 4427780 a 6236296941584 5978598903824 a r s m a"

private theorem tile78part32 : DegreeCovered 5 ⟨⟨(55/64),(225/256)⟩,⟨(55/64),(111/128)⟩,⟨(127/128),1⟩,⟨(15/16),(31/32)⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile78part32Tree _ (by decide +kernel)

private def tile78part33Tree : Tree := lowDegreeTree%
  "5961418887184 5961418887184 5961418887184 r s 5970008969232 5970008969232 r 5970008969232 5970008969232 r s m 5377303334928 5377303334928 5377303334928 r s 5978598903824 5978598903824 r 6236296941584 5978598903824 a 5978598903824 r s m a"

private theorem tile78part33 : DegreeCovered 5 ⟨⟨(55/64),(225/256)⟩,⟨(111/128),(7/8)⟩,⟨(127/128),1⟩,⟨(15/16),(31/32)⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile78part33Tree _ (by decide +kernel)

private theorem tile78part31 : DegreeCovered 5 ⟨⟨(55/64),(225/256)⟩,⟨(55/64),(7/8)⟩,⟨(127/128),1⟩,⟨(15/16),(31/32)⟩⟩ :=
  joinChecked _ .r tile78part32 tile78part33 (by decide +kernel) (by decide +kernel)

private theorem tile78part29 : DegreeCovered 5 ⟨⟨(55/64),(225/256)⟩,⟨(55/64),(7/8)⟩,⟨(63/64),1⟩,⟨(15/16),(31/32)⟩⟩ :=
  joinChecked _ .s tile78part30 tile78part31 (by decide +kernel) (by decide +kernel)

private def tile78part36Tree : Tree := lowDegreeTree%
  "5987188809744 5987188809744 r 5987188809744 5987188809744 r s 6124627795984 6116037861392 a 6116037861392 r 6124627795984 6116037861392 a 6124627795984 6116037861392 a r s m 5995778744336 5995778744336 r 6201937174544 5995778744336 a 5995778744336 r s 6141807665168 6004368711696 a 6004368711696 r 6141807665168 6004368711696 a 6141807665168 6004368711696 a r s m a"

private theorem tile78part36 : DegreeCovered 5 ⟨⟨(55/64),(225/256)⟩,⟨(55/64),(111/128)⟩,⟨(63/64),(127/128)⟩,⟨(31/32),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile78part36Tree _ (by decide +kernel)

private def tile78part37Tree : Tree := lowDegreeTree%
  "5987188809744 5987188809744 5987188809744 r s 6116037861392 6116037861392 r 6124627795984 6116037861392 a 6116037861392 r s m 5995778744336 5995778744336 5995778744336 r s 6004368711696 6004368711696 r 6141807665168 6004368711696 a 6141807665168 6004368711696 a r s m a"

private theorem tile78part37 : DegreeCovered 5 ⟨⟨(55/64),(225/256)⟩,⟨(111/128),(7/8)⟩,⟨(63/64),(127/128)⟩,⟨(31/32),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile78part37Tree _ (by decide +kernel)

private theorem tile78part35 : DegreeCovered 5 ⟨⟨(55/64),(225/256)⟩,⟨(55/64),(7/8)⟩,⟨(63/64),(127/128)⟩,⟨(31/32),1⟩⟩ :=
  joinChecked _ .r tile78part36 tile78part37 (by decide +kernel) (by decide +kernel)

private def tile78part41Tree : Tree := lowDegreeTree%
  "6107447894032 5987188809744 a 6107447894032 5987188809744 a r 6107447894032 5987188809744 6270656696336 6270656696336 s m a 6107447894032 5987188809744 a r s"

private theorem tile78part41 : DegreeCovered 5 ⟨⟨(55/64),(445/512)⟩,⟨(55/64),(111/128)⟩,⟨(127/128),1⟩,⟨(31/32),(63/64)⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile78part41Tree _ (by decide +kernel)

private def tile78part43Tree : Tree := lowDegreeTree%
  "6124627795984 6150397603856 6150397603856 s m 6116037861392 6244886884368 6244886884368 s m a 6124627795984 6116037861392 6244886884368 6244886884368 s m a r"

private theorem tile78part43 : DegreeCovered 5 ⟨⟨(55/64),(445/512)⟩,⟨(55/64),(111/128)⟩,⟨(127/128),(255/256)⟩,⟨(63/64),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile78part43Tree _ (by decide +kernel)

private def tile78part44Tree : Tree := lowDegreeTree%
  "6124627795984 6124627795984 6124627795984 r s 6150397603856 6150397603856 r 6150397603856 6150397603856 r s m 6116037861392 6116037861392 6116037861392 r s 6244886884368 6244886884368 r 6244886884368 6244886884368 r s m a 6124627795984 6124627795984 s 6150397603856 6150397603856 6150397603856 r s m 6116037861392 6116037861392 6116037861392 r s 6244886884368 6244886884368 r 6244886884368 6244886884368 r s m a r"

private theorem tile78part44 : DegreeCovered 5 ⟨⟨(55/64),(445/512)⟩,⟨(55/64),(111/128)⟩,⟨(255/256),1⟩,⟨(63/64),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile78part44Tree _ (by decide +kernel)

private theorem tile78part42 : DegreeCovered 5 ⟨⟨(55/64),(445/512)⟩,⟨(55/64),(111/128)⟩,⟨(127/128),1⟩,⟨(63/64),1⟩⟩ :=
  joinChecked _ .s tile78part43 tile78part44 (by decide +kernel) (by decide +kernel)

private theorem tile78part40 : DegreeCovered 5 ⟨⟨(55/64),(445/512)⟩,⟨(55/64),(111/128)⟩,⟨(127/128),1⟩,⟨(31/32),1⟩⟩ :=
  joinChecked _ .m tile78part41 tile78part42 (by decide +kernel) (by decide +kernel)

private def tile78part46Tree : Tree := lowDegreeTree%
  "6201937174544 5995778744336 a 6201937174544 5995778744336 a r 6201937174544 6287836565520 4444164 s m 4399108 a 6201937174544 5995778744336 6296426500112 4444164 s m a r s"

private theorem tile78part46 : DegreeCovered 5 ⟨⟨(445/512),(225/256)⟩,⟨(55/64),(111/128)⟩,⟨(127/128),1⟩,⟨(31/32),(63/64)⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile78part46Tree _ (by decide +kernel)

private def tile78part48Tree : Tree := lowDegreeTree%
  "6141807665168 6253476818960 6253476818960 6253476818960 r s m 6004368711696 4431876 s 6262066753552 4435972 s m a 6141807665168 6253476818960 6253476818960 s m 6004368711696 6262066753552 6262066753552 s m a r"

private theorem tile78part48 : DegreeCovered 5 ⟨⟨(445/512),(225/256)⟩,⟨(55/64),(111/128)⟩,⟨(127/128),(255/256)⟩,⟨(63/64),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile78part48Tree _ (by decide +kernel)

private def tile78part49Tree : Tree := lowDegreeTree%
  "4431876 6141807665168 r 4431876 s 4435972 6253476818960 r 4435972 s m 4431876 a 6141807665168 6141807665168 6141807665168 r s 6253476818960 6253476818960 r 6253476818960 6253476818960 r s m 6004368711696 4431876 s 4435972 6262066753552 r 4435972 s m a r"

private theorem tile78part49 : DegreeCovered 5 ⟨⟨(445/512),(225/256)⟩,⟨(55/64),(111/128)⟩,⟨(255/256),1⟩,⟨(63/64),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile78part49Tree _ (by decide +kernel)

private theorem tile78part47 : DegreeCovered 5 ⟨⟨(445/512),(225/256)⟩,⟨(55/64),(111/128)⟩,⟨(127/128),1⟩,⟨(63/64),1⟩⟩ :=
  joinChecked _ .s tile78part48 tile78part49 (by decide +kernel) (by decide +kernel)

private theorem tile78part45 : DegreeCovered 5 ⟨⟨(445/512),(225/256)⟩,⟨(55/64),(111/128)⟩,⟨(127/128),1⟩,⟨(31/32),1⟩⟩ :=
  joinChecked _ .m tile78part46 tile78part47 (by decide +kernel) (by decide +kernel)

private theorem tile78part39 : DegreeCovered 5 ⟨⟨(55/64),(225/256)⟩,⟨(55/64),(111/128)⟩,⟨(127/128),1⟩,⟨(31/32),1⟩⟩ :=
  joinChecked _ .a tile78part40 tile78part45 (by decide +kernel) (by decide +kernel)

private def tile78part51Tree : Tree := lowDegreeTree%
  "6107447894032 5987188809744 a 5987188809744 r 6107447894032 5987188809744 a 6107447894032 5987188809744 a r s 6124627795984 6116037861392 a 6124627795984 6116037861392 a r 6124627795984 6150397603856 6150397603856 4435972 r s m 6116037861392 6116037861392 s 6244886884368 6244886884368 6244886884368 r s m a 6124627795984 6150397603856 4435972 s m 6116037861392 6244886884368 6244886884368 s m a r s m"

private theorem tile78part51 : DegreeCovered 5 ⟨⟨(55/64),(445/512)⟩,⟨(111/128),(7/8)⟩,⟨(127/128),1⟩,⟨(31/32),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile78part51Tree _ (by decide +kernel)

private def tile78part52Tree : Tree := lowDegreeTree%
  "6201937174544 5995778744336 a 5995778744336 r 6201937174544 5995778744336 a 6201937174544 5995778744336 a r s 6141807665168 6004368711696 a 6141807665168 6004368711696 a r 6141807665168 6141807665168 s 6253476818960 6253476818960 6253476818960 r s m 6004368711696 6004368711696 s 6262066753552 6262066753552 r 4435972 6262066753552 r s m a 6141807665168 6253476818960 6253476818960 6253476818960 r s m 6004368711696 6262066753552 6262066753552 6262066753552 r s m a r s m"

private theorem tile78part52 : DegreeCovered 5 ⟨⟨(445/512),(225/256)⟩,⟨(111/128),(7/8)⟩,⟨(127/128),1⟩,⟨(31/32),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile78part52Tree _ (by decide +kernel)

private theorem tile78part50 : DegreeCovered 5 ⟨⟨(55/64),(225/256)⟩,⟨(111/128),(7/8)⟩,⟨(127/128),1⟩,⟨(31/32),1⟩⟩ :=
  joinChecked _ .a tile78part51 tile78part52 (by decide +kernel) (by decide +kernel)

private theorem tile78part38 : DegreeCovered 5 ⟨⟨(55/64),(225/256)⟩,⟨(55/64),(7/8)⟩,⟨(127/128),1⟩,⟨(31/32),1⟩⟩ :=
  joinChecked _ .r tile78part39 tile78part50 (by decide +kernel) (by decide +kernel)

private theorem tile78part34 : DegreeCovered 5 ⟨⟨(55/64),(225/256)⟩,⟨(55/64),(7/8)⟩,⟨(63/64),1⟩,⟨(31/32),1⟩⟩ :=
  joinChecked _ .s tile78part35 tile78part38 (by decide +kernel) (by decide +kernel)

private theorem tile78part28 : DegreeCovered 5 ⟨⟨(55/64),(225/256)⟩,⟨(55/64),(7/8)⟩,⟨(63/64),1⟩,⟨(15/16),1⟩⟩ :=
  joinChecked _ .m tile78part29 tile78part34 (by decide +kernel) (by decide +kernel)

private def tile78part55Tree : Tree := lowDegreeTree%
  "6012958494736 6012958494736 s 6038728445968 6038728445968 6038728445968 r s m 5111015362576 4280324 s 4427780 6210527137808 r 4427780 s m a 6012958494736 6038728445968 6038728445968 6038728445968 r s m 5111015362576 6210527137808 6210527137808 6210527137808 r s m a r"

private theorem tile78part55 : DegreeCovered 5 ⟨⟨(225/256),(115/128)⟩,⟨(55/64),(7/8)⟩,⟨(63/64),(127/128)⟩,⟨(15/16),(31/32)⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile78part55Tree _ (by decide +kernel)

private def tile78part56Tree : Tree := lowDegreeTree%
  "4280324 6012958494736 r 4280324 s 4427780 6038728445968 r 4427780 s m 4280324 a 6012958494736 6012958494736 6012958494736 r s 6038728445968 6038728445968 r 4427780 4427780 a 6038728445968 r s m 4280324 5111015362576 r 4280324 s 4427780 6210527137808 r 4427780 s m a r"

private theorem tile78part56 : DegreeCovered 5 ⟨⟨(225/256),(115/128)⟩,⟨(55/64),(7/8)⟩,⟨(127/128),1⟩,⟨(15/16),(31/32)⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile78part56Tree _ (by decide +kernel)

private theorem tile78part54 : DegreeCovered 5 ⟨⟨(225/256),(115/128)⟩,⟨(55/64),(7/8)⟩,⟨(63/64),1⟩,⟨(15/16),(31/32)⟩⟩ :=
  joinChecked _ .s tile78part55 tile78part56 (by decide +kernel) (by decide +kernel)

private def tile78part59Tree : Tree := lowDegreeTree%
  "5952829071376 5952829071376 r 6305016389648 4399108 a 6305016389648 4399108 a r s 6219117076496 4431876 a 6219117076496 6021548580880 a r 6219117076496 4431876 a 6219117076496 4431876 a r s m 4399108 5385893388304 r 4399108 s 4431876 4431876 4431876 a r 4431876 s m a"

private theorem tile78part59 : DegreeCovered 5 ⟨⟨(225/256),(115/128)⟩,⟨(55/64),(111/128)⟩,⟨(63/64),(127/128)⟩,⟨(31/32),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile78part59Tree _ (by decide +kernel)

private def tile78part60Tree : Tree := lowDegreeTree%
  "5952829071376 5952829071376 r 5952829071376 5952829071376 r s 6021548580880 6021548580880 r 6219117076496 6021548580880 a 6219117076496 6021548580880 a r s m 5385893388304 5385893388304 r 5385893388304 5385893388304 r s 6313606357008 4431876 a 6030138515472 r 4431876 4431876 a 6313606357008 4431876 a r s m a"

private theorem tile78part60 : DegreeCovered 5 ⟨⟨(225/256),(115/128)⟩,⟨(111/128),(7/8)⟩,⟨(63/64),(127/128)⟩,⟨(31/32),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile78part60Tree _ (by decide +kernel)

private theorem tile78part58 : DegreeCovered 5 ⟨⟨(225/256),(115/128)⟩,⟨(55/64),(7/8)⟩,⟨(63/64),(127/128)⟩,⟨(31/32),1⟩⟩ :=
  joinChecked _ .r tile78part59 tile78part60 (by decide +kernel) (by decide +kernel)

private def tile78part62Tree : Tree := lowDegreeTree%
  "4399108 4399108 4399108 a r 4399108 s 4431876 4431876 4431876 a r 4431876 s m 4399108 a"

private theorem tile78part62 : DegreeCovered 5 ⟨⟨(225/256),(115/128)⟩,⟨(55/64),(111/128)⟩,⟨(127/128),1⟩,⟨(31/32),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile78part62Tree _ (by decide +kernel)

private def tile78part63Tree : Tree := lowDegreeTree%
  "6305016389648 4399108 a 6305016389648 5952829071376 a r 4399108 4399108 a 6305016389648 4399108 a r s 6219117076496 6322196295696 6322196295696 s m 4431876 a 6219117076496 6021548580880 a r 4431876 4431876 a 6219117076496 6219117076496 s 6322196295696 4435972 6322196295696 r s m 4431876 a r s m 4399108 4399108 4399108 a r 4399108 s 4431876 4431876 4431876 a r 4431876 s m a"

private theorem tile78part63 : DegreeCovered 5 ⟨⟨(225/256),(115/128)⟩,⟨(111/128),(7/8)⟩,⟨(127/128),1⟩,⟨(31/32),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile78part63Tree _ (by decide +kernel)

private theorem tile78part61 : DegreeCovered 5 ⟨⟨(225/256),(115/128)⟩,⟨(55/64),(7/8)⟩,⟨(127/128),1⟩,⟨(31/32),1⟩⟩ :=
  joinChecked _ .r tile78part62 tile78part63 (by decide +kernel) (by decide +kernel)

private theorem tile78part57 : DegreeCovered 5 ⟨⟨(225/256),(115/128)⟩,⟨(55/64),(7/8)⟩,⟨(63/64),1⟩,⟨(31/32),1⟩⟩ :=
  joinChecked _ .s tile78part58 tile78part61 (by decide +kernel) (by decide +kernel)

private theorem tile78part53 : DegreeCovered 5 ⟨⟨(225/256),(115/128)⟩,⟨(55/64),(7/8)⟩,⟨(63/64),1⟩,⟨(15/16),1⟩⟩ :=
  joinChecked _ .m tile78part54 tile78part57 (by decide +kernel) (by decide +kernel)

private theorem tile78part27 : DegreeCovered 5 ⟨⟨(55/64),(115/128)⟩,⟨(55/64),(7/8)⟩,⟨(63/64),1⟩,⟨(15/16),1⟩⟩ :=
  joinChecked _ .a tile78part28 tile78part53 (by decide +kernel) (by decide +kernel)

theorem tile78 : DegreeCovered 5 ⟨⟨(55/64),(115/128)⟩,⟨(27/32),(7/8)⟩,⟨(63/64),1⟩,⟨(15/16),1⟩⟩ :=
  joinChecked _ .r tile78part0 tile78part27 (by decide +kernel) (by decide +kernel)

private def tile79part0Tree : Tree := lowDegreeTree%
  "5085245550862 5394483318795 5394483318795 r 4395012 s m 4272132 a 5085245550603 5394483318795 5394483318795 5394483318795 r s m 1314264264715 6330786189323 4395012 s m a r 4272132 5085245550603 4272132 s 4395012 4395012 4395012 a r 4395012 s m 4272132 a r s"

private theorem tile79part0 : DegreeCovered 5 ⟨⟨(115/128),(15/16)⟩,⟨(27/32),(7/8)⟩,⟨(31/32),1⟩,⟨(7/8),(15/16)⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile79part0Tree _ (by decide +kernel)

private def tile79part3Tree : Tree := lowDegreeTree%
  "4280324 4280324 a 6339376009227 4280324 a r 4280324 s 4399108 4399108 a 6047318351883 4399108 s 6055908319248 4431876 s m 4399108 a r 4399108 s m 4280324 a"

private theorem tile79part3 : DegreeCovered 5 ⟨⟨(115/128),(15/16)⟩,⟨(27/32),(55/64)⟩,⟨(31/32),(63/64)⟩,⟨(15/16),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile79part3Tree _ (by decide +kernel)

private def tile79part5Tree : Tree := lowDegreeTree%
  "5102425427979 5102425427979 r 6339376009227 6347966091275 4427780 s m 4280324 a 6339376009227 4280324 a r s 6047318351883 6055908319243 6055908319248 s m 5136785285136 6356556029968 4431876 s m a 6047318351888 5136785285136 a r 6047318351888 4399108 s 4431876 6055908319248 r 4431876 s m 4399108 a 6047318351883 6047318351888 s 6055908319248 6055908319248 6055908319248 r s m 4399108 a r s m"

private theorem tile79part5 : DegreeCovered 5 ⟨⟨(115/128),(235/256)⟩,⟨(55/64),(7/8)⟩,⟨(31/32),(63/64)⟩,⟨(15/16),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile79part5Tree _ (by decide +kernel)

private def tile79part6Tree : Tree := lowDegreeTree%
  "4280324 5093835493387 r 4280324 s 4399108 4399108 4399108 a r 4399108 s m"

private theorem tile79part6 : DegreeCovered 5 ⟨⟨(235/256),(15/16)⟩,⟨(55/64),(7/8)⟩,⟨(31/32),(63/64)⟩,⟨(15/16),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile79part6Tree _ (by decide +kernel)

private theorem tile79part4 : DegreeCovered 5 ⟨⟨(115/128),(15/16)⟩,⟨(55/64),(7/8)⟩,⟨(31/32),(63/64)⟩,⟨(15/16),1⟩⟩ :=
  joinChecked _ .a tile79part5 tile79part6 (by decide +kernel) (by decide +kernel)

private theorem tile79part2 : DegreeCovered 5 ⟨⟨(115/128),(15/16)⟩,⟨(27/32),(7/8)⟩,⟨(31/32),(63/64)⟩,⟨(15/16),1⟩⟩ :=
  joinChecked _ .r tile79part3 tile79part4 (by decide +kernel) (by decide +kernel)

private def tile79part7Tree : Tree := lowDegreeTree%
  "4280324 4280324 4280324 4280324 a r 4280324 s 4399108 4399108 4399108 a r 4399108 s m 4280324 a r"

private theorem tile79part7 : DegreeCovered 5 ⟨⟨(115/128),(15/16)⟩,⟨(27/32),(7/8)⟩,⟨(63/64),1⟩,⟨(15/16),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile79part7Tree _ (by decide +kernel)

private theorem tile79part1 : DegreeCovered 5 ⟨⟨(115/128),(15/16)⟩,⟨(27/32),(7/8)⟩,⟨(31/32),1⟩,⟨(15/16),1⟩⟩ :=
  joinChecked _ .s tile79part2 tile79part7 (by decide +kernel) (by decide +kernel)

theorem tile79 : DegreeCovered 5 ⟨⟨(115/128),(15/16)⟩,⟨(27/32),(7/8)⟩,⟨(31/32),1⟩,⟨(7/8),1⟩⟩ :=
  joinChecked _ .m tile79part0 tile79part1 (by decide +kernel) (by decide +kernel)

private def tile80Tree : Tree := lowDegreeTree%
  "429500928011 1202595094531 m"

theorem tile80 : DegreeCovered 5 ⟨⟨(5/8),(25/32)⟩,⟨(7/8),1⟩,⟨(7/8),1⟩,⟨(1/2),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile80Tree _ (by decide +kernel)

private def tile81Tree : Tree := lowDegreeTree%
  "420910993419 1151055433739 420910993419 a 420910993419 r s"

theorem tile81 : DegreeCovered 5 ⟨⟨(25/32),(15/16)⟩,⟨(7/8),1⟩,⟨(7/8),1⟩,⟨(1/2),(3/4)⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile81Tree _ (by decide +kernel)

private def tile82Tree : Tree := lowDegreeTree%
  "1211298275331 1159645421579 a 1159645421579 r"

theorem tile82 : DegreeCovered 5 ⟨⟨(25/32),(15/16)⟩,⟨(7/8),1⟩,⟨(7/8),(15/16)⟩,⟨(3/4),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tile82Tree _ (by decide +kernel)

end Borcea.LowDegreeCover.SixScalar
