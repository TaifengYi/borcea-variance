import Borcea.QuarticScalarData.Batch000
import Borcea.QuarticScalarData.Batch001
import Borcea.QuarticScalarData.Batch002
import Borcea.QuarticScalarData.Batch003
import Borcea.QuarticScalarData.Batch004
import Borcea.QuarticScalarData.Batch005
import Borcea.QuarticScalarData.Batch006

namespace Borcea.LowDegreeCover.QuarticScalar

open FiniteCells
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem checkedJoin (b : Cell) (ax : Axis) {l r : Cell}
    (hl : Covered l) (hr : Covered r)
    (el : b.halve Interval.left ax = l) (er : b.halve Interval.right ax = r) : Covered b :=
  join b ax (el.symm ▸ hl) (er.symm ▸ hr)
private theorem joined0 : Covered ⟨⟨(55/64),(15/16)⟩,⟨(7/8),(15/16)⟩,⟨(31/32),1⟩,⟨(7/8),1⟩⟩ := checkedJoin _ .r tile14 tile15 (by decide +kernel) (by decide +kernel)
private theorem joined1 : Covered ⟨⟨(55/64),(15/16)⟩,⟨(7/8),(15/16)⟩,⟨(15/16),1⟩,⟨(7/8),1⟩⟩ := checkedJoin _ .s tile13 joined0 (by decide +kernel) (by decide +kernel)
private theorem joined2 : Covered ⟨⟨(55/64),(15/16)⟩,⟨(7/8),(15/16)⟩,⟨(15/16),1⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .m tile12 joined1 (by decide +kernel) (by decide +kernel)
private theorem joined3 : Covered ⟨⟨(25/32),(15/16)⟩,⟨(7/8),(15/16)⟩,⟨(15/16),1⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .a tile11 joined2 (by decide +kernel) (by decide +kernel)
private theorem joined4 : Covered ⟨⟨(25/32),(15/16)⟩,⟨(7/8),1⟩,⟨(15/16),1⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .r joined3 tile16 (by decide +kernel) (by decide +kernel)
private theorem joined5 : Covered ⟨⟨(25/32),(15/16)⟩,⟨(7/8),1⟩,⟨(7/8),1⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .s tile10 joined4 (by decide +kernel) (by decide +kernel)
private theorem joined6 : Covered ⟨⟨(25/32),(15/16)⟩,⟨(7/8),1⟩,⟨(7/8),1⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .m tile9 joined5 (by decide +kernel) (by decide +kernel)
private theorem joined7 : Covered ⟨⟨(5/8),(15/16)⟩,⟨(7/8),1⟩,⟨(7/8),1⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .a tile8 joined6 (by decide +kernel) (by decide +kernel)
private theorem joined8 : Covered ⟨⟨(5/8),(15/16)⟩,⟨(3/4),1⟩,⟨(7/8),1⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .r tile7 joined7 (by decide +kernel) (by decide +kernel)
private theorem joined9 : Covered ⟨⟨(5/8),(15/16)⟩,⟨(3/4),1⟩,⟨(3/4),1⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .s tile6 joined8 (by decide +kernel) (by decide +kernel)
private theorem joined10 : Covered ⟨⟨(5/8),(15/16)⟩,⟨(3/4),1⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ := checkedJoin _ .m tile5 joined9 (by decide +kernel) (by decide +kernel)
private theorem joined11 : Covered ⟨⟨(125/128),(65/64)⟩,⟨(31/32),1⟩,⟨(63/64),1⟩,⟨(15/16),1⟩⟩ := checkedJoin _ .r tile29 tile30 (by decide +kernel) (by decide +kernel)
private theorem joined12 : Covered ⟨⟨(125/128),(65/64)⟩,⟨(31/32),1⟩,⟨(31/32),1⟩,⟨(15/16),1⟩⟩ := checkedJoin _ .s tile28 joined11 (by decide +kernel) (by decide +kernel)
private theorem joined13 : Covered ⟨⟨(125/128),(65/64)⟩,⟨(31/32),1⟩,⟨(31/32),1⟩,⟨(7/8),1⟩⟩ := checkedJoin _ .m tile27 joined12 (by decide +kernel) (by decide +kernel)
private theorem joined14 : Covered ⟨⟨(15/16),(65/64)⟩,⟨(31/32),1⟩,⟨(31/32),1⟩,⟨(7/8),1⟩⟩ := checkedJoin _ .a tile26 joined13 (by decide +kernel) (by decide +kernel)
private theorem joined15 : Covered ⟨⟨(15/16),(65/64)⟩,⟨(15/16),1⟩,⟨(31/32),1⟩,⟨(7/8),1⟩⟩ := checkedJoin _ .r tile25 joined14 (by decide +kernel) (by decide +kernel)
private theorem joined16 : Covered ⟨⟨(15/16),(65/64)⟩,⟨(15/16),1⟩,⟨(15/16),1⟩,⟨(7/8),1⟩⟩ := checkedJoin _ .s tile24 joined15 (by decide +kernel) (by decide +kernel)
private theorem joined17 : Covered ⟨⟨(15/16),(65/64)⟩,⟨(15/16),1⟩,⟨(15/16),1⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .m tile23 joined16 (by decide +kernel) (by decide +kernel)
private theorem joined18 : Covered ⟨⟨(15/16),(35/32)⟩,⟨(15/16),1⟩,⟨(15/16),1⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .a joined17 tile31 (by decide +kernel) (by decide +kernel)
private theorem joined19 : Covered ⟨⟨(15/16),(35/32)⟩,⟨(7/8),1⟩,⟨(15/16),1⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .r tile22 joined18 (by decide +kernel) (by decide +kernel)
private theorem joined20 : Covered ⟨⟨(15/16),(35/32)⟩,⟨(7/8),1⟩,⟨(7/8),1⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .s tile21 joined19 (by decide +kernel) (by decide +kernel)
private theorem joined21 : Covered ⟨⟨(15/16),(35/32)⟩,⟨(7/8),1⟩,⟨(7/8),1⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .m tile20 joined20 (by decide +kernel) (by decide +kernel)
private theorem joined22 : Covered ⟨⟨(15/16),(5/4)⟩,⟨(7/8),1⟩,⟨(7/8),1⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .a joined21 tile32 (by decide +kernel) (by decide +kernel)
private theorem joined23 : Covered ⟨⟨(15/16),(5/4)⟩,⟨(3/4),1⟩,⟨(7/8),1⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .r tile19 joined22 (by decide +kernel) (by decide +kernel)
private theorem joined24 : Covered ⟨⟨(15/16),(5/4)⟩,⟨(3/4),1⟩,⟨(3/4),1⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .s tile18 joined23 (by decide +kernel) (by decide +kernel)
private theorem joined25 : Covered ⟨⟨(15/16),(5/4)⟩,⟨(3/4),1⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ := checkedJoin _ .m tile17 joined24 (by decide +kernel) (by decide +kernel)
private theorem joined26 : Covered ⟨⟨(5/8),(5/4)⟩,⟨(3/4),1⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ := checkedJoin _ .a joined10 joined25 (by decide +kernel) (by decide +kernel)
private theorem joined27 : Covered ⟨⟨(5/8),(5/4)⟩,⟨(1/2),1⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ := checkedJoin _ .r tile4 joined26 (by decide +kernel) (by decide +kernel)
private theorem joined28 : Covered ⟨⟨(5/8),(5/4)⟩,⟨(1/2),1⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := checkedJoin _ .s tile3 joined27 (by decide +kernel) (by decide +kernel)
private theorem joined29 : Covered ⟨⟨0,(5/4)⟩,⟨(1/2),1⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := checkedJoin _ .a tile2 joined28 (by decide +kernel) (by decide +kernel)
private theorem joined30 : Covered ⟨⟨0,(5/4)⟩,⟨0,1⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := checkedJoin _ .r tile1 joined29 (by decide +kernel) (by decide +kernel)
private theorem joined31 : Covered ⟨⟨0,(5/4)⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩ := checkedJoin _ .s tile0 joined30 (by decide +kernel) (by decide +kernel)
private theorem joined32 : Covered ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := checkedJoin _ .m tile35 tile36 (by decide +kernel) (by decide +kernel)
private theorem joined33 : Covered ⟨⟨(25/16),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := checkedJoin _ .a tile39 tile40 (by decide +kernel) (by decide +kernel)
private theorem joined34 : Covered ⟨⟨(25/16),(15/8)⟩,⟨(1/2),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := checkedJoin _ .r tile38 joined33 (by decide +kernel) (by decide +kernel)
private theorem joined35 : Covered ⟨⟨(25/16),(15/8)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,(1/2)⟩⟩ := checkedJoin _ .s tile37 joined34 (by decide +kernel) (by decide +kernel)
private theorem joined36 : Covered ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .m tile43 tile44 (by decide +kernel) (by decide +kernel)
private theorem joined37 : Covered ⟨⟨(25/16),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .a joined36 tile45 (by decide +kernel) (by decide +kernel)
private theorem joined38 : Covered ⟨⟨(25/16),(15/8)⟩,⟨(1/2),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .r tile42 joined37 (by decide +kernel) (by decide +kernel)
private theorem joined39 : Covered ⟨⟨(25/16),(15/8)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .s tile41 joined38 (by decide +kernel) (by decide +kernel)
private theorem joined40 : Covered ⟨⟨(25/16),(15/8)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := checkedJoin _ .m joined35 joined39 (by decide +kernel) (by decide +kernel)
private theorem joined41 : Covered ⟨⟨(5/4),(15/8)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := checkedJoin _ .a joined32 joined40 (by decide +kernel) (by decide +kernel)
private theorem joined42 : Covered ⟨⟨(45/32),(25/16)⟩,⟨(3/4),(7/8)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .m tile49 tile50 (by decide +kernel) (by decide +kernel)
private theorem joined43 : Covered ⟨⟨(5/4),(25/16)⟩,⟨(3/4),(7/8)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .a tile48 joined42 (by decide +kernel) (by decide +kernel)
private theorem joined44 : Covered ⟨⟨(5/4),(25/16)⟩,⟨(3/4),1⟩,⟨(5/8),(3/4)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .r joined43 tile51 (by decide +kernel) (by decide +kernel)
private theorem joined45 : Covered ⟨⟨(5/4),(25/16)⟩,⟨(3/4),1⟩,⟨(1/2),(3/4)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .s tile47 joined44 (by decide +kernel) (by decide +kernel)
private theorem joined46 : Covered ⟨⟨(5/4),(25/16)⟩,⟨(3/4),1⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := checkedJoin _ .m tile46 joined45 (by decide +kernel) (by decide +kernel)
private theorem joined47 : Covered ⟨⟨(25/16),(105/64)⟩,⟨(3/4),(13/16)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .m tile56 tile57 (by decide +kernel) (by decide +kernel)
private theorem joined48 : Covered ⟨⟨(25/16),(55/32)⟩,⟨(3/4),(13/16)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .a joined47 tile58 (by decide +kernel) (by decide +kernel)
private theorem joined49 : Covered ⟨⟨(25/16),(55/32)⟩,⟨(3/4),(7/8)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .r joined48 tile59 (by decide +kernel) (by decide +kernel)
private theorem joined50 : Covered ⟨⟨(25/16),(55/32)⟩,⟨(3/4),(7/8)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .s tile55 joined49 (by decide +kernel) (by decide +kernel)
private theorem joined51 : Covered ⟨⟨(25/16),(55/32)⟩,⟨(3/4),(7/8)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .m tile54 joined50 (by decide +kernel) (by decide +kernel)
private theorem joined52 : Covered ⟨⟨(25/16),(15/8)⟩,⟨(3/4),(7/8)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .a joined51 tile60 (by decide +kernel) (by decide +kernel)
private theorem joined53 : Covered ⟨⟨(25/16),(15/8)⟩,⟨(3/4),1⟩,⟨(5/8),(3/4)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .r joined52 tile61 (by decide +kernel) (by decide +kernel)
private theorem joined54 : Covered ⟨⟨(25/16),(15/8)⟩,⟨(3/4),1⟩,⟨(1/2),(3/4)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .s tile53 joined53 (by decide +kernel) (by decide +kernel)
private theorem joined55 : Covered ⟨⟨(25/16),(15/8)⟩,⟨(3/4),1⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := checkedJoin _ .m tile52 joined54 (by decide +kernel) (by decide +kernel)
private theorem joined56 : Covered ⟨⟨(5/4),(15/8)⟩,⟨(3/4),1⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := checkedJoin _ .a joined46 joined55 (by decide +kernel) (by decide +kernel)
private theorem joined57 : Covered ⟨⟨(5/4),(15/8)⟩,⟨(1/2),1⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := checkedJoin _ .r joined41 joined56 (by decide +kernel) (by decide +kernel)
private theorem joined58 : Covered ⟨⟨(5/4),(15/8)⟩,⟨(1/2),1⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := checkedJoin _ .s joined57 tile62 (by decide +kernel) (by decide +kernel)
private theorem joined59 : Covered ⟨⟨(5/4),(5/2)⟩,⟨(1/2),1⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := checkedJoin _ .a joined58 tile63 (by decide +kernel) (by decide +kernel)
private theorem joined60 : Covered ⟨⟨(5/4),(5/2)⟩,⟨0,1⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := checkedJoin _ .r tile34 joined59 (by decide +kernel) (by decide +kernel)
private theorem joined61 : Covered ⟨⟨(5/4),(5/2)⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩ := checkedJoin _ .s tile33 joined60 (by decide +kernel) (by decide +kernel)
private theorem joined62 : Covered ⟨⟨0,(5/2)⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩ := checkedJoin _ .a joined31 joined61 (by decide +kernel) (by decide +kernel)
private theorem joined63 : Covered ⟨⟨0,5⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩ := checkedJoin _ .a joined62 tile64 (by decide +kernel) (by decide +kernel)

theorem covered : Covered inner := joined63

theorem degree_four {p : ℝ} (hp : 17/10≤p) : Borcea.DegreeBound 4 p := degreeBound_of_cover covered hp

end Borcea.LowDegreeCover.QuarticScalar
