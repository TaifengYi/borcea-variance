import Borcea.FastSixTail.StagedBank
import Borcea.FastSixTail.GeometryChecked
import Borcea.SixScalar.Group000
import Borcea.SixScalar.Group001
import Borcea.SixScalar.Group002
import Borcea.SixScalar.Group003
import Borcea.SixScalar.Group004
import Borcea.SixScalar.Group005
import Borcea.SixScalar.Group006
import Borcea.SixScalar.Group007
import Borcea.SixScalar.Group008
import Borcea.SixScalar.Group009
import Borcea.SixScalar.Group010
import Borcea.SixScalar.Group011
import Borcea.SixScalar.Group012
import Borcea.SixScalar.Group013
import Borcea.SixScalar.Group014
import Borcea.SixScalar.Group015
import Borcea.SixScalar.Group016
import Borcea.SixScalar.Group017
import Borcea.SixScalar.Group018
import Borcea.SixScalar.Group019
import Borcea.SixScalar.Group020
import Borcea.SixScalar.Group021
import Borcea.SixScalar.Group022
import Borcea.SixScalar.Group023
import Borcea.SixScalar.Group024

namespace Borcea.LowDegreeCover.FastSixTail
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

open SixScalar

private theorem checkedTile {u v : Cell} (h : DegreeCovered 5 u) (eqn : u=v) : DegreeCovered 5 v := eqn ▸ h

private theorem checkedJoin (b : Cell) (ax : Axis) {l r : Cell}
    (hl : DegreeCovered 5 l) (hr : DegreeCovered 5 r)
    (el : b.halve Interval.left ax = l) (er : b.halve Interval.right ax = r) :
    DegreeCovered 5 b := DegreeCovered.join b ax (el.symm ▸ hl) (er.symm ▸ hr)

theorem tile114 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(11/16)⟩,⟨0,(1/4)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree114 region114 included114) (by decide +kernel)

theorem tile115 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(11/16),(3/4)⟩,⟨0,(1/4)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree115 region115 included115) (by decide +kernel)

theorem tile116 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(11/16)⟩,⟨(1/4),(1/2)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree116 region116 included116) (by decide +kernel)

theorem tile117 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(11/16),(3/4)⟩,⟨(1/4),(1/2)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree117 region117 included117) (by decide +kernel)

theorem tile118 : DegreeCovered 5 ⟨⟨(45/32),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(11/16)⟩,⟨0,(1/4)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree118 region118 included118) (by decide +kernel)

theorem tile119 : DegreeCovered 5 ⟨⟨(45/32),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(11/16),(3/4)⟩,⟨0,(1/4)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree119 region119 included119) (by decide +kernel)

theorem tile120 : DegreeCovered 5 ⟨⟨(45/32),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(11/16)⟩,⟨(1/4),(1/2)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree120 region120 included120) (by decide +kernel)

theorem tile121 : DegreeCovered 5 ⟨⟨(45/32),(25/16)⟩,⟨(5/8),(11/16)⟩,⟨(11/16),(3/4)⟩,⟨(1/4),(1/2)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree121 region121 included121) (by decide +kernel)

theorem tile122 : DegreeCovered 5 ⟨⟨(45/32),(25/16)⟩,⟨(11/16),(3/4)⟩,⟨(11/16),(3/4)⟩,⟨(1/4),(1/2)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree122 region122 included122) (by decide +kernel)

theorem tile123 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree123 region123 included123) (by decide +kernel)

theorem tile124 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(5/8)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree124 region124 included124) (by decide +kernel)

theorem tile125 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(11/16)⟩,⟨(1/2),(3/4)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree125 region125 included125) (by decide +kernel)

theorem tile126 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(11/16),(3/4)⟩,⟨(1/2),(3/4)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree126 region126 included126) (by decide +kernel)

theorem tile127 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree127 region127 included127) (by decide +kernel)

theorem tile128 : DegreeCovered 5 ⟨⟨(45/32),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(11/16)⟩,⟨(1/2),(3/4)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree128 region128 included128) (by decide +kernel)

theorem tile129 : DegreeCovered 5 ⟨⟨(45/32),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(11/16),(3/4)⟩,⟨(1/2),(3/4)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree129 region129 included129) (by decide +kernel)

theorem tile130 : DegreeCovered 5 ⟨⟨(45/32),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(11/16)⟩,⟨(3/4),1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree130 region130 included130) (by decide +kernel)

theorem tile131 : DegreeCovered 5 ⟨⟨(45/32),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree131 region131 included131) (by decide +kernel)

theorem tile132 : DegreeCovered 5 ⟨⟨(25/16),(15/8)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree132 region132 included132) (by decide +kernel)

theorem tile133 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/4)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree133 region133 included133) (by decide +kernel)

theorem tile134 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨(1/4),(1/2)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree134 region134 included134) (by decide +kernel)

theorem tile135 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(9/16)⟩,⟨0,(1/4)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree135 region135 included135) (by decide +kernel)

theorem tile136 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(11/16)⟩,⟨(9/16),(5/8)⟩,⟨0,(1/4)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree136 region136 included136) (by decide +kernel)

theorem tile137 : DegreeCovered 5 ⟨⟨(55/32),(115/64)⟩,⟨(11/16),(3/4)⟩,⟨(9/16),(5/8)⟩,⟨0,(1/4)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree137 region137 included137) (by decide +kernel)

theorem tile138 : DegreeCovered 5 ⟨⟨(115/64),(15/8)⟩,⟨(11/16),(3/4)⟩,⟨(9/16),(5/8)⟩,⟨0,(1/4)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree138 region138 included138) (by decide +kernel)

theorem tile139 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(9/16)⟩,⟨(1/4),(1/2)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree139 region139 included139) (by decide +kernel)

theorem tile140 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(11/16)⟩,⟨(9/16),(5/8)⟩,⟨(1/4),(1/2)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree140 region140 included140) (by decide +kernel)

theorem tile141 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(11/16),(3/4)⟩,⟨(9/16),(5/8)⟩,⟨(1/4),(1/2)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree141 region141 included141) (by decide +kernel)

theorem tile142 : DegreeCovered 5 ⟨⟨(25/16),(15/8)⟩,⟨(1/2),(5/8)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree142 region142 included142) (by decide +kernel)

theorem tile143 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(11/16)⟩,⟨(5/8),(11/16)⟩,⟨0,(1/4)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree143 region143 included143) (by decide +kernel)

theorem tile144 : DegreeCovered 5 ⟨⟨(25/16),(105/64)⟩,⟨(11/16),(3/4)⟩,⟨(5/8),(11/16)⟩,⟨0,(1/4)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree144 region144 included144) (by decide +kernel)

theorem tile145 : DegreeCovered 5 ⟨⟨(105/64),(55/32)⟩,⟨(11/16),(3/4)⟩,⟨(5/8),(11/16)⟩,⟨0,(1/4)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree145 region145 included145) (by decide +kernel)

theorem tile146 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(3/4)⟩,⟨(11/16),(3/4)⟩,⟨0,(1/4)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree146 region146 included146) (by decide +kernel)

theorem tile147 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(11/16)⟩,⟨(5/8),(11/16)⟩,⟨(1/4),(1/2)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree147 region147 included147) (by decide +kernel)

theorem tile148 : DegreeCovered 5 ⟨⟨(25/16),(105/64)⟩,⟨(11/16),(3/4)⟩,⟨(5/8),(11/16)⟩,⟨(1/4),(1/2)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree148 region148 included148) (by decide +kernel)

theorem tile149 : DegreeCovered 5 ⟨⟨(105/64),(55/32)⟩,⟨(11/16),(3/4)⟩,⟨(5/8),(11/16)⟩,⟨(1/4),(1/2)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree149 region149 included149) (by decide +kernel)

theorem tile150 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(3/4)⟩,⟨(11/16),(3/4)⟩,⟨(1/4),(1/2)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree150 region150 included150) (by decide +kernel)

theorem tile151 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/4)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree151 region151 included151) (by decide +kernel)

theorem tile152 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(1/4),(1/2)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree152 region152 included152) (by decide +kernel)

theorem tile153 : DegreeCovered 5 ⟨⟨(25/16),(15/8)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree153 region153 included153) (by decide +kernel)

theorem tile154 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),(3/4)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree154 region154 included154) (by decide +kernel)

theorem tile155 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨(3/4),1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree155 region155 included155) (by decide +kernel)

theorem tile156 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(9/16)⟩,⟨(1/2),(3/4)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree156 region156 included156) (by decide +kernel)

theorem tile157 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(9/16),(5/8)⟩,⟨(1/2),(3/4)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree157 region157 included157) (by decide +kernel)

theorem tile158 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨(3/4),1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree158 region158 included158) (by decide +kernel)

theorem tile159 : DegreeCovered 5 ⟨⟨(25/16),(15/8)⟩,⟨(1/2),(5/8)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree159 region159 included159) (by decide +kernel)

theorem tile160 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(11/16)⟩,⟨(1/2),(3/4)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree160 region160 included160) (by decide +kernel)

theorem tile161 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(3/4)⟩,⟨(11/16),(3/4)⟩,⟨(1/2),(3/4)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree161 region161 included161) (by decide +kernel)

theorem tile162 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree162 region162 included162) (by decide +kernel)

theorem tile163 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree163 region163 included163) (by decide +kernel)

theorem tile164 : DegreeCovered 5 ⟨⟨(5/4),(15/8)⟩,⟨(3/4),1⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree164 region164 included164) (by decide +kernel)

theorem tile165 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(5/8)⟩,⟨(3/4),(7/8)⟩,⟨0,(1/2)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree165 region165 included165) (by decide +kernel)

theorem tile166 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨0,(1/4)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree166 region166 included166) (by decide +kernel)

theorem tile167 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(1/4),(1/2)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree167 region167 included167) (by decide +kernel)

theorem tile168 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(1/4),(1/2)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree168 region168 included168) (by decide +kernel)

theorem tile169 : DegreeCovered 5 ⟨⟨(45/32),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨0,(1/2)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree169 region169 included169) (by decide +kernel)

theorem tile170 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(3/4)⟩,⟨(7/8),1⟩,⟨0,(1/2)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree170 region170 included170) (by decide +kernel)

theorem tile171 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(5/8)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree171 region171 included171) (by decide +kernel)

theorem tile172 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(11/16)⟩,⟨(3/4),(13/16)⟩,⟨(1/2),(3/4)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree172 region172 included172) (by decide +kernel)

theorem tile173 : DegreeCovered 5 ⟨⟨(5/4),(85/64)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(1/2),(3/4)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree173 region173 included173) (by decide +kernel)

theorem tile174 : DegreeCovered 5 ⟨⟨(85/64),(45/32)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(1/2),(3/4)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree174 region174 included174) (by decide +kernel)

theorem tile175 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(1/2),(3/4)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree175 region175 included175) (by decide +kernel)

theorem tile176 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(11/16)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree176 region176 included176) (by decide +kernel)

theorem tile177 : DegreeCovered 5 ⟨⟨(5/4),(85/64)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),(7/8)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree177 region177 included177) (by decide +kernel)

theorem tile178 : DegreeCovered 5 ⟨⟨(5/4),(85/64)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(7/8),1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree178 region178 included178) (by decide +kernel)

theorem tile179 : DegreeCovered 5 ⟨⟨(85/64),(45/32)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree179 region179 included179) (by decide +kernel)

theorem tile180 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree180 region180 included180) (by decide +kernel)

theorem tile181 : DegreeCovered 5 ⟨⟨(45/32),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree181 region181 included181) (by decide +kernel)

theorem tile182 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(3/4)⟩,⟨(7/8),1⟩,⟨(1/2),1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree182 region182 included182) (by decide +kernel)

theorem tile183 : DegreeCovered 5 ⟨⟨(25/16),(15/8)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree183 region183 included183) (by decide +kernel)

theorem tile184 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(3/4),1⟩,⟨(3/4),1⟩,⟨0,(1/2)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree184 region184 included184) (by decide +kernel)

theorem tile185 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),(3/4)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree185 region185 included185) (by decide +kernel)

theorem tile186 : DegreeCovered 5 ⟨⟨(5/4),(85/64)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),(7/8)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree186 region186 included186) (by decide +kernel)

theorem tile187 : DegreeCovered 5 ⟨⟨(5/4),(85/64)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),(25/32)⟩,⟨(7/8),1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree187 region187 included187) (by decide +kernel)

theorem tile188 : DegreeCovered 5 ⟨⟨(5/4),(165/128)⟩,⟨(3/4),(25/32)⟩,⟨(25/32),(13/16)⟩,⟨(7/8),(15/16)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree188 region188 included188) (by decide +kernel)

theorem tile189 : DegreeCovered 5 ⟨⟨(5/4),(165/128)⟩,⟨(3/4),(25/32)⟩,⟨(25/32),(13/16)⟩,⟨(15/16),1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree189 region189 included189) (by decide +kernel)

theorem tile190 : DegreeCovered 5 ⟨⟨(165/128),(85/64)⟩,⟨(3/4),(25/32)⟩,⟨(25/32),(13/16)⟩,⟨(7/8),1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree190 region190 included190) (by decide +kernel)

theorem tile191 : DegreeCovered 5 ⟨⟨(5/4),(85/64)⟩,⟨(25/32),(13/16)⟩,⟨(25/32),(13/16)⟩,⟨(7/8),1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree191 region191 included191) (by decide +kernel)

theorem tile192 : DegreeCovered 5 ⟨⟨(85/64),(45/32)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree192 region192 included192) (by decide +kernel)

theorem tile193 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree193 region193 included193) (by decide +kernel)

theorem tile194 : DegreeCovered 5 ⟨⟨(5/4),(85/64)⟩,⟨(3/4),(13/16)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),(7/8)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree194 region194 included194) (by decide +kernel)

theorem tile195 : DegreeCovered 5 ⟨⟨(5/4),(85/64)⟩,⟨(3/4),(13/16)⟩,⟨(13/16),(7/8)⟩,⟨(7/8),1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree195 region195 included195) (by decide +kernel)

theorem tile196 : DegreeCovered 5 ⟨⟨(85/64),(45/32)⟩,⟨(3/4),(13/16)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree196 region196 included196) (by decide +kernel)

theorem tile197 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(13/16),(7/8)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree197 region197 included197) (by decide +kernel)

theorem tile198 : DegreeCovered 5 ⟨⟨(45/32),(25/16)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree198 region198 included198) (by decide +kernel)

theorem tile199 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(7/8),1⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree199 region199 included199) (by decide +kernel)

theorem tile200 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(3/4),1⟩,⟨(7/8),1⟩,⟨(1/2),1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree200 region200 included200) (by decide +kernel)

theorem tile201 : DegreeCovered 5 ⟨⟨(25/16),(15/8)⟩,⟨(3/4),1⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree201 region201 included201) (by decide +kernel)

theorem tile202 : DegreeCovered 5 ⟨⟨(15/8),(35/16)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree202 region202 included202) (by decide +kernel)

theorem tile203 : DegreeCovered 5 ⟨⟨(15/8),(65/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(9/16)⟩,⟨0,(1/4)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree203 region203 included203) (by decide +kernel)

theorem tile204 : DegreeCovered 5 ⟨⟨(15/8),(65/32)⟩,⟨(5/8),(11/16)⟩,⟨(9/16),(5/8)⟩,⟨0,(1/4)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree204 region204 included204) (by decide +kernel)

theorem tile205 : DegreeCovered 5 ⟨⟨(15/8),(125/64)⟩,⟨(11/16),(3/4)⟩,⟨(9/16),(5/8)⟩,⟨0,(1/4)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree205 region205 included205) (by decide +kernel)

theorem tile206 : DegreeCovered 5 ⟨⟨(125/64),(65/32)⟩,⟨(11/16),(3/4)⟩,⟨(9/16),(5/8)⟩,⟨0,(1/4)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree206 region206 included206) (by decide +kernel)

theorem tile207 : DegreeCovered 5 ⟨⟨(15/8),(65/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(9/16)⟩,⟨(1/4),(1/2)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree207 region207 included207) (by decide +kernel)

theorem tile208 : DegreeCovered 5 ⟨⟨(15/8),(65/32)⟩,⟨(5/8),(11/16)⟩,⟨(9/16),(5/8)⟩,⟨(1/4),(1/2)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree208 region208 included208) (by decide +kernel)

theorem tile209 : DegreeCovered 5 ⟨⟨(15/8),(65/32)⟩,⟨(11/16),(3/4)⟩,⟨(9/16),(5/8)⟩,⟨(1/4),(1/2)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree209 region209 included209) (by decide +kernel)

theorem tile210 : DegreeCovered 5 ⟨⟨(65/32),(35/16)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree210 region210 included210) (by decide +kernel)

theorem tile211 : DegreeCovered 5 ⟨⟨(15/8),(35/16)⟩,⟨(1/2),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree211 region211 included211) (by decide +kernel)

theorem tile212 : DegreeCovered 5 ⟨⟨(15/8),(35/16)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree212 region212 included212) (by decide +kernel)

theorem tile213 : DegreeCovered 5 ⟨⟨(15/8),(65/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),(3/4)⟩⟩ :=
  checkedTile (resolve bank bank_ok tree213 region213 included213) (by decide +kernel)

theorem tile214 : DegreeCovered 5 ⟨⟨(15/8),(65/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨(3/4),1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree214 region214 included214) (by decide +kernel)

theorem tile215 : DegreeCovered 5 ⟨⟨(65/32),(35/16)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree215 region215 included215) (by decide +kernel)

theorem tile216 : DegreeCovered 5 ⟨⟨(15/8),(35/16)⟩,⟨(1/2),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree216 region216 included216) (by decide +kernel)

theorem tile217 : DegreeCovered 5 ⟨⟨(35/16),(5/2)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree217 region217 included217) (by decide +kernel)

theorem tile218 : DegreeCovered 5 ⟨⟨(15/8),(5/2)⟩,⟨(3/4),1⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree218 region218 included218) (by decide +kernel)

theorem tile219 : DegreeCovered 5 ⟨⟨(15/8),(5/2)⟩,⟨(1/2),1⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree219 region219 included219) (by decide +kernel)

theorem tile220 : DegreeCovered 5 ⟨⟨(5/2),5⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩ :=
  checkedTile (resolve bank bank_ok tree220 region220 included220) (by decide +kernel)

private theorem join0 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := checkedJoin _ .m tile7 tile8 (by decide +kernel) (by decide +kernel)
private theorem join1 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := checkedJoin _ .a tile6 join0 (by decide +kernel) (by decide +kernel)
private theorem join2 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := checkedJoin _ .r tile5 join1 (by decide +kernel) (by decide +kernel)
private theorem join3 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,(1/2)⟩⟩ := checkedJoin _ .s tile4 join2 (by decide +kernel) (by decide +kernel)
private theorem join4 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := checkedJoin _ .m join3 tile9 (by decide +kernel) (by decide +kernel)
private theorem join5 : DegreeCovered 5 ⟨⟨(5/8),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := checkedJoin _ .a tile3 join4 (by decide +kernel) (by decide +kernel)
private theorem join6 : DegreeCovered 5 ⟨⟨(5/8),(5/4)⟩,⟨(1/2),1⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := checkedJoin _ .r join5 tile10 (by decide +kernel) (by decide +kernel)
private theorem join7 : DegreeCovered 5 ⟨⟨(15/16),(35/32)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨0,(1/2)⟩⟩ := checkedJoin _ .m tile13 tile14 (by decide +kernel) (by decide +kernel)
private theorem join8 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(1/8),(1/4)⟩⟩ := checkedJoin _ .s tile18 tile19 (by decide +kernel) (by decide +kernel)
private theorem join9 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨0,(1/4)⟩⟩ := checkedJoin _ .m tile17 join8 (by decide +kernel) (by decide +kernel)
private theorem join10 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨0,(1/4)⟩⟩ := checkedJoin _ .a tile16 join9 (by decide +kernel) (by decide +kernel)
private theorem join11 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨0,(1/4)⟩⟩ := checkedJoin _ .r tile15 join10 (by decide +kernel) (by decide +kernel)
private theorem join12 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨0,(1/4)⟩⟩ := checkedJoin _ .s join11 tile20 (by decide +kernel) (by decide +kernel)
private theorem join13 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(23/32)⟩,⟨(25/32),(13/16)⟩,⟨(1/4),(3/8)⟩⟩ := checkedJoin _ .a tile24 tile25 (by decide +kernel) (by decide +kernel)
private theorem join14 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(25/32),(13/16)⟩,⟨(1/4),(3/8)⟩⟩ := checkedJoin _ .r join13 tile26 (by decide +kernel) (by decide +kernel)
private theorem join15 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(1/4),(3/8)⟩⟩ := checkedJoin _ .s tile23 join14 (by decide +kernel) (by decide +kernel)
private theorem join16 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(23/32)⟩,⟨(25/32),(13/16)⟩,⟨(3/8),(1/2)⟩⟩ := checkedJoin _ .a tile28 tile29 (by decide +kernel) (by decide +kernel)
private theorem join17 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(25/32),(13/16)⟩,⟨(3/8),(1/2)⟩⟩ := checkedJoin _ .r join16 tile30 (by decide +kernel) (by decide +kernel)
private theorem join18 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(3/8),(1/2)⟩⟩ := checkedJoin _ .s tile27 join17 (by decide +kernel) (by decide +kernel)
private theorem join19 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(1/4),(1/2)⟩⟩ := checkedJoin _ .m join15 join18 (by decide +kernel) (by decide +kernel)
private theorem join20 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(1/4),(1/2)⟩⟩ := checkedJoin _ .a tile22 join19 (by decide +kernel) (by decide +kernel)
private theorem join21 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(1/4),(1/2)⟩⟩ := checkedJoin _ .r tile21 join20 (by decide +kernel) (by decide +kernel)
private theorem join22 : DegreeCovered 5 ⟨⟨(35/32),(75/64)⟩,⟨(11/16),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(1/4),(1/2)⟩⟩ := checkedJoin _ .m tile32 tile33 (by decide +kernel) (by decide +kernel)
private theorem join23 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(1/4),(1/2)⟩⟩ := checkedJoin _ .m tile34 tile35 (by decide +kernel) (by decide +kernel)
private theorem join24 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(1/4),(1/2)⟩⟩ := checkedJoin _ .a join22 join23 (by decide +kernel) (by decide +kernel)
private theorem join25 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(1/4),(1/2)⟩⟩ := checkedJoin _ .r tile31 join24 (by decide +kernel) (by decide +kernel)
private theorem join26 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨(1/4),(1/2)⟩⟩ := checkedJoin _ .s join21 join25 (by decide +kernel) (by decide +kernel)
private theorem join27 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨0,(1/2)⟩⟩ := checkedJoin _ .m join12 join26 (by decide +kernel) (by decide +kernel)
private theorem join28 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨0,(1/2)⟩⟩ := checkedJoin _ .a join7 join27 (by decide +kernel) (by decide +kernel)
private theorem join29 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨0,(1/2)⟩⟩ := checkedJoin _ .r tile12 join28 (by decide +kernel) (by decide +kernel)
private theorem join30 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),1⟩,⟨0,(1/2)⟩⟩ := checkedJoin _ .s join29 tile36 (by decide +kernel) (by decide +kernel)
private theorem join31 : DegreeCovered 5 ⟨⟨(15/16),(35/32)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .m tile38 tile39 (by decide +kernel) (by decide +kernel)
private theorem join32 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(25/32),(13/16)⟩,⟨(1/2),(5/8)⟩⟩ := checkedJoin _ .r tile43 tile44 (by decide +kernel) (by decide +kernel)
private theorem join33 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(1/2),(5/8)⟩⟩ := checkedJoin _ .s tile42 join32 (by decide +kernel) (by decide +kernel)
private theorem join34 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(5/8),(3/4)⟩⟩ := checkedJoin _ .s tile45 tile46 (by decide +kernel) (by decide +kernel)
private theorem join35 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(1/2),(3/4)⟩⟩ := checkedJoin _ .m join33 join34 (by decide +kernel) (by decide +kernel)
private theorem join36 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(1/2),(3/4)⟩⟩ := checkedJoin _ .a tile41 join35 (by decide +kernel) (by decide +kernel)
private theorem join37 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(1/2),(3/4)⟩⟩ := checkedJoin _ .r tile40 join36 (by decide +kernel) (by decide +kernel)
private theorem join38 : DegreeCovered 5 ⟨⟨(35/32),(75/64)⟩,⟨(11/16),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(1/2),(3/4)⟩⟩ := checkedJoin _ .m tile48 tile49 (by decide +kernel) (by decide +kernel)
private theorem join39 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(1/2),(3/4)⟩⟩ := checkedJoin _ .m tile50 tile51 (by decide +kernel) (by decide +kernel)
private theorem join40 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(1/2),(3/4)⟩⟩ := checkedJoin _ .a join38 join39 (by decide +kernel) (by decide +kernel)
private theorem join41 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(1/2),(3/4)⟩⟩ := checkedJoin _ .r tile47 join40 (by decide +kernel) (by decide +kernel)
private theorem join42 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),(3/4)⟩⟩ := checkedJoin _ .s join37 join41 (by decide +kernel) (by decide +kernel)
private theorem join43 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .m tile54 tile55 (by decide +kernel) (by decide +kernel)
private theorem join44 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .a tile53 join43 (by decide +kernel) (by decide +kernel)
private theorem join45 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .r tile52 join44 (by decide +kernel) (by decide +kernel)
private theorem join46 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .m tile58 tile59 (by decide +kernel) (by decide +kernel)
private theorem join47 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(11/16),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .a tile57 join46 (by decide +kernel) (by decide +kernel)
private theorem join48 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .r tile56 join47 (by decide +kernel) (by decide +kernel)
private theorem join49 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .s join45 join48 (by decide +kernel) (by decide +kernel)
private theorem join50 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .m join42 join49 (by decide +kernel) (by decide +kernel)
private theorem join51 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .a join31 join50 (by decide +kernel) (by decide +kernel)
private theorem join52 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .r tile37 join51 (by decide +kernel) (by decide +kernel)
private theorem join53 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),1⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .s join52 tile60 (by decide +kernel) (by decide +kernel)
private theorem join54 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ := checkedJoin _ .m join30 join53 (by decide +kernel) (by decide +kernel)
private theorem join55 : DegreeCovered 5 ⟨⟨(5/8),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ := checkedJoin _ .a tile11 join54 (by decide +kernel) (by decide +kernel)
private theorem join56 : DegreeCovered 5 ⟨⟨(105/128),(55/64)⟩,⟨(13/16),(27/32)⟩,⟨(31/32),1⟩,⟨(7/8),1⟩⟩ := checkedJoin _ .m tile70 tile71 (by decide +kernel) (by decide +kernel)
private theorem join57 : DegreeCovered 5 ⟨⟨(25/32),(55/64)⟩,⟨(13/16),(27/32)⟩,⟨(31/32),1⟩,⟨(7/8),1⟩⟩ := checkedJoin _ .a tile69 join56 (by decide +kernel) (by decide +kernel)
private theorem join58 : DegreeCovered 5 ⟨⟨(25/32),(55/64)⟩,⟨(13/16),(7/8)⟩,⟨(31/32),1⟩,⟨(7/8),1⟩⟩ := checkedJoin _ .r join57 tile72 (by decide +kernel) (by decide +kernel)
private theorem join59 : DegreeCovered 5 ⟨⟨(25/32),(55/64)⟩,⟨(13/16),(7/8)⟩,⟨(15/16),1⟩,⟨(7/8),1⟩⟩ := checkedJoin _ .s tile68 join58 (by decide +kernel) (by decide +kernel)
private theorem join60 : DegreeCovered 5 ⟨⟨(25/32),(55/64)⟩,⟨(13/16),(7/8)⟩,⟨(15/16),1⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .m tile67 join59 (by decide +kernel) (by decide +kernel)
private theorem join61 : DegreeCovered 5 ⟨⟨(55/64),(115/128)⟩,⟨(27/32),(7/8)⟩,⟨(31/32),1⟩,⟨(15/16),1⟩⟩ := checkedJoin _ .s tile77 tile78 (by decide +kernel) (by decide +kernel)
private theorem join62 : DegreeCovered 5 ⟨⟨(55/64),(115/128)⟩,⟨(27/32),(7/8)⟩,⟨(31/32),1⟩,⟨(7/8),1⟩⟩ := checkedJoin _ .m tile76 join61 (by decide +kernel) (by decide +kernel)
private theorem join63 : DegreeCovered 5 ⟨⟨(55/64),(15/16)⟩,⟨(27/32),(7/8)⟩,⟨(31/32),1⟩,⟨(7/8),1⟩⟩ := checkedJoin _ .a join62 tile79 (by decide +kernel) (by decide +kernel)
private theorem join64 : DegreeCovered 5 ⟨⟨(55/64),(15/16)⟩,⟨(13/16),(7/8)⟩,⟨(31/32),1⟩,⟨(7/8),1⟩⟩ := checkedJoin _ .r tile75 join63 (by decide +kernel) (by decide +kernel)
private theorem join65 : DegreeCovered 5 ⟨⟨(55/64),(15/16)⟩,⟨(13/16),(7/8)⟩,⟨(15/16),1⟩,⟨(7/8),1⟩⟩ := checkedJoin _ .s tile74 join64 (by decide +kernel) (by decide +kernel)
private theorem join66 : DegreeCovered 5 ⟨⟨(55/64),(15/16)⟩,⟨(13/16),(7/8)⟩,⟨(15/16),1⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .m tile73 join65 (by decide +kernel) (by decide +kernel)
private theorem join67 : DegreeCovered 5 ⟨⟨(25/32),(15/16)⟩,⟨(13/16),(7/8)⟩,⟨(15/16),1⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .a join60 join66 (by decide +kernel) (by decide +kernel)
private theorem join68 : DegreeCovered 5 ⟨⟨(25/32),(15/16)⟩,⟨(3/4),(7/8)⟩,⟨(15/16),1⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .r tile66 join67 (by decide +kernel) (by decide +kernel)
private theorem join69 : DegreeCovered 5 ⟨⟨(25/32),(15/16)⟩,⟨(3/4),(7/8)⟩,⟨(7/8),1⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .s tile65 join68 (by decide +kernel) (by decide +kernel)
private theorem join70 : DegreeCovered 5 ⟨⟨(25/32),(15/16)⟩,⟨(3/4),(7/8)⟩,⟨(7/8),1⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .m tile64 join69 (by decide +kernel) (by decide +kernel)
private theorem join71 : DegreeCovered 5 ⟨⟨(5/8),(15/16)⟩,⟨(3/4),(7/8)⟩,⟨(7/8),1⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .a tile63 join70 (by decide +kernel) (by decide +kernel)
private theorem join72 : DegreeCovered 5 ⟨⟨(25/32),(15/16)⟩,⟨(7/8),1⟩,⟨(15/16),1⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .r tile83 tile84 (by decide +kernel) (by decide +kernel)
private theorem join73 : DegreeCovered 5 ⟨⟨(25/32),(15/16)⟩,⟨(7/8),1⟩,⟨(7/8),1⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .s tile82 join72 (by decide +kernel) (by decide +kernel)
private theorem join74 : DegreeCovered 5 ⟨⟨(25/32),(15/16)⟩,⟨(7/8),1⟩,⟨(7/8),1⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .m tile81 join73 (by decide +kernel) (by decide +kernel)
private theorem join75 : DegreeCovered 5 ⟨⟨(5/8),(15/16)⟩,⟨(7/8),1⟩,⟨(7/8),1⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .a tile80 join74 (by decide +kernel) (by decide +kernel)
private theorem join76 : DegreeCovered 5 ⟨⟨(5/8),(15/16)⟩,⟨(3/4),1⟩,⟨(7/8),1⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .r join71 join75 (by decide +kernel) (by decide +kernel)
private theorem join77 : DegreeCovered 5 ⟨⟨(5/8),(15/16)⟩,⟨(3/4),1⟩,⟨(3/4),1⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .s tile62 join76 (by decide +kernel) (by decide +kernel)
private theorem join78 : DegreeCovered 5 ⟨⟨(5/8),(15/16)⟩,⟨(3/4),1⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ := checkedJoin _ .m tile61 join77 (by decide +kernel) (by decide +kernel)
private theorem join79 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .m tile89 tile90 (by decide +kernel) (by decide +kernel)
private theorem join80 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .a tile88 join79 (by decide +kernel) (by decide +kernel)
private theorem join81 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .r join80 tile91 (by decide +kernel) (by decide +kernel)
private theorem join82 : DegreeCovered 5 ⟨⟨(35/32),(75/64)⟩,⟨(3/4),(13/16)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .m tile92 tile93 (by decide +kernel) (by decide +kernel)
private theorem join83 : DegreeCovered 5 ⟨⟨(75/64),(155/128)⟩,⟨(3/4),(25/32)⟩,⟨(13/16),(27/32)⟩,⟨(7/8),1⟩⟩ := checkedJoin _ .m tile95 tile96 (by decide +kernel) (by decide +kernel)
private theorem join84 : DegreeCovered 5 ⟨⟨(155/128),(5/4)⟩,⟨(3/4),(25/32)⟩,⟨(13/16),(27/32)⟩,⟨(7/8),1⟩⟩ := checkedJoin _ .m tile97 tile98 (by decide +kernel) (by decide +kernel)
private theorem join85 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(3/4),(25/32)⟩,⟨(13/16),(27/32)⟩,⟨(7/8),1⟩⟩ := checkedJoin _ .a join83 join84 (by decide +kernel) (by decide +kernel)
private theorem join86 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(3/4),(13/16)⟩,⟨(13/16),(27/32)⟩,⟨(7/8),1⟩⟩ := checkedJoin _ .r join85 tile99 (by decide +kernel) (by decide +kernel)
private theorem join87 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(3/4),(13/16)⟩,⟨(13/16),(7/8)⟩,⟨(7/8),1⟩⟩ := checkedJoin _ .s join86 tile100 (by decide +kernel) (by decide +kernel)
private theorem join88 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(3/4),(13/16)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .m tile94 join87 (by decide +kernel) (by decide +kernel)
private theorem join89 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(3/4),(13/16)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .a join82 join88 (by decide +kernel) (by decide +kernel)
private theorem join90 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(3/4),(7/8)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .r join89 tile101 (by decide +kernel) (by decide +kernel)
private theorem join91 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .s join81 join90 (by decide +kernel) (by decide +kernel)
private theorem join92 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .m tile87 join91 (by decide +kernel) (by decide +kernel)
private theorem join93 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .a tile86 join92 (by decide +kernel) (by decide +kernel)
private theorem join94 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(3/4),1⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .r join93 tile102 (by decide +kernel) (by decide +kernel)
private theorem join95 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(3/4),1⟩,⟨(3/4),1⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .s join94 tile103 (by decide +kernel) (by decide +kernel)
private theorem join96 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(3/4),1⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ := checkedJoin _ .m tile85 join95 (by decide +kernel) (by decide +kernel)
private theorem join97 : DegreeCovered 5 ⟨⟨(5/8),(5/4)⟩,⟨(3/4),1⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ := checkedJoin _ .a join78 join96 (by decide +kernel) (by decide +kernel)
private theorem join98 : DegreeCovered 5 ⟨⟨(5/8),(5/4)⟩,⟨(1/2),1⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ := checkedJoin _ .r join55 join97 (by decide +kernel) (by decide +kernel)
private theorem join99 : DegreeCovered 5 ⟨⟨(5/8),(5/4)⟩,⟨(1/2),1⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := checkedJoin _ .s join6 join98 (by decide +kernel) (by decide +kernel)
private theorem join100 : DegreeCovered 5 ⟨⟨0,(5/4)⟩,⟨(1/2),1⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := checkedJoin _ .a tile2 join99 (by decide +kernel) (by decide +kernel)
private theorem join101 : DegreeCovered 5 ⟨⟨0,(5/4)⟩,⟨0,1⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := checkedJoin _ .r tile1 join100 (by decide +kernel) (by decide +kernel)
private theorem join102 : DegreeCovered 5 ⟨⟨0,(5/4)⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩ := checkedJoin _ .s tile0 join101 (by decide +kernel) (by decide +kernel)
private theorem join103 : DegreeCovered 5 ⟨⟨(15/8),(35/16)⟩,⟨(1/2),(3/4)⟩,⟨(1/4),(1/2)⟩,⟨0,1⟩⟩ := checkedJoin _ .m tile107 tile108 (by decide +kernel) (by decide +kernel)
private theorem join104 : DegreeCovered 5 ⟨⟨(15/8),(5/2)⟩,⟨(1/2),(3/4)⟩,⟨(1/4),(1/2)⟩,⟨0,1⟩⟩ := checkedJoin _ .a join103 tile109 (by decide +kernel) (by decide +kernel)
private theorem join105 : DegreeCovered 5 ⟨⟨(15/8),(5/2)⟩,⟨(1/2),1⟩,⟨(1/4),(1/2)⟩,⟨0,1⟩⟩ := checkedJoin _ .r join104 tile110 (by decide +kernel) (by decide +kernel)
private theorem join106 : DegreeCovered 5 ⟨⟨(15/8),(5/2)⟩,⟨(1/2),1⟩,⟨0,(1/2)⟩,⟨0,1⟩⟩ := checkedJoin _ .s tile106 join105 (by decide +kernel) (by decide +kernel)
private theorem join107 : DegreeCovered 5 ⟨⟨(5/4),(5/2)⟩,⟨(1/2),1⟩,⟨0,(1/2)⟩,⟨0,1⟩⟩ := checkedJoin _ .a tile105 join106 (by decide +kernel) (by decide +kernel)
private theorem join108 : DegreeCovered 5 ⟨⟨(5/4),(5/2)⟩,⟨0,1⟩,⟨0,(1/2)⟩,⟨0,1⟩⟩ := checkedJoin _ .r tile104 join107 (by decide +kernel) (by decide +kernel)
private theorem join109 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/4)⟩⟩ := checkedJoin _ .s tile114 tile115 (by decide +kernel) (by decide +kernel)
private theorem join110 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(1/4),(1/2)⟩⟩ := checkedJoin _ .s tile116 tile117 (by decide +kernel) (by decide +kernel)
private theorem join111 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := checkedJoin _ .m join109 join110 (by decide +kernel) (by decide +kernel)
private theorem join112 : DegreeCovered 5 ⟨⟨(45/32),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/4)⟩⟩ := checkedJoin _ .s tile118 tile119 (by decide +kernel) (by decide +kernel)
private theorem join113 : DegreeCovered 5 ⟨⟨(45/32),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(11/16),(3/4)⟩,⟨(1/4),(1/2)⟩⟩ := checkedJoin _ .r tile121 tile122 (by decide +kernel) (by decide +kernel)
private theorem join114 : DegreeCovered 5 ⟨⟨(45/32),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(1/4),(1/2)⟩⟩ := checkedJoin _ .s tile120 join113 (by decide +kernel) (by decide +kernel)
private theorem join115 : DegreeCovered 5 ⟨⟨(45/32),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := checkedJoin _ .m join112 join114 (by decide +kernel) (by decide +kernel)
private theorem join116 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := checkedJoin _ .a join111 join115 (by decide +kernel) (by decide +kernel)
private theorem join117 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := checkedJoin _ .r tile113 join116 (by decide +kernel) (by decide +kernel)
private theorem join118 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,(1/2)⟩⟩ := checkedJoin _ .s tile112 join117 (by decide +kernel) (by decide +kernel)
private theorem join119 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(3/4)⟩⟩ := checkedJoin _ .s tile125 tile126 (by decide +kernel) (by decide +kernel)
private theorem join120 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .m join119 tile127 (by decide +kernel) (by decide +kernel)
private theorem join121 : DegreeCovered 5 ⟨⟨(45/32),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(3/4)⟩⟩ := checkedJoin _ .s tile128 tile129 (by decide +kernel) (by decide +kernel)
private theorem join122 : DegreeCovered 5 ⟨⟨(45/32),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .s tile130 tile131 (by decide +kernel) (by decide +kernel)
private theorem join123 : DegreeCovered 5 ⟨⟨(45/32),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .m join121 join122 (by decide +kernel) (by decide +kernel)
private theorem join124 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .a join120 join123 (by decide +kernel) (by decide +kernel)
private theorem join125 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .r tile124 join124 (by decide +kernel) (by decide +kernel)
private theorem join126 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .s tile123 join125 (by decide +kernel) (by decide +kernel)
private theorem join127 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := checkedJoin _ .m join118 join126 (by decide +kernel) (by decide +kernel)
private theorem join128 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ := checkedJoin _ .m tile133 tile134 (by decide +kernel) (by decide +kernel)
private theorem join129 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(11/16),(3/4)⟩,⟨(9/16),(5/8)⟩,⟨0,(1/4)⟩⟩ := checkedJoin _ .a tile137 tile138 (by decide +kernel) (by decide +kernel)
private theorem join130 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(9/16),(5/8)⟩,⟨0,(1/4)⟩⟩ := checkedJoin _ .r tile136 join129 (by decide +kernel) (by decide +kernel)
private theorem join131 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/4)⟩⟩ := checkedJoin _ .s tile135 join130 (by decide +kernel) (by decide +kernel)
private theorem join132 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(9/16),(5/8)⟩,⟨(1/4),(1/2)⟩⟩ := checkedJoin _ .r tile140 tile141 (by decide +kernel) (by decide +kernel)
private theorem join133 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨(1/4),(1/2)⟩⟩ := checkedJoin _ .s tile139 join132 (by decide +kernel) (by decide +kernel)
private theorem join134 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ := checkedJoin _ .m join131 join133 (by decide +kernel) (by decide +kernel)
private theorem join135 : DegreeCovered 5 ⟨⟨(25/16),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ := checkedJoin _ .a join128 join134 (by decide +kernel) (by decide +kernel)
private theorem join136 : DegreeCovered 5 ⟨⟨(25/16),(15/8)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ := checkedJoin _ .r tile132 join135 (by decide +kernel) (by decide +kernel)
private theorem join137 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(11/16),(3/4)⟩,⟨(5/8),(11/16)⟩,⟨0,(1/4)⟩⟩ := checkedJoin _ .a tile144 tile145 (by decide +kernel) (by decide +kernel)
private theorem join138 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(11/16)⟩,⟨0,(1/4)⟩⟩ := checkedJoin _ .r tile143 join137 (by decide +kernel) (by decide +kernel)
private theorem join139 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/4)⟩⟩ := checkedJoin _ .s join138 tile146 (by decide +kernel) (by decide +kernel)
private theorem join140 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(11/16),(3/4)⟩,⟨(5/8),(11/16)⟩,⟨(1/4),(1/2)⟩⟩ := checkedJoin _ .a tile148 tile149 (by decide +kernel) (by decide +kernel)
private theorem join141 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(11/16)⟩,⟨(1/4),(1/2)⟩⟩ := checkedJoin _ .r tile147 join140 (by decide +kernel) (by decide +kernel)
private theorem join142 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(1/4),(1/2)⟩⟩ := checkedJoin _ .s join141 tile150 (by decide +kernel) (by decide +kernel)
private theorem join143 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := checkedJoin _ .m join139 join142 (by decide +kernel) (by decide +kernel)
private theorem join144 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := checkedJoin _ .m tile151 tile152 (by decide +kernel) (by decide +kernel)
private theorem join145 : DegreeCovered 5 ⟨⟨(25/16),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := checkedJoin _ .a join143 join144 (by decide +kernel) (by decide +kernel)
private theorem join146 : DegreeCovered 5 ⟨⟨(25/16),(15/8)⟩,⟨(1/2),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ := checkedJoin _ .r tile142 join145 (by decide +kernel) (by decide +kernel)
private theorem join147 : DegreeCovered 5 ⟨⟨(25/16),(15/8)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,(1/2)⟩⟩ := checkedJoin _ .s join136 join146 (by decide +kernel) (by decide +kernel)
private theorem join148 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .m tile154 tile155 (by decide +kernel) (by decide +kernel)
private theorem join149 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),(3/4)⟩⟩ := checkedJoin _ .s tile156 tile157 (by decide +kernel) (by decide +kernel)
private theorem join150 : DegreeCovered 5 ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .m join149 tile158 (by decide +kernel) (by decide +kernel)
private theorem join151 : DegreeCovered 5 ⟨⟨(25/16),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .a join148 join150 (by decide +kernel) (by decide +kernel)
private theorem join152 : DegreeCovered 5 ⟨⟨(25/16),(15/8)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .r tile153 join151 (by decide +kernel) (by decide +kernel)
private theorem join153 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(3/4)⟩⟩ := checkedJoin _ .s tile160 tile161 (by decide +kernel) (by decide +kernel)
private theorem join154 : DegreeCovered 5 ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .m join153 tile162 (by decide +kernel) (by decide +kernel)
private theorem join155 : DegreeCovered 5 ⟨⟨(25/16),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .a join154 tile163 (by decide +kernel) (by decide +kernel)
private theorem join156 : DegreeCovered 5 ⟨⟨(25/16),(15/8)⟩,⟨(1/2),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .r tile159 join155 (by decide +kernel) (by decide +kernel)
private theorem join157 : DegreeCovered 5 ⟨⟨(25/16),(15/8)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .s join152 join156 (by decide +kernel) (by decide +kernel)
private theorem join158 : DegreeCovered 5 ⟨⟨(25/16),(15/8)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := checkedJoin _ .m join147 join157 (by decide +kernel) (by decide +kernel)
private theorem join159 : DegreeCovered 5 ⟨⟨(5/4),(15/8)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := checkedJoin _ .a join127 join158 (by decide +kernel) (by decide +kernel)
private theorem join160 : DegreeCovered 5 ⟨⟨(5/4),(15/8)⟩,⟨(1/2),1⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := checkedJoin _ .r join159 tile164 (by decide +kernel) (by decide +kernel)
private theorem join161 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨(1/4),(1/2)⟩⟩ := checkedJoin _ .s tile167 tile168 (by decide +kernel) (by decide +kernel)
private theorem join162 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨0,(1/2)⟩⟩ := checkedJoin _ .m tile166 join161 (by decide +kernel) (by decide +kernel)
private theorem join163 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨0,(1/2)⟩⟩ := checkedJoin _ .a join162 tile169 (by decide +kernel) (by decide +kernel)
private theorem join164 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨0,(1/2)⟩⟩ := checkedJoin _ .r tile165 join163 (by decide +kernel) (by decide +kernel)
private theorem join165 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),1⟩,⟨0,(1/2)⟩⟩ := checkedJoin _ .s join164 tile170 (by decide +kernel) (by decide +kernel)
private theorem join166 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(1/2),(3/4)⟩⟩ := checkedJoin _ .a tile173 tile174 (by decide +kernel) (by decide +kernel)
private theorem join167 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(1/2),(3/4)⟩⟩ := checkedJoin _ .r tile172 join166 (by decide +kernel) (by decide +kernel)
private theorem join168 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),(3/4)⟩⟩ := checkedJoin _ .s join167 tile175 (by decide +kernel) (by decide +kernel)
private theorem join169 : DegreeCovered 5 ⟨⟨(5/4),(85/64)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .m tile177 tile178 (by decide +kernel) (by decide +kernel)
private theorem join170 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .a join169 tile179 (by decide +kernel) (by decide +kernel)
private theorem join171 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .r tile176 join170 (by decide +kernel) (by decide +kernel)
private theorem join172 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .s join171 tile180 (by decide +kernel) (by decide +kernel)
private theorem join173 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .m join168 join172 (by decide +kernel) (by decide +kernel)
private theorem join174 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .a join173 tile181 (by decide +kernel) (by decide +kernel)
private theorem join175 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .r tile171 join174 (by decide +kernel) (by decide +kernel)
private theorem join176 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),1⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .s join175 tile182 (by decide +kernel) (by decide +kernel)
private theorem join177 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ := checkedJoin _ .m join165 join176 (by decide +kernel) (by decide +kernel)
private theorem join178 : DegreeCovered 5 ⟨⟨(5/4),(15/8)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ := checkedJoin _ .a join177 tile183 (by decide +kernel) (by decide +kernel)
private theorem join179 : DegreeCovered 5 ⟨⟨(5/4),(165/128)⟩,⟨(3/4),(25/32)⟩,⟨(25/32),(13/16)⟩,⟨(7/8),1⟩⟩ := checkedJoin _ .m tile188 tile189 (by decide +kernel) (by decide +kernel)
private theorem join180 : DegreeCovered 5 ⟨⟨(5/4),(85/64)⟩,⟨(3/4),(25/32)⟩,⟨(25/32),(13/16)⟩,⟨(7/8),1⟩⟩ := checkedJoin _ .a join179 tile190 (by decide +kernel) (by decide +kernel)
private theorem join181 : DegreeCovered 5 ⟨⟨(5/4),(85/64)⟩,⟨(3/4),(13/16)⟩,⟨(25/32),(13/16)⟩,⟨(7/8),1⟩⟩ := checkedJoin _ .r join180 tile191 (by decide +kernel) (by decide +kernel)
private theorem join182 : DegreeCovered 5 ⟨⟨(5/4),(85/64)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),(13/16)⟩,⟨(7/8),1⟩⟩ := checkedJoin _ .s tile187 join181 (by decide +kernel) (by decide +kernel)
private theorem join183 : DegreeCovered 5 ⟨⟨(5/4),(85/64)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .m tile186 join182 (by decide +kernel) (by decide +kernel)
private theorem join184 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .a join183 tile192 (by decide +kernel) (by decide +kernel)
private theorem join185 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .r join184 tile193 (by decide +kernel) (by decide +kernel)
private theorem join186 : DegreeCovered 5 ⟨⟨(5/4),(85/64)⟩,⟨(3/4),(13/16)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .m tile194 tile195 (by decide +kernel) (by decide +kernel)
private theorem join187 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(3/4),(13/16)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .a join186 tile196 (by decide +kernel) (by decide +kernel)
private theorem join188 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(3/4),(7/8)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .r join187 tile197 (by decide +kernel) (by decide +kernel)
private theorem join189 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),1⟩⟩ := checkedJoin _ .s join185 join188 (by decide +kernel) (by decide +kernel)
private theorem join190 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .m tile185 join189 (by decide +kernel) (by decide +kernel)
private theorem join191 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .a join190 tile198 (by decide +kernel) (by decide +kernel)
private theorem join192 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(3/4),1⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .r join191 tile199 (by decide +kernel) (by decide +kernel)
private theorem join193 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(3/4),1⟩,⟨(3/4),1⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .s join192 tile200 (by decide +kernel) (by decide +kernel)
private theorem join194 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(3/4),1⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ := checkedJoin _ .m tile184 join193 (by decide +kernel) (by decide +kernel)
private theorem join195 : DegreeCovered 5 ⟨⟨(5/4),(15/8)⟩,⟨(3/4),1⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ := checkedJoin _ .a join194 tile201 (by decide +kernel) (by decide +kernel)
private theorem join196 : DegreeCovered 5 ⟨⟨(5/4),(15/8)⟩,⟨(1/2),1⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ := checkedJoin _ .r join178 join195 (by decide +kernel) (by decide +kernel)
private theorem join197 : DegreeCovered 5 ⟨⟨(5/4),(15/8)⟩,⟨(1/2),1⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := checkedJoin _ .s join160 join196 (by decide +kernel) (by decide +kernel)
private theorem join198 : DegreeCovered 5 ⟨⟨(15/8),(65/32)⟩,⟨(11/16),(3/4)⟩,⟨(9/16),(5/8)⟩,⟨0,(1/4)⟩⟩ := checkedJoin _ .a tile205 tile206 (by decide +kernel) (by decide +kernel)
private theorem join199 : DegreeCovered 5 ⟨⟨(15/8),(65/32)⟩,⟨(5/8),(3/4)⟩,⟨(9/16),(5/8)⟩,⟨0,(1/4)⟩⟩ := checkedJoin _ .r tile204 join198 (by decide +kernel) (by decide +kernel)
private theorem join200 : DegreeCovered 5 ⟨⟨(15/8),(65/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/4)⟩⟩ := checkedJoin _ .s tile203 join199 (by decide +kernel) (by decide +kernel)
private theorem join201 : DegreeCovered 5 ⟨⟨(15/8),(65/32)⟩,⟨(5/8),(3/4)⟩,⟨(9/16),(5/8)⟩,⟨(1/4),(1/2)⟩⟩ := checkedJoin _ .r tile208 tile209 (by decide +kernel) (by decide +kernel)
private theorem join202 : DegreeCovered 5 ⟨⟨(15/8),(65/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨(1/4),(1/2)⟩⟩ := checkedJoin _ .s tile207 join201 (by decide +kernel) (by decide +kernel)
private theorem join203 : DegreeCovered 5 ⟨⟨(15/8),(65/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ := checkedJoin _ .m join200 join202 (by decide +kernel) (by decide +kernel)
private theorem join204 : DegreeCovered 5 ⟨⟨(15/8),(35/16)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ := checkedJoin _ .a join203 tile210 (by decide +kernel) (by decide +kernel)
private theorem join205 : DegreeCovered 5 ⟨⟨(15/8),(35/16)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ := checkedJoin _ .r tile202 join204 (by decide +kernel) (by decide +kernel)
private theorem join206 : DegreeCovered 5 ⟨⟨(15/8),(35/16)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,(1/2)⟩⟩ := checkedJoin _ .s join205 tile211 (by decide +kernel) (by decide +kernel)
private theorem join207 : DegreeCovered 5 ⟨⟨(15/8),(65/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .m tile213 tile214 (by decide +kernel) (by decide +kernel)
private theorem join208 : DegreeCovered 5 ⟨⟨(15/8),(35/16)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .a join207 tile215 (by decide +kernel) (by decide +kernel)
private theorem join209 : DegreeCovered 5 ⟨⟨(15/8),(35/16)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .r tile212 join208 (by decide +kernel) (by decide +kernel)
private theorem join210 : DegreeCovered 5 ⟨⟨(15/8),(35/16)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),1⟩⟩ := checkedJoin _ .s join209 tile216 (by decide +kernel) (by decide +kernel)
private theorem join211 : DegreeCovered 5 ⟨⟨(15/8),(35/16)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := checkedJoin _ .m join206 join210 (by decide +kernel) (by decide +kernel)
private theorem join212 : DegreeCovered 5 ⟨⟨(15/8),(5/2)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := checkedJoin _ .a join211 tile217 (by decide +kernel) (by decide +kernel)
private theorem join213 : DegreeCovered 5 ⟨⟨(15/8),(5/2)⟩,⟨(1/2),1⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ := checkedJoin _ .r join212 tile218 (by decide +kernel) (by decide +kernel)
private theorem join214 : DegreeCovered 5 ⟨⟨(15/8),(5/2)⟩,⟨(1/2),1⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := checkedJoin _ .s join213 tile219 (by decide +kernel) (by decide +kernel)
private theorem join215 : DegreeCovered 5 ⟨⟨(5/4),(5/2)⟩,⟨(1/2),1⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := checkedJoin _ .a join197 join214 (by decide +kernel) (by decide +kernel)
private theorem join216 : DegreeCovered 5 ⟨⟨(5/4),(5/2)⟩,⟨0,1⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ := checkedJoin _ .r tile111 join215 (by decide +kernel) (by decide +kernel)
private theorem join217 : DegreeCovered 5 ⟨⟨(5/4),(5/2)⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩ := checkedJoin _ .s join108 join216 (by decide +kernel) (by decide +kernel)
private theorem join218 : DegreeCovered 5 ⟨⟨0,(5/2)⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩ := checkedJoin _ .a join102 join217 (by decide +kernel) (by decide +kernel)
private theorem join219 : DegreeCovered 5 ⟨⟨0,5⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩ := checkedJoin _ .a join218 tile220 (by decide +kernel) (by decide +kernel)

theorem covered : DegreeCovered 5 inner := join219

end Borcea.LowDegreeCover.FastSixTail
