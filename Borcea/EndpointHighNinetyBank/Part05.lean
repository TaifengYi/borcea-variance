import Borcea.EndpointHighNinetyRows
import Borcea.EndpointHighNinetyBank.Prices05
import Borcea.EndpointHighNinetyBank.Part04

namespace Borcea.HighDrift.Ninety.Bank299

set_option maxRecDepth 100000

theorem r148 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,1,2⟩ :=
  Receipt.splitBox _ .radius (31/80) r149 r150

theorem r132 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,1,2⟩ :=
  Receipt.splitBox _ .degree 324 r133 r148

theorem r153 : Receipt ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ ⟨.split,128,108,0,(949/1000),(2023/10000),(6/25),(303/1000)⟩ 825916690522849 Borcea.HighDrift.Light.Ninety299.n153 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r154 : Receipt ⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ :=
  counted_leaf ⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ ⟨.split,128,107,0,(949/1000),(129/625),(27/100),(329/1000)⟩ 718352576916191 Borcea.HighDrift.Light.Ninety299.n154 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r152 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ :=
  Receipt.splitBox _ .radius (31/80) r153 r154

theorem r155 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,1,2⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,1,2⟩ ⟨.split,64,54,0,(949/1000),(507/2500),(6/25),(38/125)⟩ 46452782821802 Borcea.HighDrift.Light.Ninety299.n155 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r151 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,1,2⟩ :=
  Receipt.splitBox _ .degree 324 r152 r155

theorem r131 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,1,2⟩ :=
  Receipt.splitBox _ .ratio (2/5) r132 r151

theorem r127 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,2⟩ :=
  Receipt.splitBox _ .angle (3/4) r128 r131

theorem r159 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(1/2),(3/4)⟩⟩,1,2⟩ :=
  counted_leaf ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(1/2),(3/4)⟩⟩,1,2⟩ ⟨.split,64,54,0,(179/200),(2303/10000),(27/100),(161/500)⟩ 44913972078217 Borcea.HighDrift.Light.Ninety299.n159 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r162 : Receipt ⟨⟨⟨(79/200),(161/400)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ :=
  counted_leaf ⟨⟨⟨(79/200),(161/400)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ ⟨.split,128,108,0,(867/1000),(2401/10000),(3/10),(171/500)⟩ 867625740294520 Borcea.HighDrift.Light.Ninety299.n162 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r163 : Receipt ⟨⟨⟨(161/400),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ :=
  counted_leaf ⟨⟨⟨(161/400),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ ⟨.split,128,108,0,(867/1000),(153/625),(3/10),(43/125)⟩ 795599437090272 Borcea.HighDrift.Light.Ninety299.n163 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r161 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ :=
  Receipt.splitBox _ .radius (161/400) r162 r163

theorem r164 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(3/8),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ :=
  counted_leaf ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(3/8),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ ⟨.split,128,108,0,(179/200),(2303/10000),(27/100),(161/500)⟩ 778346119303544 Borcea.HighDrift.Light.Ninety299.n164 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r160 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ :=
  Receipt.splitBox _ .ratio (3/8) r161 r164

theorem r158 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,1,2⟩ :=
  Receipt.splitBox _ .angle (3/4) r159 r160

theorem r165 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,1,2⟩ :=
  counted_leaf ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,1,2⟩ ⟨.split,64,54,0,(179/200),(577/2500),(27/100),(161/500)⟩ 49021227679211 Borcea.HighDrift.Light.Ninety299.n165 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r157 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,2⟩ :=
  Receipt.splitBox _ .degree 324 r158 r165

theorem r167 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,1,2⟩ :=
  counted_leaf ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,1,2⟩ ⟨.split,128,108,0,(949/1000),(421/2000),(27/100),(333/1000)⟩ 689501672351646 Borcea.HighDrift.Light.Ninety299.n167 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r168 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,1,2⟩ :=
  counted_leaf ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,1,2⟩ ⟨.split,64,54,0,(949/1000),(211/1000),(27/100),(333/1000)⟩ 38079973401776 Borcea.HighDrift.Light.Ninety299.n168 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r166 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,2⟩ :=
  Receipt.splitBox _ .degree 324 r167 r168

theorem r156 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,2⟩ :=
  Receipt.splitBox _ .ratio (2/5) r157 r166

theorem r126 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,2⟩ :=
  Receipt.splitBox _ .radius (79/200) r127 r156

theorem r171 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,2⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,2⟩ ⟨.split,128,107,0,(179/200),(1111/5000),(27/100),(159/500)⟩ 679320314765183 Borcea.HighDrift.Light.Ninety299.n171 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r172 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,2⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,2⟩ ⟨.split,64,54,0,(949/1000),(127/625),(6/25),(38/125)⟩ 37479560145354 Borcea.HighDrift.Light.Ninety299.n172 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r170 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,2⟩ :=
  Receipt.splitBox _ .ratio (2/5) r171 r172

theorem r173 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,2⟩ :=
  counted_leaf ⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,2⟩ ⟨.split,128,108,0,(949/1000),(423/2000),(27/100),(83/250)⟩ 577312675090917 Borcea.HighDrift.Light.Ninety299.n173 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r169 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,2⟩ :=
  Receipt.splitBox _ .radius (79/200) r170 r173

theorem r125 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,2⟩ :=
  Receipt.splitBox _ .degree 349 r126 r169

theorem r178 : Receipt ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),(3/4)⟩⟩,1,2⟩ :=
  counted_leaf ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),(3/4)⟩⟩,1,2⟩ ⟨.split,64,55,0,(949/1000),(547/2500),(27/100),(337/1000)⟩ 41915490221969 Borcea.HighDrift.Light.Ninety299.n178 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r180 : Receipt ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ :=
  counted_leaf ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ ⟨.split,128,109,0,(179/200),(2393/10000),(27/100),(13/40)⟩ 764849270270902 Borcea.HighDrift.Light.Ninety299.n180 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r181 : Receipt ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ :=
  counted_leaf ⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ ⟨.split,64,55,0,(949/1000),(547/2500),(27/100),(337/1000)⟩ 44148141439414 Borcea.HighDrift.Light.Ninety299.n181 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Borcea.HighDrift.Ninety.Bank299
