import Borcea.EndpointOuterWindowOuter1
import Borcea.EndpointOuterWindowOuter2
import Borcea.EndpointOuterWindowOuter3
import Borcea.EndpointOuterWindowOuter4
import Borcea.EndpointOuterWindowOuter5
import Borcea.EndpointOuterWindowOuter6
import Borcea.EndpointOuterWindowOuter7
import Borcea.EndpointOuterWindowOuter8
import Borcea.EndpointOuterWindowOuter9
import Borcea.EndpointOuterWindowOuter10
import Borcea.EndpointOuterWindowOuter11

namespace Borcea.OuterWindow

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private theorem outerWindowCover11 : Covered (16/3) (21/50) (299/8) (78645/2048) 0 (1/150) :=
  splitR (1/300) outerWindowLeaf12 outerWindowLeaf13

private theorem outerWindowCover14 : Covered (16/3) (21/50) (78645/2048) (40373/1024) 0 (1/150) :=
  splitR (1/300) outerWindowLeaf15 outerWindowLeaf16

private theorem outerWindowCover10 : Covered (16/3) (21/50) (299/8) (40373/1024) 0 (1/150) :=
  splitW (78645/2048) outerWindowCover11 outerWindowCover14

private theorem outerWindowCover19 : Covered (16/3) (21/50) (299/8) (78645/2048) (1/150) (1/100) :=
  splitW (155189/4096) outerWindowLeaf20 outerWindowLeaf21

private theorem outerWindowCover22 : Covered (16/3) (21/50) (299/8) (78645/2048) (1/100) (1/75) :=
  splitW (155189/4096) outerWindowLeaf23 outerWindowLeaf24

private theorem outerWindowCover18 : Covered (16/3) (21/50) (299/8) (78645/2048) (1/150) (1/75) :=
  splitR (1/100) outerWindowCover19 outerWindowCover22

private theorem outerWindowCover27 : Covered (16/3) (21/50) (78645/2048) (40373/1024) (1/100) (1/75) :=
  splitW (159391/4096) outerWindowLeaf28 outerWindowLeaf29

private theorem outerWindowCover25 : Covered (16/3) (21/50) (78645/2048) (40373/1024) (1/150) (1/75) :=
  splitR (1/100) outerWindowLeaf26 outerWindowCover27

private theorem outerWindowCover17 : Covered (16/3) (21/50) (299/8) (40373/1024) (1/150) (1/75) :=
  splitW (78645/2048) outerWindowCover18 outerWindowCover25

private theorem outerWindowCover9 : Covered (16/3) (21/50) (299/8) (40373/1024) 0 (1/75) :=
  splitR (1/150) outerWindowCover10 outerWindowCover17

private theorem outerWindowCover31 : Covered (16/3) (21/50) (40373/1024) (21237/512) 0 (1/150) :=
  splitW (82847/2048) outerWindowLeaf32 outerWindowLeaf33

private theorem outerWindowCover35 : Covered (16/3) (21/50) (40373/1024) (82847/2048) (1/150) (1/75) :=
  splitR (1/100) outerWindowLeaf36 outerWindowLeaf37

private theorem outerWindowCover38 : Covered (16/3) (21/50) (82847/2048) (21237/512) (1/150) (1/75) :=
  splitR (1/100) outerWindowLeaf39 outerWindowLeaf40

private theorem outerWindowCover34 : Covered (16/3) (21/50) (40373/1024) (21237/512) (1/150) (1/75) :=
  splitW (82847/2048) outerWindowCover35 outerWindowCover38

private theorem outerWindowCover30 : Covered (16/3) (21/50) (40373/1024) (21237/512) 0 (1/75) :=
  splitR (1/150) outerWindowCover31 outerWindowCover34

private theorem outerWindowCover8 : Covered (16/3) (21/50) (299/8) (21237/512) 0 (1/75) :=
  splitW (40373/1024) outerWindowCover9 outerWindowCover30

private theorem outerWindowCover46 : Covered (16/3) (21/50) (299/8) (155189/4096) (1/75) (1/60) :=
  splitR (3/200) outerWindowLeaf47 outerWindowLeaf48

private theorem outerWindowCover49 : Covered (16/3) (21/50) (155189/4096) (78645/2048) (1/75) (1/60) :=
  splitR (3/200) outerWindowLeaf50 outerWindowLeaf51

private theorem outerWindowCover45 : Covered (16/3) (21/50) (299/8) (78645/2048) (1/75) (1/60) :=
  splitW (155189/4096) outerWindowCover46 outerWindowCover49

private theorem outerWindowCover55 : Covered (16/3) (21/50) (299/8) (155189/4096) (11/600) (1/50) :=
  splitW (308277/8192) outerWindowLeaf56 outerWindowLeaf57

private theorem outerWindowCover53 : Covered (16/3) (21/50) (299/8) (155189/4096) (1/60) (1/50) :=
  splitR (11/600) outerWindowLeaf54 outerWindowCover55

private theorem outerWindowCover58 : Covered (16/3) (21/50) (155189/4096) (78645/2048) (1/60) (1/50) :=
  splitR (11/600) outerWindowLeaf59 outerWindowLeaf60

private theorem outerWindowCover52 : Covered (16/3) (21/50) (299/8) (78645/2048) (1/60) (1/50) :=
  splitW (155189/4096) outerWindowCover53 outerWindowCover58

private theorem outerWindowCover44 : Covered (16/3) (21/50) (299/8) (78645/2048) (1/75) (1/50) :=
  splitR (1/60) outerWindowCover45 outerWindowCover52

private theorem outerWindowCover62 : Covered (16/3) (21/50) (78645/2048) (40373/1024) (1/75) (1/60) :=
  splitW (159391/4096) outerWindowLeaf63 outerWindowLeaf64

private theorem outerWindowCover66 : Covered (16/3) (21/50) (78645/2048) (159391/4096) (1/60) (1/50) :=
  splitR (11/600) outerWindowLeaf67 outerWindowLeaf68

private theorem outerWindowCover65 : Covered (16/3) (21/50) (78645/2048) (40373/1024) (1/60) (1/50) :=
  splitW (159391/4096) outerWindowCover66 outerWindowLeaf69

private theorem outerWindowCover61 : Covered (16/3) (21/50) (78645/2048) (40373/1024) (1/75) (1/50) :=
  splitR (1/60) outerWindowCover62 outerWindowCover65

private theorem outerWindowCover43 : Covered (16/3) (21/50) (299/8) (40373/1024) (1/75) (1/50) :=
  splitW (78645/2048) outerWindowCover44 outerWindowCover61

private theorem outerWindowCover75 : Covered (16/3) (21/50) (299/8) (308277/8192) (1/50) (13/600) :=
  splitR (1/48) outerWindowLeaf76 outerWindowLeaf77

private theorem outerWindowCover74 : Covered (16/3) (21/50) (299/8) (155189/4096) (1/50) (13/600) :=
  splitW (308277/8192) outerWindowCover75 outerWindowLeaf78

private theorem outerWindowCover82 : Covered (16/3) (21/50) (299/8) (308277/8192) (9/400) (7/300) :=
  splitW (614453/16384) outerWindowLeaf83 outerWindowLeaf84

private theorem outerWindowCover80 : Covered (16/3) (21/50) (299/8) (308277/8192) (13/600) (7/300) :=
  splitR (9/400) outerWindowLeaf81 outerWindowCover82

private theorem outerWindowCover85 : Covered (16/3) (21/50) (308277/8192) (155189/4096) (13/600) (7/300) :=
  splitR (9/400) outerWindowLeaf86 outerWindowLeaf87

private theorem outerWindowCover79 : Covered (16/3) (21/50) (299/8) (155189/4096) (13/600) (7/300) :=
  splitW (308277/8192) outerWindowCover80 outerWindowCover85

private theorem outerWindowCover73 : Covered (16/3) (21/50) (299/8) (155189/4096) (1/50) (7/300) :=
  splitR (13/600) outerWindowCover74 outerWindowCover79

private theorem outerWindowCover89 : Covered (16/3) (21/50) (155189/4096) (78645/2048) (1/50) (13/600) :=
  splitW (312479/8192) outerWindowLeaf90 outerWindowLeaf91

private theorem outerWindowCover93 : Covered (16/3) (21/50) (155189/4096) (312479/8192) (13/600) (7/300) :=
  splitR (9/400) outerWindowLeaf94 outerWindowLeaf95

private theorem outerWindowCover92 : Covered (16/3) (21/50) (155189/4096) (78645/2048) (13/600) (7/300) :=
  splitW (312479/8192) outerWindowCover93 outerWindowLeaf96

private theorem outerWindowCover88 : Covered (16/3) (21/50) (155189/4096) (78645/2048) (1/50) (7/300) :=
  splitR (13/600) outerWindowCover89 outerWindowCover92

private theorem outerWindowCover72 : Covered (16/3) (21/50) (299/8) (78645/2048) (1/50) (7/300) :=
  splitW (155189/4096) outerWindowCover73 outerWindowCover88

private theorem outerWindowCover101 : Covered (16/3) (21/50) (299/8) (308277/8192) (7/300) (29/1200) :=
  splitW (614453/16384) outerWindowLeaf102 outerWindowLeaf103

private theorem outerWindowCover107 : Covered (16/3) (21/50) (299/8) (614453/16384) (59/2400) (1/40) :=
  splitW (1226805/32768) outerWindowLeaf108 outerWindowLeaf109

private theorem outerWindowCover105 : Covered (16/3) (21/50) (299/8) (614453/16384) (29/1200) (1/40) :=
  splitR (59/2400) outerWindowLeaf106 outerWindowCover107

private theorem outerWindowCover110 : Covered (16/3) (21/50) (614453/16384) (308277/8192) (29/1200) (1/40) :=
  splitR (59/2400) outerWindowLeaf111 outerWindowLeaf112

private theorem outerWindowCover104 : Covered (16/3) (21/50) (299/8) (308277/8192) (29/1200) (1/40) :=
  splitW (614453/16384) outerWindowCover105 outerWindowCover110

private theorem outerWindowCover100 : Covered (16/3) (21/50) (299/8) (308277/8192) (7/300) (1/40) :=
  splitR (29/1200) outerWindowCover101 outerWindowCover104

private theorem outerWindowCover114 : Covered (16/3) (21/50) (308277/8192) (155189/4096) (7/300) (29/1200) :=
  splitW (618655/16384) outerWindowLeaf115 outerWindowLeaf116

private theorem outerWindowCover117 : Covered (16/3) (21/50) (308277/8192) (155189/4096) (29/1200) (1/40) :=
  splitW (618655/16384) outerWindowLeaf118 outerWindowLeaf119

private theorem outerWindowCover113 : Covered (16/3) (21/50) (308277/8192) (155189/4096) (7/300) (1/40) :=
  splitR (29/1200) outerWindowCover114 outerWindowCover117

private theorem outerWindowCover99 : Covered (16/3) (21/50) (299/8) (155189/4096) (7/300) (1/40) :=
  splitW (308277/8192) outerWindowCover100 outerWindowCover113

private theorem outerWindowCover124 : Covered (16/3) (21/50) (299/8) (614453/16384) (1/40) (61/2400) :=
  splitW (1226805/32768) outerWindowLeaf125 outerWindowLeaf126

private theorem outerWindowCover128 : Covered (16/3) (21/50) (299/8) (1226805/32768) (61/2400) (31/1200) :=
  splitR (41/1600) outerWindowLeaf129 outerWindowLeaf130

private theorem outerWindowCover127 : Covered (16/3) (21/50) (299/8) (614453/16384) (61/2400) (31/1200) :=
  splitW (1226805/32768) outerWindowCover128 outerWindowLeaf131

private theorem outerWindowCover123 : Covered (16/3) (21/50) (299/8) (614453/16384) (1/40) (31/1200) :=
  splitR (61/2400) outerWindowCover124 outerWindowCover127

private theorem outerWindowCover134 : Covered (16/3) (21/50) (614453/16384) (308277/8192) (61/2400) (31/1200) :=
  splitW (1231007/32768) outerWindowLeaf135 outerWindowLeaf136

private theorem outerWindowCover132 : Covered (16/3) (21/50) (614453/16384) (308277/8192) (1/40) (31/1200) :=
  splitR (61/2400) outerWindowLeaf133 outerWindowCover134

private theorem outerWindowCover122 : Covered (16/3) (21/50) (299/8) (308277/8192) (1/40) (31/1200) :=
  splitW (614453/16384) outerWindowCover123 outerWindowCover132

private theorem outerWindowCover142 : Covered (16/3) (21/50) (299/8) (1226805/32768) (5/192) (21/800) :=
  splitW (2451509/65536) outerWindowLeaf143 outerWindowLeaf144

private theorem outerWindowCover140 : Covered (16/3) (21/50) (299/8) (1226805/32768) (31/1200) (21/800) :=
  splitR (5/192) outerWindowLeaf141 outerWindowCover142

private theorem outerWindowCover145 : Covered (16/3) (21/50) (1226805/32768) (614453/16384) (31/1200) (21/800) :=
  splitR (5/192) outerWindowLeaf146 outerWindowLeaf147

private theorem outerWindowCover139 : Covered (16/3) (21/50) (299/8) (614453/16384) (31/1200) (21/800) :=
  splitW (1226805/32768) outerWindowCover140 outerWindowCover145

private theorem outerWindowCover151 : Covered (16/3) (21/50) (299/8) (2451509/65536) (21/800) (127/4800) :=
  splitR (253/9600) outerWindowLeaf152 outerWindowLeaf153

private theorem outerWindowCover150 : Covered (16/3) (21/50) (299/8) (1226805/32768) (21/800) (127/4800) :=
  splitW (2451509/65536) outerWindowCover151 outerWindowLeaf154

private theorem outerWindowCover156 : Covered (16/3) (21/50) (299/8) (2451509/65536) (127/4800) (2/75) :=
  splitR (17/640) outerWindowLeaf157 outerWindowLeaf158

private theorem outerWindowCover159 : Covered (16/3) (21/50) (2451509/65536) (1226805/32768) (127/4800) (2/75) :=
  splitR (17/640) outerWindowLeaf160 outerWindowLeaf161

private theorem outerWindowCover155 : Covered (16/3) (21/50) (299/8) (1226805/32768) (127/4800) (2/75) :=
  splitW (2451509/65536) outerWindowCover156 outerWindowCover159

private theorem outerWindowCover149 : Covered (16/3) (21/50) (299/8) (1226805/32768) (21/800) (2/75) :=
  splitR (127/4800) outerWindowCover150 outerWindowCover155

private theorem outerWindowCover163 : Covered (16/3) (21/50) (1226805/32768) (614453/16384) (21/800) (127/4800) :=
  splitW (2455711/65536) outerWindowLeaf164 outerWindowLeaf165

private theorem outerWindowCover166 : Covered (16/3) (21/50) (1226805/32768) (614453/16384) (127/4800) (2/75) :=
  splitW (2455711/65536) outerWindowLeaf167 outerWindowLeaf168

private theorem outerWindowCover162 : Covered (16/3) (21/50) (1226805/32768) (614453/16384) (21/800) (2/75) :=
  splitR (127/4800) outerWindowCover163 outerWindowCover166

private theorem outerWindowCover148 : Covered (16/3) (21/50) (299/8) (614453/16384) (21/800) (2/75) :=
  splitW (1226805/32768) outerWindowCover149 outerWindowCover162

private theorem outerWindowCover138 : Covered (16/3) (21/50) (299/8) (614453/16384) (31/1200) (2/75) :=
  splitR (21/800) outerWindowCover139 outerWindowCover148

private theorem outerWindowCover171 : Covered (16/3) (21/50) (614453/16384) (1231007/32768) (31/1200) (21/800) :=
  splitR (5/192) outerWindowLeaf172 outerWindowLeaf173

private theorem outerWindowCover170 : Covered (16/3) (21/50) (614453/16384) (308277/8192) (31/1200) (21/800) :=
  splitW (1231007/32768) outerWindowCover171 outerWindowLeaf174

private theorem outerWindowCover178 : Covered (16/3) (21/50) (614453/16384) (1231007/32768) (127/4800) (2/75) :=
  splitW (2459913/65536) outerWindowLeaf179 outerWindowLeaf180

private theorem outerWindowCover176 : Covered (16/3) (21/50) (614453/16384) (1231007/32768) (21/800) (2/75) :=
  splitR (127/4800) outerWindowLeaf177 outerWindowCover178

private theorem outerWindowCover181 : Covered (16/3) (21/50) (1231007/32768) (308277/8192) (21/800) (2/75) :=
  splitR (127/4800) outerWindowLeaf182 outerWindowLeaf183

private theorem outerWindowCover175 : Covered (16/3) (21/50) (614453/16384) (308277/8192) (21/800) (2/75) :=
  splitW (1231007/32768) outerWindowCover176 outerWindowCover181

private theorem outerWindowCover169 : Covered (16/3) (21/50) (614453/16384) (308277/8192) (31/1200) (2/75) :=
  splitR (21/800) outerWindowCover170 outerWindowCover175

private theorem outerWindowCover137 : Covered (16/3) (21/50) (299/8) (308277/8192) (31/1200) (2/75) :=
  splitW (614453/16384) outerWindowCover138 outerWindowCover169

private theorem outerWindowCover121 : Covered (16/3) (21/50) (299/8) (308277/8192) (1/40) (2/75) :=
  splitR (31/1200) outerWindowCover122 outerWindowCover137

private theorem outerWindowCover186 : Covered (16/3) (21/50) (308277/8192) (618655/16384) (1/40) (31/1200) :=
  splitR (61/2400) outerWindowLeaf187 outerWindowLeaf188

private theorem outerWindowCover189 : Covered (16/3) (21/50) (618655/16384) (155189/4096) (1/40) (31/1200) :=
  splitR (61/2400) outerWindowLeaf190 outerWindowLeaf191

private theorem outerWindowCover185 : Covered (16/3) (21/50) (308277/8192) (155189/4096) (1/40) (31/1200) :=
  splitW (618655/16384) outerWindowCover186 outerWindowCover189

private theorem outerWindowCover194 : Covered (16/3) (21/50) (308277/8192) (618655/16384) (31/1200) (21/800) :=
  splitW (1235209/32768) outerWindowLeaf195 outerWindowLeaf196

private theorem outerWindowCover198 : Covered (16/3) (21/50) (308277/8192) (1235209/32768) (21/800) (2/75) :=
  splitR (127/4800) outerWindowLeaf199 outerWindowLeaf200

private theorem outerWindowCover197 : Covered (16/3) (21/50) (308277/8192) (618655/16384) (21/800) (2/75) :=
  splitW (1235209/32768) outerWindowCover198 outerWindowLeaf201

private theorem outerWindowCover193 : Covered (16/3) (21/50) (308277/8192) (618655/16384) (31/1200) (2/75) :=
  splitR (21/800) outerWindowCover194 outerWindowCover197

private theorem outerWindowCover204 : Covered (16/3) (21/50) (618655/16384) (155189/4096) (21/800) (2/75) :=
  splitW (1239411/32768) outerWindowLeaf205 outerWindowLeaf206

private theorem outerWindowCover202 : Covered (16/3) (21/50) (618655/16384) (155189/4096) (31/1200) (2/75) :=
  splitR (21/800) outerWindowLeaf203 outerWindowCover204

private theorem outerWindowCover192 : Covered (16/3) (21/50) (308277/8192) (155189/4096) (31/1200) (2/75) :=
  splitW (618655/16384) outerWindowCover193 outerWindowCover202

private theorem outerWindowCover184 : Covered (16/3) (21/50) (308277/8192) (155189/4096) (1/40) (2/75) :=
  splitR (31/1200) outerWindowCover185 outerWindowCover192

private theorem outerWindowCover120 : Covered (16/3) (21/50) (299/8) (155189/4096) (1/40) (2/75) :=
  splitW (308277/8192) outerWindowCover121 outerWindowCover184

private theorem outerWindowCover98 : Covered (16/3) (21/50) (299/8) (155189/4096) (7/300) (2/75) :=
  splitR (1/40) outerWindowCover99 outerWindowCover120

private theorem outerWindowCover209 : Covered (16/3) (21/50) (155189/4096) (312479/8192) (7/300) (1/40) :=
  splitR (29/1200) outerWindowLeaf210 outerWindowLeaf211

private theorem outerWindowCover212 : Covered (16/3) (21/50) (312479/8192) (78645/2048) (7/300) (1/40) :=
  splitR (29/1200) outerWindowLeaf213 outerWindowLeaf214

private theorem outerWindowCover208 : Covered (16/3) (21/50) (155189/4096) (78645/2048) (7/300) (1/40) :=
  splitW (312479/8192) outerWindowCover209 outerWindowCover212

private theorem outerWindowCover217 : Covered (16/3) (21/50) (155189/4096) (312479/8192) (1/40) (31/1200) :=
  splitW (622857/16384) outerWindowLeaf218 outerWindowLeaf219

private theorem outerWindowCover221 : Covered (16/3) (21/50) (155189/4096) (622857/16384) (31/1200) (2/75) :=
  splitR (21/800) outerWindowLeaf222 outerWindowLeaf223

private theorem outerWindowCover220 : Covered (16/3) (21/50) (155189/4096) (312479/8192) (31/1200) (2/75) :=
  splitW (622857/16384) outerWindowCover221 outerWindowLeaf224

private theorem outerWindowCover216 : Covered (16/3) (21/50) (155189/4096) (312479/8192) (1/40) (2/75) :=
  splitR (31/1200) outerWindowCover217 outerWindowCover220

private theorem outerWindowCover227 : Covered (16/3) (21/50) (312479/8192) (78645/2048) (31/1200) (2/75) :=
  splitW (627059/16384) outerWindowLeaf228 outerWindowLeaf229

private theorem outerWindowCover225 : Covered (16/3) (21/50) (312479/8192) (78645/2048) (1/40) (2/75) :=
  splitR (31/1200) outerWindowLeaf226 outerWindowCover227

private theorem outerWindowCover215 : Covered (16/3) (21/50) (155189/4096) (78645/2048) (1/40) (2/75) :=
  splitW (312479/8192) outerWindowCover216 outerWindowCover225

private theorem outerWindowCover207 : Covered (16/3) (21/50) (155189/4096) (78645/2048) (7/300) (2/75) :=
  splitR (1/40) outerWindowCover208 outerWindowCover215

private theorem outerWindowCover97 : Covered (16/3) (21/50) (299/8) (78645/2048) (7/300) (2/75) :=
  splitW (155189/4096) outerWindowCover98 outerWindowCover207

private theorem outerWindowCover71 : Covered (16/3) (21/50) (299/8) (78645/2048) (1/50) (2/75) :=
  splitR (7/300) outerWindowCover72 outerWindowCover97

private theorem outerWindowCover234 : Covered (16/3) (21/50) (78645/2048) (159391/4096) (13/600) (7/300) :=
  splitW (316681/8192) outerWindowLeaf235 outerWindowLeaf236

private theorem outerWindowCover232 : Covered (16/3) (21/50) (78645/2048) (159391/4096) (1/50) (7/300) :=
  splitR (13/600) outerWindowLeaf233 outerWindowCover234

private theorem outerWindowCover237 : Covered (16/3) (21/50) (159391/4096) (40373/1024) (1/50) (7/300) :=
  splitR (13/600) outerWindowLeaf238 outerWindowLeaf239

private theorem outerWindowCover231 : Covered (16/3) (21/50) (78645/2048) (40373/1024) (1/50) (7/300) :=
  splitW (159391/4096) outerWindowCover232 outerWindowCover237

private theorem outerWindowCover242 : Covered (16/3) (21/50) (78645/2048) (159391/4096) (7/300) (1/40) :=
  splitW (316681/8192) outerWindowLeaf243 outerWindowLeaf244

private theorem outerWindowCover246 : Covered (16/3) (21/50) (78645/2048) (316681/8192) (1/40) (2/75) :=
  splitR (31/1200) outerWindowLeaf247 outerWindowLeaf248

private theorem outerWindowCover249 : Covered (16/3) (21/50) (316681/8192) (159391/4096) (1/40) (2/75) :=
  splitR (31/1200) outerWindowLeaf250 outerWindowLeaf251

private theorem outerWindowCover245 : Covered (16/3) (21/50) (78645/2048) (159391/4096) (1/40) (2/75) :=
  splitW (316681/8192) outerWindowCover246 outerWindowCover249

private theorem outerWindowCover241 : Covered (16/3) (21/50) (78645/2048) (159391/4096) (7/300) (2/75) :=
  splitR (1/40) outerWindowCover242 outerWindowCover245

private theorem outerWindowCover253 : Covered (16/3) (21/50) (159391/4096) (40373/1024) (7/300) (1/40) :=
  splitW (320883/8192) outerWindowLeaf254 outerWindowLeaf255

private theorem outerWindowCover256 : Covered (16/3) (21/50) (159391/4096) (40373/1024) (1/40) (2/75) :=
  splitW (320883/8192) outerWindowLeaf257 outerWindowLeaf258

private theorem outerWindowCover252 : Covered (16/3) (21/50) (159391/4096) (40373/1024) (7/300) (2/75) :=
  splitR (1/40) outerWindowCover253 outerWindowCover256

private theorem outerWindowCover240 : Covered (16/3) (21/50) (78645/2048) (40373/1024) (7/300) (2/75) :=
  splitW (159391/4096) outerWindowCover241 outerWindowCover252

private theorem outerWindowCover230 : Covered (16/3) (21/50) (78645/2048) (40373/1024) (1/50) (2/75) :=
  splitR (7/300) outerWindowCover231 outerWindowCover240

private theorem outerWindowCover70 : Covered (16/3) (21/50) (299/8) (40373/1024) (1/50) (2/75) :=
  splitW (78645/2048) outerWindowCover71 outerWindowCover230

private theorem outerWindowCover42 : Covered (16/3) (21/50) (299/8) (40373/1024) (1/75) (2/75) :=
  splitR (1/50) outerWindowCover43 outerWindowCover70

private theorem outerWindowCover263 : Covered (16/3) (21/50) (40373/1024) (82847/2048) (1/60) (1/50) :=
  splitW (163593/4096) outerWindowLeaf264 outerWindowLeaf265

private theorem outerWindowCover261 : Covered (16/3) (21/50) (40373/1024) (82847/2048) (1/75) (1/50) :=
  splitR (1/60) outerWindowLeaf262 outerWindowCover263

private theorem outerWindowCover266 : Covered (16/3) (21/50) (82847/2048) (21237/512) (1/75) (1/50) :=
  splitR (1/60) outerWindowLeaf267 outerWindowLeaf268

private theorem outerWindowCover260 : Covered (16/3) (21/50) (40373/1024) (21237/512) (1/75) (1/50) :=
  splitW (82847/2048) outerWindowCover261 outerWindowCover266

private theorem outerWindowCover272 : Covered (16/3) (21/50) (40373/1024) (163593/4096) (1/50) (7/300) :=
  splitR (13/600) outerWindowLeaf273 outerWindowLeaf274

private theorem outerWindowCover271 : Covered (16/3) (21/50) (40373/1024) (82847/2048) (1/50) (7/300) :=
  splitW (163593/4096) outerWindowCover272 outerWindowLeaf275

private theorem outerWindowCover277 : Covered (16/3) (21/50) (40373/1024) (163593/4096) (7/300) (2/75) :=
  splitR (1/40) outerWindowLeaf278 outerWindowLeaf279

private theorem outerWindowCover280 : Covered (16/3) (21/50) (163593/4096) (82847/2048) (7/300) (2/75) :=
  splitR (1/40) outerWindowLeaf281 outerWindowLeaf282

private theorem outerWindowCover276 : Covered (16/3) (21/50) (40373/1024) (82847/2048) (7/300) (2/75) :=
  splitW (163593/4096) outerWindowCover277 outerWindowCover280

private theorem outerWindowCover270 : Covered (16/3) (21/50) (40373/1024) (82847/2048) (1/50) (2/75) :=
  splitR (7/300) outerWindowCover271 outerWindowCover276

private theorem outerWindowCover284 : Covered (16/3) (21/50) (82847/2048) (21237/512) (1/50) (7/300) :=
  splitW (167795/4096) outerWindowLeaf285 outerWindowLeaf286

private theorem outerWindowCover287 : Covered (16/3) (21/50) (82847/2048) (21237/512) (7/300) (2/75) :=
  splitW (167795/4096) outerWindowLeaf288 outerWindowLeaf289

private theorem outerWindowCover283 : Covered (16/3) (21/50) (82847/2048) (21237/512) (1/50) (2/75) :=
  splitR (7/300) outerWindowCover284 outerWindowCover287

private theorem outerWindowCover269 : Covered (16/3) (21/50) (40373/1024) (21237/512) (1/50) (2/75) :=
  splitW (82847/2048) outerWindowCover270 outerWindowCover283

private theorem outerWindowCover259 : Covered (16/3) (21/50) (40373/1024) (21237/512) (1/75) (2/75) :=
  splitR (1/50) outerWindowCover260 outerWindowCover269

private theorem outerWindowCover41 : Covered (16/3) (21/50) (299/8) (21237/512) (1/75) (2/75) :=
  splitW (40373/1024) outerWindowCover42 outerWindowCover259

private theorem outerWindowCover7 : Covered (16/3) (21/50) (299/8) (21237/512) 0 (2/75) :=
  splitR (1/75) outerWindowCover8 outerWindowCover41

private theorem outerWindowCover293 : Covered (16/3) (21/50) (21237/512) (44575/1024) 0 (1/150) :=
  splitW (87049/2048) outerWindowLeaf294 outerWindowLeaf295

private theorem outerWindowCover296 : Covered (16/3) (21/50) (21237/512) (44575/1024) (1/150) (1/75) :=
  splitW (87049/2048) outerWindowLeaf297 outerWindowLeaf298

private theorem outerWindowCover292 : Covered (16/3) (21/50) (21237/512) (44575/1024) 0 (1/75) :=
  splitR (1/150) outerWindowCover293 outerWindowCover296

private theorem outerWindowCover299 : Covered (16/3) (21/50) (44575/1024) (11669/256) 0 (1/75) :=
  splitR (1/150) outerWindowLeaf300 outerWindowLeaf301

private theorem outerWindowCover291 : Covered (16/3) (21/50) (21237/512) (11669/256) 0 (1/75) :=
  splitW (44575/1024) outerWindowCover292 outerWindowCover299

private theorem outerWindowCover305 : Covered (16/3) (21/50) (21237/512) (87049/2048) (1/75) (1/50) :=
  splitR (1/60) outerWindowLeaf306 outerWindowLeaf307

private theorem outerWindowCover304 : Covered (16/3) (21/50) (21237/512) (44575/1024) (1/75) (1/50) :=
  splitW (87049/2048) outerWindowCover305 outerWindowLeaf308

private theorem outerWindowCover312 : Covered (16/3) (21/50) (21237/512) (87049/2048) (7/300) (2/75) :=
  splitW (171997/4096) outerWindowLeaf313 outerWindowLeaf314

private theorem outerWindowCover310 : Covered (16/3) (21/50) (21237/512) (87049/2048) (1/50) (2/75) :=
  splitR (7/300) outerWindowLeaf311 outerWindowCover312

private theorem outerWindowCover315 : Covered (16/3) (21/50) (87049/2048) (44575/1024) (1/50) (2/75) :=
  splitR (7/300) outerWindowLeaf316 outerWindowLeaf317

private theorem outerWindowCover309 : Covered (16/3) (21/50) (21237/512) (44575/1024) (1/50) (2/75) :=
  splitW (87049/2048) outerWindowCover310 outerWindowCover315

private theorem outerWindowCover303 : Covered (16/3) (21/50) (21237/512) (44575/1024) (1/75) (2/75) :=
  splitR (1/50) outerWindowCover304 outerWindowCover309

private theorem outerWindowCover319 : Covered (16/3) (21/50) (44575/1024) (11669/256) (1/75) (1/50) :=
  splitW (91251/2048) outerWindowLeaf320 outerWindowLeaf321

private theorem outerWindowCover323 : Covered (16/3) (21/50) (44575/1024) (91251/2048) (1/50) (2/75) :=
  splitR (7/300) outerWindowLeaf324 outerWindowLeaf325

private theorem outerWindowCover322 : Covered (16/3) (21/50) (44575/1024) (11669/256) (1/50) (2/75) :=
  splitW (91251/2048) outerWindowCover323 outerWindowLeaf326

private theorem outerWindowCover318 : Covered (16/3) (21/50) (44575/1024) (11669/256) (1/75) (2/75) :=
  splitR (1/50) outerWindowCover319 outerWindowCover322

private theorem outerWindowCover302 : Covered (16/3) (21/50) (21237/512) (11669/256) (1/75) (2/75) :=
  splitW (44575/1024) outerWindowCover303 outerWindowCover318

private theorem outerWindowCover290 : Covered (16/3) (21/50) (21237/512) (11669/256) 0 (2/75) :=
  splitR (1/75) outerWindowCover291 outerWindowCover302

private theorem outerWindowCover6 : Covered (16/3) (21/50) (299/8) (11669/256) 0 (2/75) :=
  splitW (21237/512) outerWindowCover7 outerWindowCover290

private theorem outerWindowCover330 : Covered (16/3) (21/50) (11669/256) (48777/1024) 0 (1/75) :=
  splitR (1/150) outerWindowLeaf331 outerWindowLeaf332

private theorem outerWindowCover333 : Covered (16/3) (21/50) (48777/1024) (25439/512) 0 (1/75) :=
  splitR (1/150) outerWindowLeaf334 outerWindowLeaf335

private theorem outerWindowCover329 : Covered (16/3) (21/50) (11669/256) (25439/512) 0 (1/75) :=
  splitW (48777/1024) outerWindowCover330 outerWindowCover333

private theorem outerWindowCover336 : Covered (16/3) (21/50) (25439/512) (6885/128) 0 (1/75) :=
  splitR (1/150) outerWindowLeaf337 outerWindowLeaf338

private theorem outerWindowCover328 : Covered (16/3) (21/50) (11669/256) (6885/128) 0 (1/75) :=
  splitW (25439/512) outerWindowCover329 outerWindowCover336

private theorem outerWindowCover343 : Covered (16/3) (21/50) (11669/256) (48777/1024) (1/50) (2/75) :=
  splitW (95453/2048) outerWindowLeaf344 outerWindowLeaf345

private theorem outerWindowCover341 : Covered (16/3) (21/50) (11669/256) (48777/1024) (1/75) (2/75) :=
  splitR (1/50) outerWindowLeaf342 outerWindowCover343

private theorem outerWindowCover346 : Covered (16/3) (21/50) (48777/1024) (25439/512) (1/75) (2/75) :=
  splitR (1/50) outerWindowLeaf347 outerWindowLeaf348

private theorem outerWindowCover340 : Covered (16/3) (21/50) (11669/256) (25439/512) (1/75) (2/75) :=
  splitW (48777/1024) outerWindowCover341 outerWindowCover346

private theorem outerWindowCover350 : Covered (16/3) (21/50) (25439/512) (6885/128) (1/75) (1/50) :=
  splitW (52979/1024) outerWindowLeaf351 outerWindowLeaf352

private theorem outerWindowCover353 : Covered (16/3) (21/50) (25439/512) (6885/128) (1/50) (2/75) :=
  splitW (52979/1024) outerWindowLeaf354 outerWindowLeaf355

private theorem outerWindowCover349 : Covered (16/3) (21/50) (25439/512) (6885/128) (1/75) (2/75) :=
  splitR (1/50) outerWindowCover350 outerWindowCover353

private theorem outerWindowCover339 : Covered (16/3) (21/50) (11669/256) (6885/128) (1/75) (2/75) :=
  splitW (25439/512) outerWindowCover340 outerWindowCover349

private theorem outerWindowCover327 : Covered (16/3) (21/50) (11669/256) (6885/128) 0 (2/75) :=
  splitR (1/75) outerWindowCover328 outerWindowCover339

private theorem outerWindowCover5 : Covered (16/3) (21/50) (299/8) (6885/128) 0 (2/75) :=
  splitW (11669/256) outerWindowCover6 outerWindowCover327

private theorem outerWindowCover359 : Covered (16/3) (21/50) (6885/128) (29641/512) 0 (1/75) :=
  splitR (1/150) outerWindowLeaf360 outerWindowLeaf361

private theorem outerWindowCover358 : Covered (16/3) (21/50) (6885/128) (15871/256) 0 (1/75) :=
  splitW (29641/512) outerWindowCover359 outerWindowLeaf362

private theorem outerWindowCover364 : Covered (16/3) (21/50) (6885/128) (29641/512) (1/75) (2/75) :=
  splitR (1/50) outerWindowLeaf365 outerWindowLeaf366

private theorem outerWindowCover363 : Covered (16/3) (21/50) (6885/128) (15871/256) (1/75) (2/75) :=
  splitW (29641/512) outerWindowCover364 outerWindowLeaf367

private theorem outerWindowCover357 : Covered (16/3) (21/50) (6885/128) (15871/256) 0 (2/75) :=
  splitR (1/75) outerWindowCover358 outerWindowCover363

private theorem outerWindowCover369 : Covered (16/3) (21/50) (15871/256) (4493/64) 0 (1/75) :=
  splitW (33843/512) outerWindowLeaf370 outerWindowLeaf371

private theorem outerWindowCover372 : Covered (16/3) (21/50) (15871/256) (4493/64) (1/75) (2/75) :=
  splitW (33843/512) outerWindowLeaf373 outerWindowLeaf374

private theorem outerWindowCover368 : Covered (16/3) (21/50) (15871/256) (4493/64) 0 (2/75) :=
  splitR (1/75) outerWindowCover369 outerWindowCover372

private theorem outerWindowCover356 : Covered (16/3) (21/50) (6885/128) (4493/64) 0 (2/75) :=
  splitW (15871/256) outerWindowCover357 outerWindowCover368

private theorem outerWindowCover4 : Covered (16/3) (21/50) (299/8) (4493/64) 0 (2/75) :=
  splitW (6885/128) outerWindowCover5 outerWindowCover356

private theorem outerWindowCover377 : Covered (16/3) (21/50) (4493/64) (11087/128) 0 (1/75) :=
  splitW (20073/256) outerWindowLeaf378 outerWindowLeaf379

private theorem outerWindowCover380 : Covered (16/3) (21/50) (4493/64) (11087/128) (1/75) (2/75) :=
  splitW (20073/256) outerWindowLeaf381 outerWindowLeaf382

private theorem outerWindowCover376 : Covered (16/3) (21/50) (4493/64) (11087/128) 0 (2/75) :=
  splitR (1/75) outerWindowCover377 outerWindowCover380

private theorem outerWindowCover383 : Covered (16/3) (21/50) (11087/128) (3297/32) 0 (2/75) :=
  splitR (1/75) outerWindowLeaf384 outerWindowLeaf385

private theorem outerWindowCover375 : Covered (16/3) (21/50) (4493/64) (3297/32) 0 (2/75) :=
  splitW (11087/128) outerWindowCover376 outerWindowCover383

private theorem outerWindowCover3 : Covered (16/3) (21/50) (299/8) (3297/32) 0 (2/75) :=
  splitW (4493/64) outerWindowCover4 outerWindowCover375

private theorem outerWindowCover388 : Covered (16/3) (21/50) (3297/32) (15289/128) 0 (2/75) :=
  splitR (1/75) outerWindowLeaf389 outerWindowLeaf390

private theorem outerWindowCover391 : Covered (16/3) (21/50) (15289/128) (8695/64) 0 (2/75) :=
  splitR (1/75) outerWindowLeaf392 outerWindowLeaf393

private theorem outerWindowCover387 : Covered (16/3) (21/50) (3297/32) (8695/64) 0 (2/75) :=
  splitW (15289/128) outerWindowCover388 outerWindowCover391

private theorem outerWindowCover394 : Covered (16/3) (21/50) (8695/64) (2699/16) 0 (2/75) :=
  splitR (1/75) outerWindowLeaf395 outerWindowLeaf396

private theorem outerWindowCover386 : Covered (16/3) (21/50) (3297/32) (2699/16) 0 (2/75) :=
  splitW (8695/64) outerWindowCover387 outerWindowCover394

private theorem outerWindowCover2 : Covered (16/3) (21/50) (299/8) (2699/16) 0 (2/75) :=
  splitW (3297/32) outerWindowCover3 outerWindowCover386

private theorem outerWindowCover399 : Covered (16/3) (21/50) (2699/16) (12897/64) 0 (2/75) :=
  splitR (1/75) outerWindowLeaf400 outerWindowLeaf401

private theorem outerWindowCover398 : Covered (16/3) (21/50) (2699/16) (7499/32) 0 (2/75) :=
  splitW (12897/64) outerWindowCover399 outerWindowLeaf402

private theorem outerWindowCover403 : Covered (16/3) (21/50) (7499/32) 300 0 (2/75) :=
  splitW (17099/64) outerWindowLeaf404 outerWindowLeaf405

private theorem outerWindowCover397 : Covered (16/3) (21/50) (2699/16) 300 0 (2/75) :=
  splitW (7499/32) outerWindowCover398 outerWindowCover403

private theorem outerWindowCover1 : Covered (16/3) (21/50) (299/8) 300 0 (2/75) :=
  splitW (2699/16) outerWindowCover2 outerWindowCover397

theorem outerCovered : Covered (16/3) (21/50) (299/8) 300 0 (2/75) := outerWindowCover1

end Borcea.OuterWindow
