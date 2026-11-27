import Borcea.EndpointOuterWindowInner1
import Borcea.EndpointOuterWindowInner2
import Borcea.EndpointOuterWindowInner3
import Borcea.EndpointOuterWindowInner4
import Borcea.EndpointOuterWindowInner5

namespace Borcea.OuterWindow

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private theorem innerWindowCover9 : Covered 8 1 (299/6) (6879/128) 0 (1/150) :=
  splitW (39773/768) innerWindowLeaf10 innerWindowLeaf11

private theorem innerWindowCover13 : Covered 8 1 (299/6) (39773/768) (1/150) (1/75) :=
  splitR (1/100) innerWindowLeaf14 innerWindowLeaf15

private theorem innerWindowCover16 : Covered 8 1 (39773/768) (6879/128) (1/150) (1/75) :=
  splitR (1/100) innerWindowLeaf17 innerWindowLeaf18

private theorem innerWindowCover12 : Covered 8 1 (299/6) (6879/128) (1/150) (1/75) :=
  splitW (39773/768) innerWindowCover13 innerWindowCover16

private theorem innerWindowCover8 : Covered 8 1 (299/6) (6879/128) 0 (1/75) :=
  splitR (1/150) innerWindowCover9 innerWindowCover12

private theorem innerWindowCover20 : Covered 8 1 (6879/128) (11069/192) 0 (1/150) :=
  splitW (42775/768) innerWindowLeaf21 innerWindowLeaf22

private theorem innerWindowCover23 : Covered 8 1 (6879/128) (11069/192) (1/150) (1/75) :=
  splitW (42775/768) innerWindowLeaf24 innerWindowLeaf25

private theorem innerWindowCover19 : Covered 8 1 (6879/128) (11069/192) 0 (1/75) :=
  splitR (1/150) innerWindowCover20 innerWindowCover23

private theorem innerWindowCover7 : Covered 8 1 (299/6) (11069/192) 0 (1/75) :=
  splitW (6879/128) innerWindowCover8 innerWindowCover19

private theorem innerWindowCover30 : Covered 8 1 (299/6) (39773/768) (1/75) (1/60) :=
  splitW (26015/512) innerWindowLeaf31 innerWindowLeaf32

private theorem innerWindowCover34 : Covered 8 1 (299/6) (26015/512) (1/60) (1/50) :=
  splitR (11/600) innerWindowLeaf35 innerWindowLeaf36

private theorem innerWindowCover33 : Covered 8 1 (299/6) (39773/768) (1/60) (1/50) :=
  splitW (26015/512) innerWindowCover34 innerWindowLeaf37

private theorem innerWindowCover29 : Covered 8 1 (299/6) (39773/768) (1/75) (1/50) :=
  splitR (1/60) innerWindowCover30 innerWindowCover33

private theorem innerWindowCover40 : Covered 8 1 (39773/768) (6879/128) (1/60) (1/50) :=
  splitW (81047/1536) innerWindowLeaf41 innerWindowLeaf42

private theorem innerWindowCover38 : Covered 8 1 (39773/768) (6879/128) (1/75) (1/50) :=
  splitR (1/60) innerWindowLeaf39 innerWindowCover40

private theorem innerWindowCover28 : Covered 8 1 (299/6) (6879/128) (1/75) (1/50) :=
  splitW (39773/768) innerWindowCover29 innerWindowCover38

private theorem innerWindowCover46 : Covered 8 1 (299/6) (26015/512) (1/50) (7/300) :=
  splitR (13/600) innerWindowLeaf47 innerWindowLeaf48

private theorem innerWindowCover45 : Covered 8 1 (299/6) (26015/512) (1/50) (2/75) :=
  splitR (7/300) innerWindowCover46 innerWindowLeaf49

private theorem innerWindowCover51 : Covered 8 1 (26015/512) (39773/768) (1/50) (7/300) :=
  splitR (13/600) innerWindowLeaf52 innerWindowLeaf53

private theorem innerWindowCover50 : Covered 8 1 (26015/512) (39773/768) (1/50) (2/75) :=
  splitR (7/300) innerWindowCover51 innerWindowLeaf54

private theorem innerWindowCover44 : Covered 8 1 (299/6) (39773/768) (1/50) (2/75) :=
  splitW (26015/512) innerWindowCover45 innerWindowCover50

private theorem innerWindowCover56 : Covered 8 1 (39773/768) (81047/1536) (1/50) (2/75) :=
  splitR (7/300) innerWindowLeaf57 innerWindowLeaf58

private theorem innerWindowCover59 : Covered 8 1 (81047/1536) (6879/128) (1/50) (2/75) :=
  splitR (7/300) innerWindowLeaf60 innerWindowLeaf61

private theorem innerWindowCover55 : Covered 8 1 (39773/768) (6879/128) (1/50) (2/75) :=
  splitW (81047/1536) innerWindowCover56 innerWindowCover59

private theorem innerWindowCover43 : Covered 8 1 (299/6) (6879/128) (1/50) (2/75) :=
  splitW (39773/768) innerWindowCover44 innerWindowCover55

private theorem innerWindowCover27 : Covered 8 1 (299/6) (6879/128) (1/75) (2/75) :=
  splitR (1/50) innerWindowCover28 innerWindowCover43

private theorem innerWindowCover64 : Covered 8 1 (6879/128) (42775/768) (1/75) (1/50) :=
  splitR (1/60) innerWindowLeaf65 innerWindowLeaf66

private theorem innerWindowCover67 : Covered 8 1 (42775/768) (11069/192) (1/75) (1/50) :=
  splitR (1/60) innerWindowLeaf68 innerWindowLeaf69

private theorem innerWindowCover63 : Covered 8 1 (6879/128) (11069/192) (1/75) (1/50) :=
  splitW (42775/768) innerWindowCover64 innerWindowCover67

private theorem innerWindowCover71 : Covered 8 1 (6879/128) (42775/768) (1/50) (2/75) :=
  splitW (84049/1536) innerWindowLeaf72 innerWindowLeaf73

private theorem innerWindowCover74 : Covered 8 1 (42775/768) (11069/192) (1/50) (2/75) :=
  splitW (29017/512) innerWindowLeaf75 innerWindowLeaf76

private theorem innerWindowCover70 : Covered 8 1 (6879/128) (11069/192) (1/50) (2/75) :=
  splitW (42775/768) innerWindowCover71 innerWindowCover74

private theorem innerWindowCover62 : Covered 8 1 (6879/128) (11069/192) (1/75) (2/75) :=
  splitR (1/50) innerWindowCover63 innerWindowCover70

private theorem innerWindowCover26 : Covered 8 1 (299/6) (11069/192) (1/75) (2/75) :=
  splitW (6879/128) innerWindowCover27 innerWindowCover62

private theorem innerWindowCover6 : Covered 8 1 (299/6) (11069/192) 0 (2/75) :=
  splitR (1/75) innerWindowCover7 innerWindowCover26

private theorem innerWindowCover81 : Covered 8 1 (11069/192) (23639/384) (1/150) (1/75) :=
  splitW (15259/256) innerWindowLeaf82 innerWindowLeaf83

private theorem innerWindowCover79 : Covered 8 1 (11069/192) (23639/384) 0 (1/75) :=
  splitR (1/150) innerWindowLeaf80 innerWindowCover81

private theorem innerWindowCover84 : Covered 8 1 (23639/384) (2095/32) 0 (1/75) :=
  splitR (1/150) innerWindowLeaf85 innerWindowLeaf86

private theorem innerWindowCover78 : Covered 8 1 (11069/192) (2095/32) 0 (1/75) :=
  splitW (23639/384) innerWindowCover79 innerWindowCover84

private theorem innerWindowCover89 : Covered 8 1 (11069/192) (23639/384) (1/75) (1/50) :=
  splitW (15259/256) innerWindowLeaf90 innerWindowLeaf91

private theorem innerWindowCover92 : Covered 8 1 (11069/192) (23639/384) (1/50) (2/75) :=
  splitW (15259/256) innerWindowLeaf93 innerWindowLeaf94

private theorem innerWindowCover88 : Covered 8 1 (11069/192) (23639/384) (1/75) (2/75) :=
  splitR (1/50) innerWindowCover89 innerWindowCover92

private theorem innerWindowCover96 : Covered 8 1 (23639/384) (2095/32) (1/75) (1/50) :=
  splitW (48779/768) innerWindowLeaf97 innerWindowLeaf98

private theorem innerWindowCover95 : Covered 8 1 (23639/384) (2095/32) (1/75) (2/75) :=
  splitR (1/50) innerWindowCover96 innerWindowLeaf99

private theorem innerWindowCover87 : Covered 8 1 (11069/192) (2095/32) (1/75) (2/75) :=
  splitW (23639/384) innerWindowCover88 innerWindowCover95

private theorem innerWindowCover77 : Covered 8 1 (11069/192) (2095/32) 0 (2/75) :=
  splitR (1/75) innerWindowCover78 innerWindowCover87

private theorem innerWindowCover5 : Covered 8 1 (299/6) (2095/32) 0 (2/75) :=
  splitW (11069/192) innerWindowCover6 innerWindowCover77

private theorem innerWindowCover103 : Covered 8 1 (2095/32) (26641/384) 0 (1/75) :=
  splitR (1/150) innerWindowLeaf104 innerWindowLeaf105

private theorem innerWindowCover106 : Covered 8 1 (26641/384) (14071/192) 0 (1/75) :=
  splitR (1/150) innerWindowLeaf107 innerWindowLeaf108

private theorem innerWindowCover102 : Covered 8 1 (2095/32) (14071/192) 0 (1/75) :=
  splitW (26641/384) innerWindowCover103 innerWindowCover106

private theorem innerWindowCover109 : Covered 8 1 (14071/192) (3893/48) 0 (1/75) :=
  splitR (1/150) innerWindowLeaf110 innerWindowLeaf111

private theorem innerWindowCover101 : Covered 8 1 (2095/32) (3893/48) 0 (1/75) :=
  splitW (14071/192) innerWindowCover102 innerWindowCover109

private theorem innerWindowCover114 : Covered 8 1 (2095/32) (26641/384) (1/75) (2/75) :=
  splitR (1/50) innerWindowLeaf115 innerWindowLeaf116

private theorem innerWindowCover117 : Covered 8 1 (26641/384) (14071/192) (1/75) (2/75) :=
  splitR (1/50) innerWindowLeaf118 innerWindowLeaf119

private theorem innerWindowCover113 : Covered 8 1 (2095/32) (14071/192) (1/75) (2/75) :=
  splitW (26641/384) innerWindowCover114 innerWindowCover117

private theorem innerWindowCover120 : Covered 8 1 (14071/192) (3893/48) (1/75) (2/75) :=
  splitW (9881/128) innerWindowLeaf121 innerWindowLeaf122

private theorem innerWindowCover112 : Covered 8 1 (2095/32) (3893/48) (1/75) (2/75) :=
  splitW (14071/192) innerWindowCover113 innerWindowCover120

private theorem innerWindowCover100 : Covered 8 1 (2095/32) (3893/48) 0 (2/75) :=
  splitR (1/75) innerWindowCover101 innerWindowCover112

private theorem innerWindowCover4 : Covered 8 1 (299/6) (3893/48) 0 (2/75) :=
  splitW (2095/32) innerWindowCover5 innerWindowCover100

private theorem innerWindowCover126 : Covered 8 1 (3893/48) (5691/64) 0 (1/75) :=
  splitR (1/150) innerWindowLeaf127 innerWindowLeaf128

private theorem innerWindowCover125 : Covered 8 1 (3893/48) (9287/96) 0 (1/75) :=
  splitW (5691/64) innerWindowCover126 innerWindowLeaf129

private theorem innerWindowCover131 : Covered 8 1 (3893/48) (5691/64) (1/75) (2/75) :=
  splitW (32645/384) innerWindowLeaf132 innerWindowLeaf133

private theorem innerWindowCover130 : Covered 8 1 (3893/48) (9287/96) (1/75) (2/75) :=
  splitW (5691/64) innerWindowCover131 innerWindowLeaf134

private theorem innerWindowCover124 : Covered 8 1 (3893/48) (9287/96) 0 (2/75) :=
  splitR (1/75) innerWindowCover125 innerWindowCover130

private theorem innerWindowCover136 : Covered 8 1 (9287/96) (899/8) 0 (1/75) :=
  splitW (20075/192) innerWindowLeaf137 innerWindowLeaf138

private theorem innerWindowCover139 : Covered 8 1 (9287/96) (899/8) (1/75) (2/75) :=
  splitW (20075/192) innerWindowLeaf140 innerWindowLeaf141

private theorem innerWindowCover135 : Covered 8 1 (9287/96) (899/8) 0 (2/75) :=
  splitR (1/75) innerWindowCover136 innerWindowCover139

private theorem innerWindowCover123 : Covered 8 1 (3893/48) (899/8) 0 (2/75) :=
  splitW (9287/96) innerWindowCover124 innerWindowCover135

private theorem innerWindowCover3 : Covered 8 1 (299/6) (899/8) 0 (2/75) :=
  splitW (3893/48) innerWindowCover4 innerWindowCover123

private theorem innerWindowCover145 : Covered 8 1 (899/8) (12289/96) 0 (1/75) :=
  splitR (1/150) innerWindowLeaf146 innerWindowLeaf147

private theorem innerWindowCover144 : Covered 8 1 (899/8) (12289/96) 0 (2/75) :=
  splitR (1/75) innerWindowCover145 innerWindowLeaf148

private theorem innerWindowCover149 : Covered 8 1 (12289/96) (6895/48) 0 (2/75) :=
  splitR (1/75) innerWindowLeaf150 innerWindowLeaf151

private theorem innerWindowCover143 : Covered 8 1 (899/8) (6895/48) 0 (2/75) :=
  splitW (12289/96) innerWindowCover144 innerWindowCover149

private theorem innerWindowCover153 : Covered 8 1 (6895/48) (2099/12) 0 (1/75) :=
  splitW (5097/32) innerWindowLeaf154 innerWindowLeaf155

private theorem innerWindowCover156 : Covered 8 1 (6895/48) (2099/12) (1/75) (2/75) :=
  splitW (5097/32) innerWindowLeaf157 innerWindowLeaf158

private theorem innerWindowCover152 : Covered 8 1 (6895/48) (2099/12) 0 (2/75) :=
  splitR (1/75) innerWindowCover153 innerWindowCover156

private theorem innerWindowCover142 : Covered 8 1 (899/8) (2099/12) 0 (2/75) :=
  splitW (6895/48) innerWindowCover143 innerWindowCover152

private theorem innerWindowCover2 : Covered 8 1 (299/6) (2099/12) 0 (2/75) :=
  splitW (899/8) innerWindowCover3 innerWindowCover142

private theorem innerWindowCover162 : Covered 8 1 (2099/12) (3299/16) 0 (1/75) :=
  splitW (18293/96) innerWindowLeaf163 innerWindowLeaf164

private theorem innerWindowCover161 : Covered 8 1 (2099/12) (3299/16) 0 (2/75) :=
  splitR (1/75) innerWindowCover162 innerWindowLeaf165

private theorem innerWindowCover166 : Covered 8 1 (3299/16) (5699/24) 0 (2/75) :=
  splitR (1/75) innerWindowLeaf167 innerWindowLeaf168

private theorem innerWindowCover160 : Covered 8 1 (2099/12) (5699/24) 0 (2/75) :=
  splitW (3299/16) innerWindowCover161 innerWindowCover166

private theorem innerWindowCover170 : Covered 8 1 (5699/24) (12899/48) 0 (2/75) :=
  splitR (1/75) innerWindowLeaf171 innerWindowLeaf172

private theorem innerWindowCover173 : Covered 8 1 (12899/48) 300 0 (2/75) :=
  splitR (1/75) innerWindowLeaf174 innerWindowLeaf175

private theorem innerWindowCover169 : Covered 8 1 (5699/24) 300 0 (2/75) :=
  splitW (12899/48) innerWindowCover170 innerWindowCover173

private theorem innerWindowCover159 : Covered 8 1 (2099/12) 300 0 (2/75) :=
  splitW (5699/24) innerWindowCover160 innerWindowCover169

private theorem innerWindowCover1 : Covered 8 1 (299/6) 300 0 (2/75) :=
  splitW (2099/12) innerWindowCover2 innerWindowCover159

theorem innerCovered : Covered 8 1 (299/6) 300 0 (2/75) := innerWindowCover1

end Borcea.OuterWindow
