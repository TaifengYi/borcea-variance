import Borcea.EndpointTenthFockBatch1
import Borcea.EndpointTenthFockBatch2
import Borcea.EndpointTenthFockBatch3
import Borcea.EndpointTenthFockBatch4
import Borcea.EndpointTenthFockBatch5
import Borcea.EndpointTenthFockBatch6
import Borcea.EndpointTenthFockBatch7
import Borcea.EndpointTenthFockBatch8
import Borcea.EndpointTenthFockBatch9
import Borcea.EndpointTenthFockBatch10
import Borcea.EndpointTenthFockBatch11
import Borcea.EndpointTenthFockBatch12
import Borcea.EndpointTenthFockBatch13
import Borcea.EndpointTenthFockBatch14
import Borcea.EndpointTenthFockBatch15
import Borcea.EndpointTenthFockBatch16
import Borcea.EndpointTenthFockBatch17
import Borcea.EndpointTenthFockBatch18
import Borcea.EndpointTenthFockBatch19
import Borcea.EndpointTenthFockBatch20
import Borcea.EndpointTenthFockBatch21
import Borcea.EndpointTenthFockBatch22
import Borcea.EndpointTenthFockBatch23
import Borcea.EndpointTenthFockBatch24
import Borcea.EndpointTenthFockBatch25
import Borcea.EndpointTenthFockBatch26
import Borcea.EndpointTenthFockBatch27
import Borcea.EndpointTenthFockBatch28
import Borcea.EndpointTenthFockBatch29
import Borcea.EndpointTenthFockBatch30

namespace Borcea.TenthFockCells

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private theorem fockNode15 : Covered ⟨(581/32),(151/8)⟩ ⟨(9/40),(35/128)⟩ := splitI (319/1280) fockLeaf16 fockLeaf17

private theorem fockNode13 : Covered ⟨(279/16),(151/8)⟩ ⟨(9/40),(35/128)⟩ := splitX (581/32) fockLeaf14 fockNode15

private theorem fockNode18 : Covered ⟨(279/16),(151/8)⟩ ⟨(35/128),(103/320)⟩ := splitX (581/32) fockLeaf19 fockLeaf20

private theorem fockNode12 : Covered ⟨(279/16),(151/8)⟩ ⟨(9/40),(103/320)⟩ := splitI (35/128) fockNode13 fockNode18

private theorem fockNode10 : Covered ⟨16,(151/8)⟩ ⟨(9/40),(103/320)⟩ := splitX (279/16) fockLeaf11 fockNode12

private theorem fockNode23 : Covered ⟨(279/16),(151/8)⟩ ⟨(103/320),(67/160)⟩ := splitI (237/640) fockLeaf24 fockLeaf25

private theorem fockNode21 : Covered ⟨16,(151/8)⟩ ⟨(103/320),(67/160)⟩ := splitX (279/16) fockLeaf22 fockNode23

private theorem fockNode9 : Covered ⟨16,(151/8)⟩ ⟨(9/40),(67/160)⟩ := splitI (103/320) fockNode10 fockNode21

private theorem fockNode33 : Covered ⟨(1231/64),(627/32)⟩ ⟨(9/40),(319/1280)⟩ := splitI (607/2560) fockLeaf34 fockLeaf35

private theorem fockNode31 : Covered ⟨(151/8),(627/32)⟩ ⟨(9/40),(319/1280)⟩ := splitX (1231/64) fockLeaf32 fockNode33

private theorem fockNode36 : Covered ⟨(151/8),(627/32)⟩ ⟨(319/1280),(35/128)⟩ := splitX (1231/64) fockLeaf37 fockLeaf38

private theorem fockNode30 : Covered ⟨(151/8),(627/32)⟩ ⟨(9/40),(35/128)⟩ := splitI (319/1280) fockNode31 fockNode36

private theorem fockNode44 : Covered ⟨(2531/128),(1277/64)⟩ ⟨(9/40),(607/2560)⟩ := splitI (1183/5120) fockLeaf45 fockLeaf46

private theorem fockNode42 : Covered ⟨(627/32),(1277/64)⟩ ⟨(9/40),(607/2560)⟩ := splitX (2531/128) fockLeaf43 fockNode44

private theorem fockNode47 : Covered ⟨(627/32),(1277/64)⟩ ⟨(607/2560),(319/1280)⟩ := splitX (2531/128) fockLeaf48 fockLeaf49

private theorem fockNode41 : Covered ⟨(627/32),(1277/64)⟩ ⟨(9/40),(319/1280)⟩ := splitI (607/2560) fockNode42 fockNode47

private theorem fockNode52 : Covered ⟨(1277/64),(2577/128)⟩ ⟨(9/40),(607/2560)⟩ := splitI (1183/5120) fockLeaf53 fockLeaf54

private theorem fockNode56 : Covered ⟨(2577/128),(325/16)⟩ ⟨(9/40),(1183/5120)⟩ := splitX (5177/256) fockLeaf57 fockLeaf58

private theorem fockNode59 : Covered ⟨(2577/128),(325/16)⟩ ⟨(1183/5120),(607/2560)⟩ := splitX (5177/256) fockLeaf60 fockLeaf61

private theorem fockNode55 : Covered ⟨(2577/128),(325/16)⟩ ⟨(9/40),(607/2560)⟩ := splitI (1183/5120) fockNode56 fockNode59

private theorem fockNode51 : Covered ⟨(1277/64),(325/16)⟩ ⟨(9/40),(607/2560)⟩ := splitX (2577/128) fockNode52 fockNode55

private theorem fockNode63 : Covered ⟨(1277/64),(2577/128)⟩ ⟨(607/2560),(319/1280)⟩ := splitI (249/1024) fockLeaf64 fockLeaf65

private theorem fockNode66 : Covered ⟨(2577/128),(325/16)⟩ ⟨(607/2560),(319/1280)⟩ := splitI (249/1024) fockLeaf67 fockLeaf68

private theorem fockNode62 : Covered ⟨(1277/64),(325/16)⟩ ⟨(607/2560),(319/1280)⟩ := splitX (2577/128) fockNode63 fockNode66

private theorem fockNode50 : Covered ⟨(1277/64),(325/16)⟩ ⟨(9/40),(319/1280)⟩ := splitI (607/2560) fockNode51 fockNode62

private theorem fockNode40 : Covered ⟨(627/32),(325/16)⟩ ⟨(9/40),(319/1280)⟩ := splitX (1277/64) fockNode41 fockNode50

private theorem fockNode70 : Covered ⟨(627/32),(1277/64)⟩ ⟨(319/1280),(35/128)⟩ := splitI (669/2560) fockLeaf71 fockLeaf72

private theorem fockNode76 : Covered ⟨(2577/128),(325/16)⟩ ⟨(319/1280),(669/2560)⟩ := splitI (1307/5120) fockLeaf77 fockLeaf78

private theorem fockNode74 : Covered ⟨(1277/64),(325/16)⟩ ⟨(319/1280),(669/2560)⟩ := splitX (2577/128) fockLeaf75 fockNode76

private theorem fockNode79 : Covered ⟨(1277/64),(325/16)⟩ ⟨(669/2560),(35/128)⟩ := splitX (2577/128) fockLeaf80 fockLeaf81

private theorem fockNode73 : Covered ⟨(1277/64),(325/16)⟩ ⟨(319/1280),(35/128)⟩ := splitI (669/2560) fockNode74 fockNode79

private theorem fockNode69 : Covered ⟨(627/32),(325/16)⟩ ⟨(319/1280),(35/128)⟩ := splitX (1277/64) fockNode70 fockNode73

private theorem fockNode39 : Covered ⟨(627/32),(325/16)⟩ ⟨(9/40),(35/128)⟩ := splitI (319/1280) fockNode40 fockNode69

private theorem fockNode29 : Covered ⟨(151/8),(325/16)⟩ ⟨(9/40),(35/128)⟩ := splitX (627/32) fockNode30 fockNode39

private theorem fockNode84 : Covered ⟨(151/8),(627/32)⟩ ⟨(35/128),(381/1280)⟩ := splitX (1231/64) fockLeaf85 fockLeaf86

private theorem fockNode83 : Covered ⟨(151/8),(627/32)⟩ ⟨(35/128),(103/320)⟩ := splitI (381/1280) fockNode84 fockLeaf87

private theorem fockNode90 : Covered ⟨(627/32),(1277/64)⟩ ⟨(35/128),(381/1280)⟩ := splitI (731/2560) fockLeaf91 fockLeaf92

private theorem fockNode93 : Covered ⟨(1277/64),(325/16)⟩ ⟨(35/128),(381/1280)⟩ := splitI (731/2560) fockLeaf94 fockLeaf95

private theorem fockNode89 : Covered ⟨(627/32),(325/16)⟩ ⟨(35/128),(381/1280)⟩ := splitX (1277/64) fockNode90 fockNode93

private theorem fockNode98 : Covered ⟨(1277/64),(325/16)⟩ ⟨(381/1280),(103/320)⟩ := splitI (793/2560) fockLeaf99 fockLeaf100

private theorem fockNode96 : Covered ⟨(627/32),(325/16)⟩ ⟨(381/1280),(103/320)⟩ := splitX (1277/64) fockLeaf97 fockNode98

private theorem fockNode88 : Covered ⟨(627/32),(325/16)⟩ ⟨(35/128),(103/320)⟩ := splitI (381/1280) fockNode89 fockNode96

private theorem fockNode82 : Covered ⟨(151/8),(325/16)⟩ ⟨(35/128),(103/320)⟩ := splitX (627/32) fockNode83 fockNode88

private theorem fockNode28 : Covered ⟨(151/8),(325/16)⟩ ⟨(9/40),(103/320)⟩ := splitI (35/128) fockNode29 fockNode82

private theorem fockNode109 : Covered ⟨(325/16),(5223/256)⟩ ⟨(9/40),(1183/5120)⟩ := splitI (467/2048) fockLeaf110 fockLeaf111

private theorem fockNode112 : Covered ⟨(5223/256),(2623/128)⟩ ⟨(9/40),(1183/5120)⟩ := splitI (467/2048) fockLeaf113 fockLeaf114

private theorem fockNode108 : Covered ⟨(325/16),(2623/128)⟩ ⟨(9/40),(1183/5120)⟩ := splitX (5223/256) fockNode109 fockNode112

private theorem fockNode115 : Covered ⟨(325/16),(2623/128)⟩ ⟨(1183/5120),(607/2560)⟩ := splitX (5223/256) fockLeaf116 fockLeaf117

private theorem fockNode107 : Covered ⟨(325/16),(2623/128)⟩ ⟨(9/40),(607/2560)⟩ := splitI (1183/5120) fockNode108 fockNode115

private theorem fockNode120 : Covered ⟨(2623/128),(5269/256)⟩ ⟨(9/40),(1183/5120)⟩ := splitI (467/2048) fockLeaf121 fockLeaf122

private theorem fockNode123 : Covered ⟨(5269/256),(1323/64)⟩ ⟨(9/40),(1183/5120)⟩ := splitI (467/2048) fockLeaf124 fockLeaf125

private theorem fockNode119 : Covered ⟨(2623/128),(1323/64)⟩ ⟨(9/40),(1183/5120)⟩ := splitX (5269/256) fockNode120 fockNode123

private theorem fockNode127 : Covered ⟨(2623/128),(5269/256)⟩ ⟨(1183/5120),(607/2560)⟩ := splitI (2397/10240) fockLeaf128 fockLeaf129

private theorem fockNode130 : Covered ⟨(5269/256),(1323/64)⟩ ⟨(1183/5120),(607/2560)⟩ := splitI (2397/10240) fockLeaf131 fockLeaf132

private theorem fockNode126 : Covered ⟨(2623/128),(1323/64)⟩ ⟨(1183/5120),(607/2560)⟩ := splitX (5269/256) fockNode127 fockNode130

private theorem fockNode118 : Covered ⟨(2623/128),(1323/64)⟩ ⟨(9/40),(607/2560)⟩ := splitI (1183/5120) fockNode119 fockNode126

private theorem fockNode106 : Covered ⟨(325/16),(1323/64)⟩ ⟨(9/40),(607/2560)⟩ := splitX (2623/128) fockNode107 fockNode118

private theorem fockNode135 : Covered ⟨(325/16),(2623/128)⟩ ⟨(607/2560),(249/1024)⟩ := splitX (5223/256) fockLeaf136 fockLeaf137

private theorem fockNode134 : Covered ⟨(325/16),(2623/128)⟩ ⟨(607/2560),(319/1280)⟩ := splitI (249/1024) fockNode135 fockLeaf138

private theorem fockNode140 : Covered ⟨(2623/128),(1323/64)⟩ ⟨(607/2560),(249/1024)⟩ := splitX (5269/256) fockLeaf141 fockLeaf142

private theorem fockNode143 : Covered ⟨(2623/128),(1323/64)⟩ ⟨(249/1024),(319/1280)⟩ := splitX (5269/256) fockLeaf144 fockLeaf145

private theorem fockNode139 : Covered ⟨(2623/128),(1323/64)⟩ ⟨(607/2560),(319/1280)⟩ := splitI (249/1024) fockNode140 fockNode143

private theorem fockNode133 : Covered ⟨(325/16),(1323/64)⟩ ⟨(607/2560),(319/1280)⟩ := splitX (2623/128) fockNode134 fockNode139

private theorem fockNode105 : Covered ⟨(325/16),(1323/64)⟩ ⟨(9/40),(319/1280)⟩ := splitI (607/2560) fockNode106 fockNode133

private theorem fockNode151 : Covered ⟨(1323/64),(5315/256)⟩ ⟨(9/40),(467/2048)⟩ := splitX (10607/512) fockLeaf152 fockLeaf153

private theorem fockNode150 : Covered ⟨(1323/64),(5315/256)⟩ ⟨(9/40),(1183/5120)⟩ := splitI (467/2048) fockNode151 fockLeaf154

private theorem fockNode156 : Covered ⟨(5315/256),(2669/128)⟩ ⟨(9/40),(467/2048)⟩ := splitX (10653/512) fockLeaf157 fockLeaf158

private theorem fockNode159 : Covered ⟨(5315/256),(2669/128)⟩ ⟨(467/2048),(1183/5120)⟩ := splitX (10653/512) fockLeaf160 fockLeaf161

private theorem fockNode155 : Covered ⟨(5315/256),(2669/128)⟩ ⟨(9/40),(1183/5120)⟩ := splitI (467/2048) fockNode156 fockNode159

private theorem fockNode149 : Covered ⟨(1323/64),(2669/128)⟩ ⟨(9/40),(1183/5120)⟩ := splitX (5315/256) fockNode150 fockNode155

private theorem fockNode163 : Covered ⟨(1323/64),(5315/256)⟩ ⟨(1183/5120),(607/2560)⟩ := splitI (2397/10240) fockLeaf164 fockLeaf165

private theorem fockNode166 : Covered ⟨(5315/256),(2669/128)⟩ ⟨(1183/5120),(607/2560)⟩ := splitI (2397/10240) fockLeaf167 fockLeaf168

private theorem fockNode162 : Covered ⟨(1323/64),(2669/128)⟩ ⟨(1183/5120),(607/2560)⟩ := splitX (5315/256) fockNode163 fockNode166

private theorem fockNode148 : Covered ⟨(1323/64),(2669/128)⟩ ⟨(9/40),(607/2560)⟩ := splitI (1183/5120) fockNode149 fockNode162

private theorem fockNode174 : Covered ⟨(10699/512),(5361/256)⟩ ⟨(9/40),(467/2048)⟩ := splitI (4639/20480) fockLeaf175 fockLeaf176

private theorem fockNode172 : Covered ⟨(2669/128),(5361/256)⟩ ⟨(9/40),(467/2048)⟩ := splitX (10699/512) fockLeaf173 fockNode174

private theorem fockNode177 : Covered ⟨(2669/128),(5361/256)⟩ ⟨(467/2048),(1183/5120)⟩ := splitX (10699/512) fockLeaf178 fockLeaf179

private theorem fockNode171 : Covered ⟨(2669/128),(5361/256)⟩ ⟨(9/40),(1183/5120)⟩ := splitI (467/2048) fockNode172 fockNode177

private theorem fockNode182 : Covered ⟨(5361/256),(10745/512)⟩ ⟨(9/40),(467/2048)⟩ := splitI (4639/20480) fockLeaf183 fockLeaf184

private theorem fockNode185 : Covered ⟨(10745/512),(673/32)⟩ ⟨(9/40),(467/2048)⟩ := splitI (4639/20480) fockLeaf186 fockLeaf187

private theorem fockNode181 : Covered ⟨(5361/256),(673/32)⟩ ⟨(9/40),(467/2048)⟩ := splitX (10745/512) fockNode182 fockNode185

private theorem fockNode188 : Covered ⟨(5361/256),(673/32)⟩ ⟨(467/2048),(1183/5120)⟩ := splitX (10745/512) fockLeaf189 fockLeaf190

private theorem fockNode180 : Covered ⟨(5361/256),(673/32)⟩ ⟨(9/40),(1183/5120)⟩ := splitI (467/2048) fockNode181 fockNode188

private theorem fockNode170 : Covered ⟨(2669/128),(673/32)⟩ ⟨(9/40),(1183/5120)⟩ := splitX (5361/256) fockNode171 fockNode180

private theorem fockNode192 : Covered ⟨(2669/128),(5361/256)⟩ ⟨(1183/5120),(607/2560)⟩ := splitI (2397/10240) fockLeaf193 fockLeaf194

private theorem fockNode196 : Covered ⟨(5361/256),(673/32)⟩ ⟨(1183/5120),(2397/10240)⟩ := splitX (10745/512) fockLeaf197 fockLeaf198

private theorem fockNode195 : Covered ⟨(5361/256),(673/32)⟩ ⟨(1183/5120),(607/2560)⟩ := splitI (2397/10240) fockNode196 fockLeaf199

private theorem fockNode191 : Covered ⟨(2669/128),(673/32)⟩ ⟨(1183/5120),(607/2560)⟩ := splitX (5361/256) fockNode192 fockNode195

private theorem fockNode169 : Covered ⟨(2669/128),(673/32)⟩ ⟨(9/40),(607/2560)⟩ := splitI (1183/5120) fockNode170 fockNode191

private theorem fockNode147 : Covered ⟨(1323/64),(673/32)⟩ ⟨(9/40),(607/2560)⟩ := splitX (2669/128) fockNode148 fockNode169

private theorem fockNode203 : Covered ⟨(1323/64),(5315/256)⟩ ⟨(607/2560),(249/1024)⟩ := splitI (2459/10240) fockLeaf204 fockLeaf205

private theorem fockNode206 : Covered ⟨(5315/256),(2669/128)⟩ ⟨(607/2560),(249/1024)⟩ := splitI (2459/10240) fockLeaf207 fockLeaf208

private theorem fockNode202 : Covered ⟨(1323/64),(2669/128)⟩ ⟨(607/2560),(249/1024)⟩ := splitX (5315/256) fockNode203 fockNode206

private theorem fockNode209 : Covered ⟨(1323/64),(2669/128)⟩ ⟨(249/1024),(319/1280)⟩ := splitX (5315/256) fockLeaf210 fockLeaf211

private theorem fockNode201 : Covered ⟨(1323/64),(2669/128)⟩ ⟨(607/2560),(319/1280)⟩ := splitI (249/1024) fockNode202 fockNode209

private theorem fockNode214 : Covered ⟨(2669/128),(5361/256)⟩ ⟨(607/2560),(249/1024)⟩ := splitI (2459/10240) fockLeaf215 fockLeaf216

private theorem fockNode217 : Covered ⟨(5361/256),(673/32)⟩ ⟨(607/2560),(249/1024)⟩ := splitI (2459/10240) fockLeaf218 fockLeaf219

private theorem fockNode213 : Covered ⟨(2669/128),(673/32)⟩ ⟨(607/2560),(249/1024)⟩ := splitX (5361/256) fockNode214 fockNode217

private theorem fockNode221 : Covered ⟨(2669/128),(5361/256)⟩ ⟨(249/1024),(319/1280)⟩ := splitI (2521/10240) fockLeaf222 fockLeaf223

private theorem fockNode224 : Covered ⟨(5361/256),(673/32)⟩ ⟨(249/1024),(319/1280)⟩ := splitI (2521/10240) fockLeaf225 fockLeaf226

private theorem fockNode220 : Covered ⟨(2669/128),(673/32)⟩ ⟨(249/1024),(319/1280)⟩ := splitX (5361/256) fockNode221 fockNode224

private theorem fockNode212 : Covered ⟨(2669/128),(673/32)⟩ ⟨(607/2560),(319/1280)⟩ := splitI (249/1024) fockNode213 fockNode220

private theorem fockNode200 : Covered ⟨(1323/64),(673/32)⟩ ⟨(607/2560),(319/1280)⟩ := splitX (2669/128) fockNode201 fockNode212

private theorem fockNode146 : Covered ⟨(1323/64),(673/32)⟩ ⟨(9/40),(319/1280)⟩ := splitI (607/2560) fockNode147 fockNode200

private theorem fockNode104 : Covered ⟨(325/16),(673/32)⟩ ⟨(9/40),(319/1280)⟩ := splitX (1323/64) fockNode105 fockNode146

private theorem fockNode230 : Covered ⟨(325/16),(2623/128)⟩ ⟨(319/1280),(669/2560)⟩ := splitI (1307/5120) fockLeaf231 fockLeaf232

private theorem fockNode233 : Covered ⟨(2623/128),(1323/64)⟩ ⟨(319/1280),(669/2560)⟩ := splitI (1307/5120) fockLeaf234 fockLeaf235

private theorem fockNode229 : Covered ⟨(325/16),(1323/64)⟩ ⟨(319/1280),(669/2560)⟩ := splitX (2623/128) fockNode230 fockNode233

private theorem fockNode238 : Covered ⟨(2623/128),(1323/64)⟩ ⟨(669/2560),(35/128)⟩ := splitI (1369/5120) fockLeaf239 fockLeaf240

private theorem fockNode236 : Covered ⟨(325/16),(1323/64)⟩ ⟨(669/2560),(35/128)⟩ := splitX (2623/128) fockLeaf237 fockNode238

private theorem fockNode228 : Covered ⟨(325/16),(1323/64)⟩ ⟨(319/1280),(35/128)⟩ := splitI (669/2560) fockNode229 fockNode236

private theorem fockNode244 : Covered ⟨(1323/64),(2669/128)⟩ ⟨(319/1280),(1307/5120)⟩ := splitX (5315/256) fockLeaf245 fockLeaf246

private theorem fockNode243 : Covered ⟨(1323/64),(2669/128)⟩ ⟨(319/1280),(669/2560)⟩ := splitI (1307/5120) fockNode244 fockLeaf247

private theorem fockNode249 : Covered ⟨(2669/128),(673/32)⟩ ⟨(319/1280),(1307/5120)⟩ := splitX (5361/256) fockLeaf250 fockLeaf251

private theorem fockNode252 : Covered ⟨(2669/128),(673/32)⟩ ⟨(1307/5120),(669/2560)⟩ := splitX (5361/256) fockLeaf253 fockLeaf254

private theorem fockNode248 : Covered ⟨(2669/128),(673/32)⟩ ⟨(319/1280),(669/2560)⟩ := splitI (1307/5120) fockNode249 fockNode252

private theorem fockNode242 : Covered ⟨(1323/64),(673/32)⟩ ⟨(319/1280),(669/2560)⟩ := splitX (2669/128) fockNode243 fockNode248

private theorem fockNode256 : Covered ⟨(1323/64),(2669/128)⟩ ⟨(669/2560),(35/128)⟩ := splitI (1369/5120) fockLeaf257 fockLeaf258

private theorem fockNode259 : Covered ⟨(2669/128),(673/32)⟩ ⟨(669/2560),(35/128)⟩ := splitI (1369/5120) fockLeaf260 fockLeaf261

private theorem fockNode255 : Covered ⟨(1323/64),(673/32)⟩ ⟨(669/2560),(35/128)⟩ := splitX (2669/128) fockNode256 fockNode259

private theorem fockNode241 : Covered ⟨(1323/64),(673/32)⟩ ⟨(319/1280),(35/128)⟩ := splitI (669/2560) fockNode242 fockNode255

private theorem fockNode227 : Covered ⟨(325/16),(673/32)⟩ ⟨(319/1280),(35/128)⟩ := splitX (1323/64) fockNode228 fockNode241

private theorem fockNode103 : Covered ⟨(325/16),(673/32)⟩ ⟨(9/40),(35/128)⟩ := splitI (319/1280) fockNode104 fockNode227

private theorem fockNode270 : Covered ⟨(673/32),(10791/512)⟩ ⟨(9/40),(467/2048)⟩ := splitI (4639/20480) fockLeaf271 fockLeaf272

private theorem fockNode273 : Covered ⟨(10791/512),(5407/256)⟩ ⟨(9/40),(467/2048)⟩ := splitI (4639/20480) fockLeaf274 fockLeaf275

private theorem fockNode269 : Covered ⟨(673/32),(5407/256)⟩ ⟨(9/40),(467/2048)⟩ := splitX (10791/512) fockNode270 fockNode273

private theorem fockNode277 : Covered ⟨(673/32),(10791/512)⟩ ⟨(467/2048),(1183/5120)⟩ := splitI (4701/20480) fockLeaf278 fockLeaf279

private theorem fockNode280 : Covered ⟨(10791/512),(5407/256)⟩ ⟨(467/2048),(1183/5120)⟩ := splitI (4701/20480) fockLeaf281 fockLeaf282

private theorem fockNode276 : Covered ⟨(673/32),(5407/256)⟩ ⟨(467/2048),(1183/5120)⟩ := splitX (10791/512) fockNode277 fockNode280

private theorem fockNode268 : Covered ⟨(673/32),(5407/256)⟩ ⟨(9/40),(1183/5120)⟩ := splitI (467/2048) fockNode269 fockNode276

private theorem fockNode285 : Covered ⟨(5407/256),(10837/512)⟩ ⟨(9/40),(467/2048)⟩ := splitI (4639/20480) fockLeaf286 fockLeaf287

private theorem fockNode288 : Covered ⟨(10837/512),(2715/128)⟩ ⟨(9/40),(467/2048)⟩ := splitI (4639/20480) fockLeaf289 fockLeaf290

private theorem fockNode284 : Covered ⟨(5407/256),(2715/128)⟩ ⟨(9/40),(467/2048)⟩ := splitX (10837/512) fockNode285 fockNode288

private theorem fockNode292 : Covered ⟨(5407/256),(10837/512)⟩ ⟨(467/2048),(1183/5120)⟩ := splitI (4701/20480) fockLeaf293 fockLeaf294

private theorem fockNode295 : Covered ⟨(10837/512),(2715/128)⟩ ⟨(467/2048),(1183/5120)⟩ := splitI (4701/20480) fockLeaf296 fockLeaf297

private theorem fockNode291 : Covered ⟨(5407/256),(2715/128)⟩ ⟨(467/2048),(1183/5120)⟩ := splitX (10837/512) fockNode292 fockNode295

private theorem fockNode283 : Covered ⟨(5407/256),(2715/128)⟩ ⟨(9/40),(1183/5120)⟩ := splitI (467/2048) fockNode284 fockNode291

private theorem fockNode267 : Covered ⟨(673/32),(2715/128)⟩ ⟨(9/40),(1183/5120)⟩ := splitX (5407/256) fockNode268 fockNode283

private theorem fockNode300 : Covered ⟨(673/32),(5407/256)⟩ ⟨(1183/5120),(2397/10240)⟩ := splitX (10791/512) fockLeaf301 fockLeaf302

private theorem fockNode299 : Covered ⟨(673/32),(5407/256)⟩ ⟨(1183/5120),(607/2560)⟩ := splitI (2397/10240) fockNode300 fockLeaf303

private theorem fockNode305 : Covered ⟨(5407/256),(2715/128)⟩ ⟨(1183/5120),(2397/10240)⟩ := splitX (10837/512) fockLeaf306 fockLeaf307

private theorem fockNode308 : Covered ⟨(5407/256),(2715/128)⟩ ⟨(2397/10240),(607/2560)⟩ := splitX (10837/512) fockLeaf309 fockLeaf310

private theorem fockNode304 : Covered ⟨(5407/256),(2715/128)⟩ ⟨(1183/5120),(607/2560)⟩ := splitI (2397/10240) fockNode305 fockNode308

private theorem fockNode298 : Covered ⟨(673/32),(2715/128)⟩ ⟨(1183/5120),(607/2560)⟩ := splitX (5407/256) fockNode299 fockNode304

private theorem fockNode266 : Covered ⟨(673/32),(2715/128)⟩ ⟨(9/40),(607/2560)⟩ := splitI (1183/5120) fockNode267 fockNode298

private theorem fockNode315 : Covered ⟨(2715/128),(5453/256)⟩ ⟨(9/40),(4639/20480)⟩ := splitX (10883/512) fockLeaf316 fockLeaf317

private theorem fockNode318 : Covered ⟨(2715/128),(5453/256)⟩ ⟨(4639/20480),(467/2048)⟩ := splitX (10883/512) fockLeaf319 fockLeaf320

private theorem fockNode314 : Covered ⟨(2715/128),(5453/256)⟩ ⟨(9/40),(467/2048)⟩ := splitI (4639/20480) fockNode315 fockNode318

private theorem fockNode322 : Covered ⟨(5453/256),(1369/64)⟩ ⟨(9/40),(4639/20480)⟩ := splitX (10929/512) fockLeaf323 fockLeaf324

private theorem fockNode325 : Covered ⟨(5453/256),(1369/64)⟩ ⟨(4639/20480),(467/2048)⟩ := splitX (10929/512) fockLeaf326 fockLeaf327

private theorem fockNode321 : Covered ⟨(5453/256),(1369/64)⟩ ⟨(9/40),(467/2048)⟩ := splitI (4639/20480) fockNode322 fockNode325

private theorem fockNode313 : Covered ⟨(2715/128),(1369/64)⟩ ⟨(9/40),(467/2048)⟩ := splitX (5453/256) fockNode314 fockNode321

private theorem fockNode330 : Covered ⟨(2715/128),(5453/256)⟩ ⟨(467/2048),(4701/20480)⟩ := splitX (10883/512) fockLeaf331 fockLeaf332

private theorem fockNode329 : Covered ⟨(2715/128),(5453/256)⟩ ⟨(467/2048),(1183/5120)⟩ := splitI (4701/20480) fockNode330 fockLeaf333

private theorem fockNode335 : Covered ⟨(5453/256),(1369/64)⟩ ⟨(467/2048),(4701/20480)⟩ := splitX (10929/512) fockLeaf336 fockLeaf337

private theorem fockNode338 : Covered ⟨(5453/256),(1369/64)⟩ ⟨(4701/20480),(1183/5120)⟩ := splitX (10929/512) fockLeaf339 fockLeaf340

private theorem fockNode334 : Covered ⟨(5453/256),(1369/64)⟩ ⟨(467/2048),(1183/5120)⟩ := splitI (4701/20480) fockNode335 fockNode338

private theorem fockNode328 : Covered ⟨(2715/128),(1369/64)⟩ ⟨(467/2048),(1183/5120)⟩ := splitX (5453/256) fockNode329 fockNode334

private theorem fockNode312 : Covered ⟨(2715/128),(1369/64)⟩ ⟨(9/40),(1183/5120)⟩ := splitI (467/2048) fockNode313 fockNode328

private theorem fockNode343 : Covered ⟨(2715/128),(5453/256)⟩ ⟨(1183/5120),(2397/10240)⟩ := splitI (4763/20480) fockLeaf344 fockLeaf345

private theorem fockNode346 : Covered ⟨(5453/256),(1369/64)⟩ ⟨(1183/5120),(2397/10240)⟩ := splitI (4763/20480) fockLeaf347 fockLeaf348

private theorem fockNode342 : Covered ⟨(2715/128),(1369/64)⟩ ⟨(1183/5120),(2397/10240)⟩ := splitX (5453/256) fockNode343 fockNode346

private theorem fockNode350 : Covered ⟨(2715/128),(5453/256)⟩ ⟨(2397/10240),(607/2560)⟩ := splitI (965/4096) fockLeaf351 fockLeaf352

private theorem fockNode353 : Covered ⟨(5453/256),(1369/64)⟩ ⟨(2397/10240),(607/2560)⟩ := splitI (965/4096) fockLeaf354 fockLeaf355

private theorem fockNode349 : Covered ⟨(2715/128),(1369/64)⟩ ⟨(2397/10240),(607/2560)⟩ := splitX (5453/256) fockNode350 fockNode353

private theorem fockNode341 : Covered ⟨(2715/128),(1369/64)⟩ ⟨(1183/5120),(607/2560)⟩ := splitI (2397/10240) fockNode342 fockNode349

private theorem fockNode311 : Covered ⟨(2715/128),(1369/64)⟩ ⟨(9/40),(607/2560)⟩ := splitI (1183/5120) fockNode312 fockNode341

private theorem fockNode265 : Covered ⟨(673/32),(1369/64)⟩ ⟨(9/40),(607/2560)⟩ := splitX (2715/128) fockNode266 fockNode311

private theorem fockNode359 : Covered ⟨(673/32),(5407/256)⟩ ⟨(607/2560),(249/1024)⟩ := splitI (2459/10240) fockLeaf360 fockLeaf361

private theorem fockNode362 : Covered ⟨(5407/256),(2715/128)⟩ ⟨(607/2560),(249/1024)⟩ := splitI (2459/10240) fockLeaf363 fockLeaf364

private theorem fockNode358 : Covered ⟨(673/32),(2715/128)⟩ ⟨(607/2560),(249/1024)⟩ := splitX (5407/256) fockNode359 fockNode362

private theorem fockNode366 : Covered ⟨(673/32),(5407/256)⟩ ⟨(249/1024),(319/1280)⟩ := splitI (2521/10240) fockLeaf367 fockLeaf368

private theorem fockNode369 : Covered ⟨(5407/256),(2715/128)⟩ ⟨(249/1024),(319/1280)⟩ := splitI (2521/10240) fockLeaf370 fockLeaf371

private theorem fockNode365 : Covered ⟨(673/32),(2715/128)⟩ ⟨(249/1024),(319/1280)⟩ := splitX (5407/256) fockNode366 fockNode369

private theorem fockNode357 : Covered ⟨(673/32),(2715/128)⟩ ⟨(607/2560),(319/1280)⟩ := splitI (249/1024) fockNode358 fockNode365

private theorem fockNode374 : Covered ⟨(2715/128),(1369/64)⟩ ⟨(607/2560),(2459/10240)⟩ := splitX (5453/256) fockLeaf375 fockLeaf376

private theorem fockNode377 : Covered ⟨(2715/128),(1369/64)⟩ ⟨(2459/10240),(249/1024)⟩ := splitX (5453/256) fockLeaf378 fockLeaf379

private theorem fockNode373 : Covered ⟨(2715/128),(1369/64)⟩ ⟨(607/2560),(249/1024)⟩ := splitI (2459/10240) fockNode374 fockNode377

private theorem fockNode381 : Covered ⟨(2715/128),(1369/64)⟩ ⟨(249/1024),(2521/10240)⟩ := splitX (5453/256) fockLeaf382 fockLeaf383

private theorem fockNode384 : Covered ⟨(2715/128),(1369/64)⟩ ⟨(2521/10240),(319/1280)⟩ := splitX (5453/256) fockLeaf385 fockLeaf386

private theorem fockNode380 : Covered ⟨(2715/128),(1369/64)⟩ ⟨(249/1024),(319/1280)⟩ := splitI (2521/10240) fockNode381 fockNode384

private theorem fockNode372 : Covered ⟨(2715/128),(1369/64)⟩ ⟨(607/2560),(319/1280)⟩ := splitI (249/1024) fockNode373 fockNode380

private theorem fockNode356 : Covered ⟨(673/32),(1369/64)⟩ ⟨(607/2560),(319/1280)⟩ := splitX (2715/128) fockNode357 fockNode372

private theorem fockNode264 : Covered ⟨(673/32),(1369/64)⟩ ⟨(9/40),(319/1280)⟩ := splitI (607/2560) fockNode265 fockNode356

private theorem fockNode394 : Covered ⟨(1369/64),(10975/512)⟩ ⟨(9/40),(4639/20480)⟩ := splitI (9247/40960) fockLeaf395 fockLeaf396

private theorem fockNode397 : Covered ⟨(10975/512),(5499/256)⟩ ⟨(9/40),(4639/20480)⟩ := splitI (9247/40960) fockLeaf398 fockLeaf399

private theorem fockNode393 : Covered ⟨(1369/64),(5499/256)⟩ ⟨(9/40),(4639/20480)⟩ := splitX (10975/512) fockNode394 fockNode397

private theorem fockNode400 : Covered ⟨(1369/64),(5499/256)⟩ ⟨(4639/20480),(467/2048)⟩ := splitX (10975/512) fockLeaf401 fockLeaf402

private theorem fockNode392 : Covered ⟨(1369/64),(5499/256)⟩ ⟨(9/40),(467/2048)⟩ := splitI (4639/20480) fockNode393 fockNode400

private theorem fockNode405 : Covered ⟨(5499/256),(11021/512)⟩ ⟨(9/40),(4639/20480)⟩ := splitI (9247/40960) fockLeaf406 fockLeaf407

private theorem fockNode408 : Covered ⟨(11021/512),(2761/128)⟩ ⟨(9/40),(4639/20480)⟩ := splitI (9247/40960) fockLeaf409 fockLeaf410

private theorem fockNode404 : Covered ⟨(5499/256),(2761/128)⟩ ⟨(9/40),(4639/20480)⟩ := splitX (11021/512) fockNode405 fockNode408

private theorem fockNode411 : Covered ⟨(5499/256),(2761/128)⟩ ⟨(4639/20480),(467/2048)⟩ := splitX (11021/512) fockLeaf412 fockLeaf413

private theorem fockNode403 : Covered ⟨(5499/256),(2761/128)⟩ ⟨(9/40),(467/2048)⟩ := splitI (4639/20480) fockNode404 fockNode411

private theorem fockNode391 : Covered ⟨(1369/64),(2761/128)⟩ ⟨(9/40),(467/2048)⟩ := splitX (5499/256) fockNode392 fockNode403

private theorem fockNode416 : Covered ⟨(1369/64),(5499/256)⟩ ⟨(467/2048),(4701/20480)⟩ := splitX (10975/512) fockLeaf417 fockLeaf418

private theorem fockNode419 : Covered ⟨(1369/64),(5499/256)⟩ ⟨(4701/20480),(1183/5120)⟩ := splitX (10975/512) fockLeaf420 fockLeaf421

private theorem fockNode415 : Covered ⟨(1369/64),(5499/256)⟩ ⟨(467/2048),(1183/5120)⟩ := splitI (4701/20480) fockNode416 fockNode419

private theorem fockNode423 : Covered ⟨(5499/256),(2761/128)⟩ ⟨(467/2048),(4701/20480)⟩ := splitX (11021/512) fockLeaf424 fockLeaf425

private theorem fockNode426 : Covered ⟨(5499/256),(2761/128)⟩ ⟨(4701/20480),(1183/5120)⟩ := splitX (11021/512) fockLeaf427 fockLeaf428

private theorem fockNode422 : Covered ⟨(5499/256),(2761/128)⟩ ⟨(467/2048),(1183/5120)⟩ := splitI (4701/20480) fockNode423 fockNode426

private theorem fockNode414 : Covered ⟨(1369/64),(2761/128)⟩ ⟨(467/2048),(1183/5120)⟩ := splitX (5499/256) fockNode415 fockNode422

private theorem fockNode390 : Covered ⟨(1369/64),(2761/128)⟩ ⟨(9/40),(1183/5120)⟩ := splitI (467/2048) fockNode391 fockNode414

private theorem fockNode433 : Covered ⟨(2761/128),(11067/512)⟩ ⟨(9/40),(4639/20480)⟩ := splitI (9247/40960) fockLeaf434 fockLeaf435

private theorem fockNode436 : Covered ⟨(11067/512),(5545/256)⟩ ⟨(9/40),(4639/20480)⟩ := splitI (9247/40960) fockLeaf437 fockLeaf438

private theorem fockNode432 : Covered ⟨(2761/128),(5545/256)⟩ ⟨(9/40),(4639/20480)⟩ := splitX (11067/512) fockNode433 fockNode436

private theorem fockNode439 : Covered ⟨(2761/128),(5545/256)⟩ ⟨(4639/20480),(467/2048)⟩ := splitX (11067/512) fockLeaf440 fockLeaf441

private theorem fockNode431 : Covered ⟨(2761/128),(5545/256)⟩ ⟨(9/40),(467/2048)⟩ := splitI (4639/20480) fockNode432 fockNode439

private theorem fockNode444 : Covered ⟨(5545/256),(11113/512)⟩ ⟨(9/40),(4639/20480)⟩ := splitI (9247/40960) fockLeaf445 fockLeaf446

private theorem fockNode447 : Covered ⟨(11113/512),(87/4)⟩ ⟨(9/40),(4639/20480)⟩ := splitI (9247/40960) fockLeaf448 fockLeaf449

private theorem fockNode443 : Covered ⟨(5545/256),(87/4)⟩ ⟨(9/40),(4639/20480)⟩ := splitX (11113/512) fockNode444 fockNode447

private theorem fockNode450 : Covered ⟨(5545/256),(87/4)⟩ ⟨(4639/20480),(467/2048)⟩ := splitX (11113/512) fockLeaf451 fockLeaf452

private theorem fockNode442 : Covered ⟨(5545/256),(87/4)⟩ ⟨(9/40),(467/2048)⟩ := splitI (4639/20480) fockNode443 fockNode450

private theorem fockNode430 : Covered ⟨(2761/128),(87/4)⟩ ⟨(9/40),(467/2048)⟩ := splitX (5545/256) fockNode431 fockNode442

private theorem fockNode455 : Covered ⟨(2761/128),(5545/256)⟩ ⟨(467/2048),(4701/20480)⟩ := splitX (11067/512) fockLeaf456 fockLeaf457

private theorem fockNode458 : Covered ⟨(2761/128),(5545/256)⟩ ⟨(4701/20480),(1183/5120)⟩ := splitX (11067/512) fockLeaf459 fockLeaf460

private theorem fockNode454 : Covered ⟨(2761/128),(5545/256)⟩ ⟨(467/2048),(1183/5120)⟩ := splitI (4701/20480) fockNode455 fockNode458

private theorem fockNode462 : Covered ⟨(5545/256),(87/4)⟩ ⟨(467/2048),(4701/20480)⟩ := splitX (11113/512) fockLeaf463 fockLeaf464

private theorem fockNode465 : Covered ⟨(5545/256),(87/4)⟩ ⟨(4701/20480),(1183/5120)⟩ := splitX (11113/512) fockLeaf466 fockLeaf467

private theorem fockNode461 : Covered ⟨(5545/256),(87/4)⟩ ⟨(467/2048),(1183/5120)⟩ := splitI (4701/20480) fockNode462 fockNode465

private theorem fockNode453 : Covered ⟨(2761/128),(87/4)⟩ ⟨(467/2048),(1183/5120)⟩ := splitX (5545/256) fockNode454 fockNode461

private theorem fockNode429 : Covered ⟨(2761/128),(87/4)⟩ ⟨(9/40),(1183/5120)⟩ := splitI (467/2048) fockNode430 fockNode453

private theorem fockNode389 : Covered ⟨(1369/64),(87/4)⟩ ⟨(9/40),(1183/5120)⟩ := splitX (2761/128) fockNode390 fockNode429

private theorem fockNode471 : Covered ⟨(1369/64),(5499/256)⟩ ⟨(1183/5120),(2397/10240)⟩ := splitI (4763/20480) fockLeaf472 fockLeaf473

private theorem fockNode474 : Covered ⟨(5499/256),(2761/128)⟩ ⟨(1183/5120),(2397/10240)⟩ := splitI (4763/20480) fockLeaf475 fockLeaf476

private theorem fockNode470 : Covered ⟨(1369/64),(2761/128)⟩ ⟨(1183/5120),(2397/10240)⟩ := splitX (5499/256) fockNode471 fockNode474

private theorem fockNode478 : Covered ⟨(1369/64),(5499/256)⟩ ⟨(2397/10240),(607/2560)⟩ := splitI (965/4096) fockLeaf479 fockLeaf480

private theorem fockNode481 : Covered ⟨(5499/256),(2761/128)⟩ ⟨(2397/10240),(607/2560)⟩ := splitI (965/4096) fockLeaf482 fockLeaf483

private theorem fockNode477 : Covered ⟨(1369/64),(2761/128)⟩ ⟨(2397/10240),(607/2560)⟩ := splitX (5499/256) fockNode478 fockNode481

private theorem fockNode469 : Covered ⟨(1369/64),(2761/128)⟩ ⟨(1183/5120),(607/2560)⟩ := splitI (2397/10240) fockNode470 fockNode477

private theorem fockNode486 : Covered ⟨(2761/128),(5545/256)⟩ ⟨(1183/5120),(2397/10240)⟩ := splitI (4763/20480) fockLeaf487 fockLeaf488

private theorem fockNode489 : Covered ⟨(5545/256),(87/4)⟩ ⟨(1183/5120),(2397/10240)⟩ := splitI (4763/20480) fockLeaf490 fockLeaf491

private theorem fockNode485 : Covered ⟨(2761/128),(87/4)⟩ ⟨(1183/5120),(2397/10240)⟩ := splitX (5545/256) fockNode486 fockNode489

private theorem fockNode493 : Covered ⟨(2761/128),(5545/256)⟩ ⟨(2397/10240),(607/2560)⟩ := splitI (965/4096) fockLeaf494 fockLeaf495

private theorem fockNode496 : Covered ⟨(5545/256),(87/4)⟩ ⟨(2397/10240),(607/2560)⟩ := splitI (965/4096) fockLeaf497 fockLeaf498

private theorem fockNode492 : Covered ⟨(2761/128),(87/4)⟩ ⟨(2397/10240),(607/2560)⟩ := splitX (5545/256) fockNode493 fockNode496

private theorem fockNode484 : Covered ⟨(2761/128),(87/4)⟩ ⟨(1183/5120),(607/2560)⟩ := splitI (2397/10240) fockNode485 fockNode492

private theorem fockNode468 : Covered ⟨(1369/64),(87/4)⟩ ⟨(1183/5120),(607/2560)⟩ := splitX (2761/128) fockNode469 fockNode484

private theorem fockNode388 : Covered ⟨(1369/64),(87/4)⟩ ⟨(9/40),(607/2560)⟩ := splitI (1183/5120) fockNode389 fockNode468

private theorem fockNode504 : Covered ⟨(5499/256),(2761/128)⟩ ⟨(607/2560),(2459/10240)⟩ := splitI (4887/20480) fockLeaf505 fockLeaf506

private theorem fockNode502 : Covered ⟨(1369/64),(2761/128)⟩ ⟨(607/2560),(2459/10240)⟩ := splitX (5499/256) fockLeaf503 fockNode504

private theorem fockNode507 : Covered ⟨(1369/64),(2761/128)⟩ ⟨(2459/10240),(249/1024)⟩ := splitX (5499/256) fockLeaf508 fockLeaf509

private theorem fockNode501 : Covered ⟨(1369/64),(2761/128)⟩ ⟨(607/2560),(249/1024)⟩ := splitI (2459/10240) fockNode502 fockNode507

private theorem fockNode512 : Covered ⟨(2761/128),(5545/256)⟩ ⟨(607/2560),(2459/10240)⟩ := splitI (4887/20480) fockLeaf513 fockLeaf514

private theorem fockNode515 : Covered ⟨(5545/256),(87/4)⟩ ⟨(607/2560),(2459/10240)⟩ := splitI (4887/20480) fockLeaf516 fockLeaf517

private theorem fockNode511 : Covered ⟨(2761/128),(87/4)⟩ ⟨(607/2560),(2459/10240)⟩ := splitX (5545/256) fockNode512 fockNode515

private theorem fockNode518 : Covered ⟨(2761/128),(87/4)⟩ ⟨(2459/10240),(249/1024)⟩ := splitX (5545/256) fockLeaf519 fockLeaf520

private theorem fockNode510 : Covered ⟨(2761/128),(87/4)⟩ ⟨(607/2560),(249/1024)⟩ := splitI (2459/10240) fockNode511 fockNode518

private theorem fockNode500 : Covered ⟨(1369/64),(87/4)⟩ ⟨(607/2560),(249/1024)⟩ := splitX (2761/128) fockNode501 fockNode510

private theorem fockNode523 : Covered ⟨(1369/64),(2761/128)⟩ ⟨(249/1024),(2521/10240)⟩ := splitX (5499/256) fockLeaf524 fockLeaf525

private theorem fockNode526 : Covered ⟨(1369/64),(2761/128)⟩ ⟨(2521/10240),(319/1280)⟩ := splitX (5499/256) fockLeaf527 fockLeaf528

private theorem fockNode522 : Covered ⟨(1369/64),(2761/128)⟩ ⟨(249/1024),(319/1280)⟩ := splitI (2521/10240) fockNode523 fockNode526

private theorem fockNode530 : Covered ⟨(2761/128),(87/4)⟩ ⟨(249/1024),(2521/10240)⟩ := splitX (5545/256) fockLeaf531 fockLeaf532

private theorem fockNode533 : Covered ⟨(2761/128),(87/4)⟩ ⟨(2521/10240),(319/1280)⟩ := splitX (5545/256) fockLeaf534 fockLeaf535

private theorem fockNode529 : Covered ⟨(2761/128),(87/4)⟩ ⟨(249/1024),(319/1280)⟩ := splitI (2521/10240) fockNode530 fockNode533

private theorem fockNode521 : Covered ⟨(1369/64),(87/4)⟩ ⟨(249/1024),(319/1280)⟩ := splitX (2761/128) fockNode522 fockNode529

private theorem fockNode499 : Covered ⟨(1369/64),(87/4)⟩ ⟨(607/2560),(319/1280)⟩ := splitI (249/1024) fockNode500 fockNode521

private theorem fockNode387 : Covered ⟨(1369/64),(87/4)⟩ ⟨(9/40),(319/1280)⟩ := splitI (607/2560) fockNode388 fockNode499

private theorem fockNode263 : Covered ⟨(673/32),(87/4)⟩ ⟨(9/40),(319/1280)⟩ := splitX (1369/64) fockNode264 fockNode387

private theorem fockNode540 : Covered ⟨(673/32),(2715/128)⟩ ⟨(319/1280),(1307/5120)⟩ := splitX (5407/256) fockLeaf541 fockLeaf542

private theorem fockNode543 : Covered ⟨(673/32),(2715/128)⟩ ⟨(1307/5120),(669/2560)⟩ := splitX (5407/256) fockLeaf544 fockLeaf545

private theorem fockNode539 : Covered ⟨(673/32),(2715/128)⟩ ⟨(319/1280),(669/2560)⟩ := splitI (1307/5120) fockNode540 fockNode543

private theorem fockNode547 : Covered ⟨(2715/128),(1369/64)⟩ ⟨(319/1280),(1307/5120)⟩ := splitI (2583/10240) fockLeaf548 fockLeaf549

private theorem fockNode550 : Covered ⟨(2715/128),(1369/64)⟩ ⟨(1307/5120),(669/2560)⟩ := splitI (529/2048) fockLeaf551 fockLeaf552

private theorem fockNode546 : Covered ⟨(2715/128),(1369/64)⟩ ⟨(319/1280),(669/2560)⟩ := splitI (1307/5120) fockNode547 fockNode550

private theorem fockNode538 : Covered ⟨(673/32),(1369/64)⟩ ⟨(319/1280),(669/2560)⟩ := splitX (2715/128) fockNode539 fockNode546

private theorem fockNode554 : Covered ⟨(673/32),(2715/128)⟩ ⟨(669/2560),(35/128)⟩ := splitI (1369/5120) fockLeaf555 fockLeaf556

private theorem fockNode557 : Covered ⟨(2715/128),(1369/64)⟩ ⟨(669/2560),(35/128)⟩ := splitI (1369/5120) fockLeaf558 fockLeaf559

private theorem fockNode553 : Covered ⟨(673/32),(1369/64)⟩ ⟨(669/2560),(35/128)⟩ := splitX (2715/128) fockNode554 fockNode557

private theorem fockNode537 : Covered ⟨(673/32),(1369/64)⟩ ⟨(319/1280),(35/128)⟩ := splitI (669/2560) fockNode538 fockNode553

private theorem fockNode563 : Covered ⟨(1369/64),(2761/128)⟩ ⟨(319/1280),(1307/5120)⟩ := splitI (2583/10240) fockLeaf564 fockLeaf565

private theorem fockNode566 : Covered ⟨(2761/128),(87/4)⟩ ⟨(319/1280),(1307/5120)⟩ := splitI (2583/10240) fockLeaf567 fockLeaf568

private theorem fockNode562 : Covered ⟨(1369/64),(87/4)⟩ ⟨(319/1280),(1307/5120)⟩ := splitX (2761/128) fockNode563 fockNode566

private theorem fockNode570 : Covered ⟨(1369/64),(2761/128)⟩ ⟨(1307/5120),(669/2560)⟩ := splitI (529/2048) fockLeaf571 fockLeaf572

private theorem fockNode573 : Covered ⟨(2761/128),(87/4)⟩ ⟨(1307/5120),(669/2560)⟩ := splitI (529/2048) fockLeaf574 fockLeaf575

private theorem fockNode569 : Covered ⟨(1369/64),(87/4)⟩ ⟨(1307/5120),(669/2560)⟩ := splitX (2761/128) fockNode570 fockNode573

private theorem fockNode561 : Covered ⟨(1369/64),(87/4)⟩ ⟨(319/1280),(669/2560)⟩ := splitI (1307/5120) fockNode562 fockNode569

private theorem fockNode578 : Covered ⟨(1369/64),(2761/128)⟩ ⟨(669/2560),(1369/5120)⟩ := splitI (2707/10240) fockLeaf579 fockLeaf580

private theorem fockNode581 : Covered ⟨(2761/128),(87/4)⟩ ⟨(669/2560),(1369/5120)⟩ := splitI (2707/10240) fockLeaf582 fockLeaf583

private theorem fockNode577 : Covered ⟨(1369/64),(87/4)⟩ ⟨(669/2560),(1369/5120)⟩ := splitX (2761/128) fockNode578 fockNode581

private theorem fockNode584 : Covered ⟨(1369/64),(87/4)⟩ ⟨(1369/5120),(35/128)⟩ := splitX (2761/128) fockLeaf585 fockLeaf586

private theorem fockNode576 : Covered ⟨(1369/64),(87/4)⟩ ⟨(669/2560),(35/128)⟩ := splitI (1369/5120) fockNode577 fockNode584

private theorem fockNode560 : Covered ⟨(1369/64),(87/4)⟩ ⟨(319/1280),(35/128)⟩ := splitI (669/2560) fockNode561 fockNode576

private theorem fockNode536 : Covered ⟨(673/32),(87/4)⟩ ⟨(319/1280),(35/128)⟩ := splitX (1369/64) fockNode537 fockNode560

private theorem fockNode262 : Covered ⟨(673/32),(87/4)⟩ ⟨(9/40),(35/128)⟩ := splitI (319/1280) fockNode263 fockNode536

private theorem fockNode102 : Covered ⟨(325/16),(87/4)⟩ ⟨(9/40),(35/128)⟩ := splitX (673/32) fockNode103 fockNode262

private theorem fockNode591 : Covered ⟨(325/16),(1323/64)⟩ ⟨(35/128),(731/2560)⟩ := splitX (2623/128) fockLeaf592 fockLeaf593

private theorem fockNode594 : Covered ⟨(325/16),(1323/64)⟩ ⟨(731/2560),(381/1280)⟩ := splitX (2623/128) fockLeaf595 fockLeaf596

private theorem fockNode590 : Covered ⟨(325/16),(1323/64)⟩ ⟨(35/128),(381/1280)⟩ := splitI (731/2560) fockNode591 fockNode594

private theorem fockNode599 : Covered ⟨(1323/64),(2669/128)⟩ ⟨(35/128),(731/2560)⟩ := splitI (1431/5120) fockLeaf600 fockLeaf601

private theorem fockNode602 : Covered ⟨(2669/128),(673/32)⟩ ⟨(35/128),(731/2560)⟩ := splitI (1431/5120) fockLeaf603 fockLeaf604

private theorem fockNode598 : Covered ⟨(1323/64),(673/32)⟩ ⟨(35/128),(731/2560)⟩ := splitX (2669/128) fockNode599 fockNode602

private theorem fockNode605 : Covered ⟨(1323/64),(673/32)⟩ ⟨(731/2560),(381/1280)⟩ := splitX (2669/128) fockLeaf606 fockLeaf607

private theorem fockNode597 : Covered ⟨(1323/64),(673/32)⟩ ⟨(35/128),(381/1280)⟩ := splitI (731/2560) fockNode598 fockNode605

private theorem fockNode589 : Covered ⟨(325/16),(673/32)⟩ ⟨(35/128),(381/1280)⟩ := splitX (1323/64) fockNode590 fockNode597

private theorem fockNode609 : Covered ⟨(325/16),(1323/64)⟩ ⟨(381/1280),(103/320)⟩ := splitI (793/2560) fockLeaf610 fockLeaf611

private theorem fockNode613 : Covered ⟨(1323/64),(673/32)⟩ ⟨(381/1280),(793/2560)⟩ := splitX (2669/128) fockLeaf614 fockLeaf615

private theorem fockNode612 : Covered ⟨(1323/64),(673/32)⟩ ⟨(381/1280),(103/320)⟩ := splitI (793/2560) fockNode613 fockLeaf616

private theorem fockNode608 : Covered ⟨(325/16),(673/32)⟩ ⟨(381/1280),(103/320)⟩ := splitX (1323/64) fockNode609 fockNode612

private theorem fockNode588 : Covered ⟨(325/16),(673/32)⟩ ⟨(35/128),(103/320)⟩ := splitI (381/1280) fockNode589 fockNode608

private theorem fockNode621 : Covered ⟨(673/32),(2715/128)⟩ ⟨(35/128),(731/2560)⟩ := splitI (1431/5120) fockLeaf622 fockLeaf623

private theorem fockNode624 : Covered ⟨(2715/128),(1369/64)⟩ ⟨(35/128),(731/2560)⟩ := splitI (1431/5120) fockLeaf625 fockLeaf626

private theorem fockNode620 : Covered ⟨(673/32),(1369/64)⟩ ⟨(35/128),(731/2560)⟩ := splitX (2715/128) fockNode621 fockNode624

private theorem fockNode629 : Covered ⟨(2715/128),(1369/64)⟩ ⟨(731/2560),(381/1280)⟩ := splitI (1493/5120) fockLeaf630 fockLeaf631

private theorem fockNode627 : Covered ⟨(673/32),(1369/64)⟩ ⟨(731/2560),(381/1280)⟩ := splitX (2715/128) fockLeaf628 fockNode629

private theorem fockNode619 : Covered ⟨(673/32),(1369/64)⟩ ⟨(35/128),(381/1280)⟩ := splitI (731/2560) fockNode620 fockNode627

private theorem fockNode634 : Covered ⟨(1369/64),(87/4)⟩ ⟨(35/128),(1431/5120)⟩ := splitX (2761/128) fockLeaf635 fockLeaf636

private theorem fockNode637 : Covered ⟨(1369/64),(87/4)⟩ ⟨(1431/5120),(731/2560)⟩ := splitX (2761/128) fockLeaf638 fockLeaf639

private theorem fockNode633 : Covered ⟨(1369/64),(87/4)⟩ ⟨(35/128),(731/2560)⟩ := splitI (1431/5120) fockNode634 fockNode637

private theorem fockNode640 : Covered ⟨(1369/64),(87/4)⟩ ⟨(731/2560),(381/1280)⟩ := splitI (1493/5120) fockLeaf641 fockLeaf642

private theorem fockNode632 : Covered ⟨(1369/64),(87/4)⟩ ⟨(35/128),(381/1280)⟩ := splitI (731/2560) fockNode633 fockNode640

private theorem fockNode618 : Covered ⟨(673/32),(87/4)⟩ ⟨(35/128),(381/1280)⟩ := splitX (1369/64) fockNode619 fockNode632

private theorem fockNode645 : Covered ⟨(673/32),(1369/64)⟩ ⟨(381/1280),(793/2560)⟩ := splitX (2715/128) fockLeaf646 fockLeaf647

private theorem fockNode644 : Covered ⟨(673/32),(1369/64)⟩ ⟨(381/1280),(103/320)⟩ := splitI (793/2560) fockNode645 fockLeaf648

private theorem fockNode650 : Covered ⟨(1369/64),(87/4)⟩ ⟨(381/1280),(793/2560)⟩ := splitI (311/1024) fockLeaf651 fockLeaf652

private theorem fockNode649 : Covered ⟨(1369/64),(87/4)⟩ ⟨(381/1280),(103/320)⟩ := splitI (793/2560) fockNode650 fockLeaf653

private theorem fockNode643 : Covered ⟨(673/32),(87/4)⟩ ⟨(381/1280),(103/320)⟩ := splitX (1369/64) fockNode644 fockNode649

private theorem fockNode617 : Covered ⟨(673/32),(87/4)⟩ ⟨(35/128),(103/320)⟩ := splitI (381/1280) fockNode618 fockNode643

private theorem fockNode587 : Covered ⟨(325/16),(87/4)⟩ ⟨(35/128),(103/320)⟩ := splitX (673/32) fockNode588 fockNode617

private theorem fockNode101 : Covered ⟨(325/16),(87/4)⟩ ⟨(9/40),(103/320)⟩ := splitI (35/128) fockNode102 fockNode587

private theorem fockNode27 : Covered ⟨(151/8),(87/4)⟩ ⟨(9/40),(103/320)⟩ := splitX (325/16) fockNode28 fockNode101

private theorem fockNode657 : Covered ⟨(151/8),(627/32)⟩ ⟨(103/320),(237/640)⟩ := splitI (443/1280) fockLeaf658 fockLeaf659

private theorem fockNode661 : Covered ⟨(627/32),(325/16)⟩ ⟨(103/320),(443/1280)⟩ := splitX (1277/64) fockLeaf662 fockLeaf663

private theorem fockNode660 : Covered ⟨(627/32),(325/16)⟩ ⟨(103/320),(237/640)⟩ := splitI (443/1280) fockNode661 fockLeaf664

private theorem fockNode656 : Covered ⟨(151/8),(325/16)⟩ ⟨(103/320),(237/640)⟩ := splitX (627/32) fockNode657 fockNode660

private theorem fockNode667 : Covered ⟨(627/32),(325/16)⟩ ⟨(237/640),(67/160)⟩ := splitI (101/256) fockLeaf668 fockLeaf669

private theorem fockNode665 : Covered ⟨(151/8),(325/16)⟩ ⟨(237/640),(67/160)⟩ := splitX (627/32) fockLeaf666 fockNode667

private theorem fockNode655 : Covered ⟨(151/8),(325/16)⟩ ⟨(103/320),(67/160)⟩ := splitI (237/640) fockNode656 fockNode665

private theorem fockNode675 : Covered ⟨(1323/64),(673/32)⟩ ⟨(103/320),(443/1280)⟩ := splitI (171/512) fockLeaf676 fockLeaf677

private theorem fockNode673 : Covered ⟨(325/16),(673/32)⟩ ⟨(103/320),(443/1280)⟩ := splitX (1323/64) fockLeaf674 fockNode675

private theorem fockNode678 : Covered ⟨(325/16),(673/32)⟩ ⟨(443/1280),(237/640)⟩ := splitX (1323/64) fockLeaf679 fockLeaf680

private theorem fockNode672 : Covered ⟨(325/16),(673/32)⟩ ⟨(103/320),(237/640)⟩ := splitI (443/1280) fockNode673 fockNode678

private theorem fockNode683 : Covered ⟨(673/32),(1369/64)⟩ ⟨(103/320),(443/1280)⟩ := splitI (171/512) fockLeaf684 fockLeaf685

private theorem fockNode686 : Covered ⟨(1369/64),(87/4)⟩ ⟨(103/320),(443/1280)⟩ := splitI (171/512) fockLeaf687 fockLeaf688

private theorem fockNode682 : Covered ⟨(673/32),(87/4)⟩ ⟨(103/320),(443/1280)⟩ := splitX (1369/64) fockNode683 fockNode686

private theorem fockNode691 : Covered ⟨(1369/64),(87/4)⟩ ⟨(443/1280),(237/640)⟩ := splitI (917/2560) fockLeaf692 fockLeaf693

private theorem fockNode689 : Covered ⟨(673/32),(87/4)⟩ ⟨(443/1280),(237/640)⟩ := splitX (1369/64) fockLeaf690 fockNode691

private theorem fockNode681 : Covered ⟨(673/32),(87/4)⟩ ⟨(103/320),(237/640)⟩ := splitI (443/1280) fockNode682 fockNode689

private theorem fockNode671 : Covered ⟨(325/16),(87/4)⟩ ⟨(103/320),(237/640)⟩ := splitX (673/32) fockNode672 fockNode681

private theorem fockNode695 : Covered ⟨(325/16),(673/32)⟩ ⟨(237/640),(67/160)⟩ := splitI (101/256) fockLeaf696 fockLeaf697

private theorem fockNode699 : Covered ⟨(673/32),(87/4)⟩ ⟨(237/640),(101/256)⟩ := splitX (1369/64) fockLeaf700 fockLeaf701

private theorem fockNode698 : Covered ⟨(673/32),(87/4)⟩ ⟨(237/640),(67/160)⟩ := splitI (101/256) fockNode699 fockLeaf702

private theorem fockNode694 : Covered ⟨(325/16),(87/4)⟩ ⟨(237/640),(67/160)⟩ := splitX (673/32) fockNode695 fockNode698

private theorem fockNode670 : Covered ⟨(325/16),(87/4)⟩ ⟨(103/320),(67/160)⟩ := splitI (237/640) fockNode671 fockNode694

private theorem fockNode654 : Covered ⟨(151/8),(87/4)⟩ ⟨(103/320),(67/160)⟩ := splitX (325/16) fockNode655 fockNode670

private theorem fockNode26 : Covered ⟨(151/8),(87/4)⟩ ⟨(9/40),(67/160)⟩ := splitI (103/320) fockNode27 fockNode654

private theorem fockNode8 : Covered ⟨16,(87/4)⟩ ⟨(9/40),(67/160)⟩ := splitX (151/8) fockNode9 fockNode26

private theorem fockNode705 : Covered ⟨16,(151/8)⟩ ⟨(67/160),(33/64)⟩ := splitX (279/16) fockLeaf706 fockLeaf707

private theorem fockNode708 : Covered ⟨16,(151/8)⟩ ⟨(33/64),(49/80)⟩ := splitX (279/16) fockLeaf709 fockLeaf710

private theorem fockNode704 : Covered ⟨16,(151/8)⟩ ⟨(67/160),(49/80)⟩ := splitI (33/64) fockNode705 fockNode708

private theorem fockNode714 : Covered ⟨(151/8),(325/16)⟩ ⟨(67/160),(299/640)⟩ := splitX (627/32) fockLeaf715 fockLeaf716

private theorem fockNode713 : Covered ⟨(151/8),(325/16)⟩ ⟨(67/160),(33/64)⟩ := splitI (299/640) fockNode714 fockLeaf717

private theorem fockNode720 : Covered ⟨(325/16),(673/32)⟩ ⟨(67/160),(299/640)⟩ := splitI (567/1280) fockLeaf721 fockLeaf722

private theorem fockNode723 : Covered ⟨(673/32),(87/4)⟩ ⟨(67/160),(299/640)⟩ := splitI (567/1280) fockLeaf724 fockLeaf725

private theorem fockNode719 : Covered ⟨(325/16),(87/4)⟩ ⟨(67/160),(299/640)⟩ := splitX (673/32) fockNode720 fockNode723

private theorem fockNode728 : Covered ⟨(673/32),(87/4)⟩ ⟨(299/640),(33/64)⟩ := splitI (629/1280) fockLeaf729 fockLeaf730

private theorem fockNode726 : Covered ⟨(325/16),(87/4)⟩ ⟨(299/640),(33/64)⟩ := splitX (673/32) fockLeaf727 fockNode728

private theorem fockNode718 : Covered ⟨(325/16),(87/4)⟩ ⟨(67/160),(33/64)⟩ := splitI (299/640) fockNode719 fockNode726

private theorem fockNode712 : Covered ⟨(151/8),(87/4)⟩ ⟨(67/160),(33/64)⟩ := splitX (325/16) fockNode713 fockNode718

private theorem fockNode732 : Covered ⟨(151/8),(325/16)⟩ ⟨(33/64),(49/80)⟩ := splitI (361/640) fockLeaf733 fockLeaf734

private theorem fockNode736 : Covered ⟨(325/16),(87/4)⟩ ⟨(33/64),(361/640)⟩ := splitX (673/32) fockLeaf737 fockLeaf738

private theorem fockNode735 : Covered ⟨(325/16),(87/4)⟩ ⟨(33/64),(49/80)⟩ := splitI (361/640) fockNode736 fockLeaf739

private theorem fockNode731 : Covered ⟨(151/8),(87/4)⟩ ⟨(33/64),(49/80)⟩ := splitX (325/16) fockNode732 fockNode735

private theorem fockNode711 : Covered ⟨(151/8),(87/4)⟩ ⟨(67/160),(49/80)⟩ := splitI (33/64) fockNode712 fockNode731

private theorem fockNode703 : Covered ⟨16,(87/4)⟩ ⟨(67/160),(49/80)⟩ := splitX (151/8) fockNode704 fockNode711

private theorem fockNode7 : Covered ⟨16,(87/4)⟩ ⟨(9/40),(49/80)⟩ := splitI (67/160) fockNode8 fockNode703

private theorem fockNode755 : Covered ⟨(87/4),(11159/512)⟩ ⟨(9/40),(4639/20480)⟩ := splitI (9247/40960) fockLeaf756 fockLeaf757

private theorem fockNode758 : Covered ⟨(11159/512),(5591/256)⟩ ⟨(9/40),(4639/20480)⟩ := splitI (9247/40960) fockLeaf759 fockLeaf760

private theorem fockNode754 : Covered ⟨(87/4),(5591/256)⟩ ⟨(9/40),(4639/20480)⟩ := splitX (11159/512) fockNode755 fockNode758

private theorem fockNode761 : Covered ⟨(87/4),(5591/256)⟩ ⟨(4639/20480),(467/2048)⟩ := splitX (11159/512) fockLeaf762 fockLeaf763

private theorem fockNode753 : Covered ⟨(87/4),(5591/256)⟩ ⟨(9/40),(467/2048)⟩ := splitI (4639/20480) fockNode754 fockNode761

private theorem fockNode765 : Covered ⟨(5591/256),(2807/128)⟩ ⟨(9/40),(4639/20480)⟩ := splitX (11205/512) fockLeaf766 fockLeaf767

private theorem fockNode768 : Covered ⟨(5591/256),(2807/128)⟩ ⟨(4639/20480),(467/2048)⟩ := splitX (11205/512) fockLeaf769 fockLeaf770

private theorem fockNode764 : Covered ⟨(5591/256),(2807/128)⟩ ⟨(9/40),(467/2048)⟩ := splitI (4639/20480) fockNode765 fockNode768

private theorem fockNode752 : Covered ⟨(87/4),(2807/128)⟩ ⟨(9/40),(467/2048)⟩ := splitX (5591/256) fockNode753 fockNode764

private theorem fockNode773 : Covered ⟨(87/4),(5591/256)⟩ ⟨(467/2048),(4701/20480)⟩ := splitX (11159/512) fockLeaf774 fockLeaf775

private theorem fockNode776 : Covered ⟨(87/4),(5591/256)⟩ ⟨(4701/20480),(1183/5120)⟩ := splitX (11159/512) fockLeaf777 fockLeaf778

private theorem fockNode772 : Covered ⟨(87/4),(5591/256)⟩ ⟨(467/2048),(1183/5120)⟩ := splitI (4701/20480) fockNode773 fockNode776

private theorem fockNode780 : Covered ⟨(5591/256),(2807/128)⟩ ⟨(467/2048),(4701/20480)⟩ := splitX (11205/512) fockLeaf781 fockLeaf782

private theorem fockNode783 : Covered ⟨(5591/256),(2807/128)⟩ ⟨(4701/20480),(1183/5120)⟩ := splitX (11205/512) fockLeaf784 fockLeaf785

private theorem fockNode779 : Covered ⟨(5591/256),(2807/128)⟩ ⟨(467/2048),(1183/5120)⟩ := splitI (4701/20480) fockNode780 fockNode783

private theorem fockNode771 : Covered ⟨(87/4),(2807/128)⟩ ⟨(467/2048),(1183/5120)⟩ := splitX (5591/256) fockNode772 fockNode779

private theorem fockNode751 : Covered ⟨(87/4),(2807/128)⟩ ⟨(9/40),(1183/5120)⟩ := splitI (467/2048) fockNode752 fockNode771

private theorem fockNode789 : Covered ⟨(2807/128),(5637/256)⟩ ⟨(9/40),(4639/20480)⟩ := splitX (11251/512) fockLeaf790 fockLeaf791

private theorem fockNode792 : Covered ⟨(2807/128),(5637/256)⟩ ⟨(4639/20480),(467/2048)⟩ := splitX (11251/512) fockLeaf793 fockLeaf794

private theorem fockNode788 : Covered ⟨(2807/128),(5637/256)⟩ ⟨(9/40),(467/2048)⟩ := splitI (4639/20480) fockNode789 fockNode792

private theorem fockNode796 : Covered ⟨(5637/256),(1415/64)⟩ ⟨(9/40),(4639/20480)⟩ := splitX (11297/512) fockLeaf797 fockLeaf798

private theorem fockNode799 : Covered ⟨(5637/256),(1415/64)⟩ ⟨(4639/20480),(467/2048)⟩ := splitX (11297/512) fockLeaf800 fockLeaf801

private theorem fockNode795 : Covered ⟨(5637/256),(1415/64)⟩ ⟨(9/40),(467/2048)⟩ := splitI (4639/20480) fockNode796 fockNode799

private theorem fockNode787 : Covered ⟨(2807/128),(1415/64)⟩ ⟨(9/40),(467/2048)⟩ := splitX (5637/256) fockNode788 fockNode795

private theorem fockNode804 : Covered ⟨(2807/128),(5637/256)⟩ ⟨(467/2048),(4701/20480)⟩ := splitX (11251/512) fockLeaf805 fockLeaf806

private theorem fockNode803 : Covered ⟨(2807/128),(5637/256)⟩ ⟨(467/2048),(1183/5120)⟩ := splitI (4701/20480) fockNode804 fockLeaf807

private theorem fockNode809 : Covered ⟨(5637/256),(1415/64)⟩ ⟨(467/2048),(4701/20480)⟩ := splitX (11297/512) fockLeaf810 fockLeaf811

private theorem fockNode808 : Covered ⟨(5637/256),(1415/64)⟩ ⟨(467/2048),(1183/5120)⟩ := splitI (4701/20480) fockNode809 fockLeaf812

private theorem fockNode802 : Covered ⟨(2807/128),(1415/64)⟩ ⟨(467/2048),(1183/5120)⟩ := splitX (5637/256) fockNode803 fockNode808

private theorem fockNode786 : Covered ⟨(2807/128),(1415/64)⟩ ⟨(9/40),(1183/5120)⟩ := splitI (467/2048) fockNode787 fockNode802

private theorem fockNode750 : Covered ⟨(87/4),(1415/64)⟩ ⟨(9/40),(1183/5120)⟩ := splitX (2807/128) fockNode751 fockNode786

private theorem fockNode816 : Covered ⟨(87/4),(5591/256)⟩ ⟨(1183/5120),(2397/10240)⟩ := splitI (4763/20480) fockLeaf817 fockLeaf818

private theorem fockNode819 : Covered ⟨(5591/256),(2807/128)⟩ ⟨(1183/5120),(2397/10240)⟩ := splitI (4763/20480) fockLeaf820 fockLeaf821

private theorem fockNode815 : Covered ⟨(87/4),(2807/128)⟩ ⟨(1183/5120),(2397/10240)⟩ := splitX (5591/256) fockNode816 fockNode819

private theorem fockNode823 : Covered ⟨(87/4),(5591/256)⟩ ⟨(2397/10240),(607/2560)⟩ := splitI (965/4096) fockLeaf824 fockLeaf825

private theorem fockNode826 : Covered ⟨(5591/256),(2807/128)⟩ ⟨(2397/10240),(607/2560)⟩ := splitI (965/4096) fockLeaf827 fockLeaf828

private theorem fockNode822 : Covered ⟨(87/4),(2807/128)⟩ ⟨(2397/10240),(607/2560)⟩ := splitX (5591/256) fockNode823 fockNode826

private theorem fockNode814 : Covered ⟨(87/4),(2807/128)⟩ ⟨(1183/5120),(607/2560)⟩ := splitI (2397/10240) fockNode815 fockNode822

private theorem fockNode831 : Covered ⟨(2807/128),(5637/256)⟩ ⟨(1183/5120),(2397/10240)⟩ := splitI (4763/20480) fockLeaf832 fockLeaf833

private theorem fockNode834 : Covered ⟨(5637/256),(1415/64)⟩ ⟨(1183/5120),(2397/10240)⟩ := splitI (4763/20480) fockLeaf835 fockLeaf836

private theorem fockNode830 : Covered ⟨(2807/128),(1415/64)⟩ ⟨(1183/5120),(2397/10240)⟩ := splitX (5637/256) fockNode831 fockNode834

private theorem fockNode838 : Covered ⟨(2807/128),(5637/256)⟩ ⟨(2397/10240),(607/2560)⟩ := splitI (965/4096) fockLeaf839 fockLeaf840

private theorem fockNode841 : Covered ⟨(5637/256),(1415/64)⟩ ⟨(2397/10240),(607/2560)⟩ := splitI (965/4096) fockLeaf842 fockLeaf843

private theorem fockNode837 : Covered ⟨(2807/128),(1415/64)⟩ ⟨(2397/10240),(607/2560)⟩ := splitX (5637/256) fockNode838 fockNode841

private theorem fockNode829 : Covered ⟨(2807/128),(1415/64)⟩ ⟨(1183/5120),(607/2560)⟩ := splitI (2397/10240) fockNode830 fockNode837

private theorem fockNode813 : Covered ⟨(87/4),(1415/64)⟩ ⟨(1183/5120),(607/2560)⟩ := splitX (2807/128) fockNode814 fockNode829

private theorem fockNode749 : Covered ⟨(87/4),(1415/64)⟩ ⟨(9/40),(607/2560)⟩ := splitI (1183/5120) fockNode750 fockNode813

private theorem fockNode849 : Covered ⟨(1415/64),(5683/256)⟩ ⟨(9/40),(4639/20480)⟩ := splitX (11343/512) fockLeaf850 fockLeaf851

private theorem fockNode852 : Covered ⟨(1415/64),(5683/256)⟩ ⟨(4639/20480),(467/2048)⟩ := splitX (11343/512) fockLeaf853 fockLeaf854

private theorem fockNode848 : Covered ⟨(1415/64),(5683/256)⟩ ⟨(9/40),(467/2048)⟩ := splitI (4639/20480) fockNode849 fockNode852

private theorem fockNode856 : Covered ⟨(5683/256),(2853/128)⟩ ⟨(9/40),(4639/20480)⟩ := splitX (11389/512) fockLeaf857 fockLeaf858

private theorem fockNode855 : Covered ⟨(5683/256),(2853/128)⟩ ⟨(9/40),(467/2048)⟩ := splitI (4639/20480) fockNode856 fockLeaf859

private theorem fockNode847 : Covered ⟨(1415/64),(2853/128)⟩ ⟨(9/40),(467/2048)⟩ := splitX (5683/256) fockNode848 fockNode855

private theorem fockNode861 : Covered ⟨(1415/64),(5683/256)⟩ ⟨(467/2048),(1183/5120)⟩ := splitI (4701/20480) fockLeaf862 fockLeaf863

private theorem fockNode864 : Covered ⟨(5683/256),(2853/128)⟩ ⟨(467/2048),(1183/5120)⟩ := splitI (4701/20480) fockLeaf865 fockLeaf866

private theorem fockNode860 : Covered ⟨(1415/64),(2853/128)⟩ ⟨(467/2048),(1183/5120)⟩ := splitX (5683/256) fockNode861 fockNode864

private theorem fockNode846 : Covered ⟨(1415/64),(2853/128)⟩ ⟨(9/40),(1183/5120)⟩ := splitI (467/2048) fockNode847 fockNode860

private theorem fockNode869 : Covered ⟨(2853/128),(5729/256)⟩ ⟨(9/40),(467/2048)⟩ := splitI (4639/20480) fockLeaf870 fockLeaf871

private theorem fockNode872 : Covered ⟨(5729/256),(719/32)⟩ ⟨(9/40),(467/2048)⟩ := splitI (4639/20480) fockLeaf873 fockLeaf874

private theorem fockNode868 : Covered ⟨(2853/128),(719/32)⟩ ⟨(9/40),(467/2048)⟩ := splitX (5729/256) fockNode869 fockNode872

private theorem fockNode876 : Covered ⟨(2853/128),(5729/256)⟩ ⟨(467/2048),(1183/5120)⟩ := splitI (4701/20480) fockLeaf877 fockLeaf878

private theorem fockNode879 : Covered ⟨(5729/256),(719/32)⟩ ⟨(467/2048),(1183/5120)⟩ := splitI (4701/20480) fockLeaf880 fockLeaf881

private theorem fockNode875 : Covered ⟨(2853/128),(719/32)⟩ ⟨(467/2048),(1183/5120)⟩ := splitX (5729/256) fockNode876 fockNode879

private theorem fockNode867 : Covered ⟨(2853/128),(719/32)⟩ ⟨(9/40),(1183/5120)⟩ := splitI (467/2048) fockNode868 fockNode875

private theorem fockNode845 : Covered ⟨(1415/64),(719/32)⟩ ⟨(9/40),(1183/5120)⟩ := splitX (2853/128) fockNode846 fockNode867

private theorem fockNode885 : Covered ⟨(1415/64),(5683/256)⟩ ⟨(1183/5120),(2397/10240)⟩ := splitI (4763/20480) fockLeaf886 fockLeaf887

private theorem fockNode888 : Covered ⟨(5683/256),(2853/128)⟩ ⟨(1183/5120),(2397/10240)⟩ := splitI (4763/20480) fockLeaf889 fockLeaf890

private theorem fockNode884 : Covered ⟨(1415/64),(2853/128)⟩ ⟨(1183/5120),(2397/10240)⟩ := splitX (5683/256) fockNode885 fockNode888

private theorem fockNode892 : Covered ⟨(1415/64),(5683/256)⟩ ⟨(2397/10240),(607/2560)⟩ := splitI (965/4096) fockLeaf893 fockLeaf894

private theorem fockNode891 : Covered ⟨(1415/64),(2853/128)⟩ ⟨(2397/10240),(607/2560)⟩ := splitX (5683/256) fockNode892 fockLeaf895

private theorem fockNode883 : Covered ⟨(1415/64),(2853/128)⟩ ⟨(1183/5120),(607/2560)⟩ := splitI (2397/10240) fockNode884 fockNode891

private theorem fockNode897 : Covered ⟨(2853/128),(719/32)⟩ ⟨(1183/5120),(2397/10240)⟩ := splitX (5729/256) fockLeaf898 fockLeaf899

private theorem fockNode900 : Covered ⟨(2853/128),(719/32)⟩ ⟨(2397/10240),(607/2560)⟩ := splitX (5729/256) fockLeaf901 fockLeaf902

private theorem fockNode896 : Covered ⟨(2853/128),(719/32)⟩ ⟨(1183/5120),(607/2560)⟩ := splitI (2397/10240) fockNode897 fockNode900

private theorem fockNode882 : Covered ⟨(1415/64),(719/32)⟩ ⟨(1183/5120),(607/2560)⟩ := splitX (2853/128) fockNode883 fockNode896

private theorem fockNode844 : Covered ⟨(1415/64),(719/32)⟩ ⟨(9/40),(607/2560)⟩ := splitI (1183/5120) fockNode845 fockNode882

private theorem fockNode748 : Covered ⟨(87/4),(719/32)⟩ ⟨(9/40),(607/2560)⟩ := splitX (1415/64) fockNode749 fockNode844

private theorem fockNode908 : Covered ⟨(87/4),(5591/256)⟩ ⟨(607/2560),(2459/10240)⟩ := splitI (4887/20480) fockLeaf909 fockLeaf910

private theorem fockNode907 : Covered ⟨(87/4),(2807/128)⟩ ⟨(607/2560),(2459/10240)⟩ := splitX (5591/256) fockNode908 fockLeaf911

private theorem fockNode912 : Covered ⟨(87/4),(2807/128)⟩ ⟨(2459/10240),(249/1024)⟩ := splitX (5591/256) fockLeaf913 fockLeaf914

private theorem fockNode906 : Covered ⟨(87/4),(2807/128)⟩ ⟨(607/2560),(249/1024)⟩ := splitI (2459/10240) fockNode907 fockNode912

private theorem fockNode916 : Covered ⟨(2807/128),(1415/64)⟩ ⟨(607/2560),(2459/10240)⟩ := splitX (5637/256) fockLeaf917 fockLeaf918

private theorem fockNode919 : Covered ⟨(2807/128),(1415/64)⟩ ⟨(2459/10240),(249/1024)⟩ := splitX (5637/256) fockLeaf920 fockLeaf921

private theorem fockNode915 : Covered ⟨(2807/128),(1415/64)⟩ ⟨(607/2560),(249/1024)⟩ := splitI (2459/10240) fockNode916 fockNode919

private theorem fockNode905 : Covered ⟨(87/4),(1415/64)⟩ ⟨(607/2560),(249/1024)⟩ := splitX (2807/128) fockNode906 fockNode915

private theorem fockNode924 : Covered ⟨(87/4),(2807/128)⟩ ⟨(249/1024),(2521/10240)⟩ := splitX (5591/256) fockLeaf925 fockLeaf926

private theorem fockNode927 : Covered ⟨(87/4),(2807/128)⟩ ⟨(2521/10240),(319/1280)⟩ := splitX (5591/256) fockLeaf928 fockLeaf929

private theorem fockNode923 : Covered ⟨(87/4),(2807/128)⟩ ⟨(249/1024),(319/1280)⟩ := splitI (2521/10240) fockNode924 fockNode927

private theorem fockNode931 : Covered ⟨(2807/128),(1415/64)⟩ ⟨(249/1024),(2521/10240)⟩ := splitX (5637/256) fockLeaf932 fockLeaf933

private theorem fockNode934 : Covered ⟨(2807/128),(1415/64)⟩ ⟨(2521/10240),(319/1280)⟩ := splitX (5637/256) fockLeaf935 fockLeaf936

private theorem fockNode930 : Covered ⟨(2807/128),(1415/64)⟩ ⟨(249/1024),(319/1280)⟩ := splitI (2521/10240) fockNode931 fockNode934

private theorem fockNode922 : Covered ⟨(87/4),(1415/64)⟩ ⟨(249/1024),(319/1280)⟩ := splitX (2807/128) fockNode923 fockNode930

private theorem fockNode904 : Covered ⟨(87/4),(1415/64)⟩ ⟨(607/2560),(319/1280)⟩ := splitI (249/1024) fockNode905 fockNode922

private theorem fockNode940 : Covered ⟨(1415/64),(2853/128)⟩ ⟨(607/2560),(2459/10240)⟩ := splitX (5683/256) fockLeaf941 fockLeaf942

private theorem fockNode943 : Covered ⟨(1415/64),(2853/128)⟩ ⟨(2459/10240),(249/1024)⟩ := splitX (5683/256) fockLeaf944 fockLeaf945

private theorem fockNode939 : Covered ⟨(1415/64),(2853/128)⟩ ⟨(607/2560),(249/1024)⟩ := splitI (2459/10240) fockNode940 fockNode943

private theorem fockNode947 : Covered ⟨(2853/128),(719/32)⟩ ⟨(607/2560),(2459/10240)⟩ := splitX (5729/256) fockLeaf948 fockLeaf949

private theorem fockNode946 : Covered ⟨(2853/128),(719/32)⟩ ⟨(607/2560),(249/1024)⟩ := splitI (2459/10240) fockNode947 fockLeaf950

private theorem fockNode938 : Covered ⟨(1415/64),(719/32)⟩ ⟨(607/2560),(249/1024)⟩ := splitX (2853/128) fockNode939 fockNode946

private theorem fockNode953 : Covered ⟨(1415/64),(2853/128)⟩ ⟨(249/1024),(2521/10240)⟩ := splitX (5683/256) fockLeaf954 fockLeaf955

private theorem fockNode952 : Covered ⟨(1415/64),(2853/128)⟩ ⟨(249/1024),(319/1280)⟩ := splitI (2521/10240) fockNode953 fockLeaf956

private theorem fockNode957 : Covered ⟨(2853/128),(719/32)⟩ ⟨(249/1024),(319/1280)⟩ := splitI (2521/10240) fockLeaf958 fockLeaf959

private theorem fockNode951 : Covered ⟨(1415/64),(719/32)⟩ ⟨(249/1024),(319/1280)⟩ := splitX (2853/128) fockNode952 fockNode957

private theorem fockNode937 : Covered ⟨(1415/64),(719/32)⟩ ⟨(607/2560),(319/1280)⟩ := splitI (249/1024) fockNode938 fockNode951

private theorem fockNode903 : Covered ⟨(87/4),(719/32)⟩ ⟨(607/2560),(319/1280)⟩ := splitX (1415/64) fockNode904 fockNode937

private theorem fockNode747 : Covered ⟨(87/4),(719/32)⟩ ⟨(9/40),(319/1280)⟩ := splitI (607/2560) fockNode748 fockNode903

private theorem fockNode966 : Covered ⟨(719/32),(5775/256)⟩ ⟨(9/40),(467/2048)⟩ := splitI (4639/20480) fockLeaf967 fockLeaf968

private theorem fockNode965 : Covered ⟨(719/32),(2899/128)⟩ ⟨(9/40),(467/2048)⟩ := splitX (5775/256) fockNode966 fockLeaf969

private theorem fockNode970 : Covered ⟨(719/32),(2899/128)⟩ ⟨(467/2048),(1183/5120)⟩ := splitX (5775/256) fockLeaf971 fockLeaf972

private theorem fockNode964 : Covered ⟨(719/32),(2899/128)⟩ ⟨(9/40),(1183/5120)⟩ := splitI (467/2048) fockNode965 fockNode970

private theorem fockNode974 : Covered ⟨(2899/128),(1461/64)⟩ ⟨(9/40),(467/2048)⟩ := splitX (5821/256) fockLeaf975 fockLeaf976

private theorem fockNode977 : Covered ⟨(2899/128),(1461/64)⟩ ⟨(467/2048),(1183/5120)⟩ := splitX (5821/256) fockLeaf978 fockLeaf979

private theorem fockNode973 : Covered ⟨(2899/128),(1461/64)⟩ ⟨(9/40),(1183/5120)⟩ := splitI (467/2048) fockNode974 fockNode977

private theorem fockNode963 : Covered ⟨(719/32),(1461/64)⟩ ⟨(9/40),(1183/5120)⟩ := splitX (2899/128) fockNode964 fockNode973

private theorem fockNode982 : Covered ⟨(719/32),(2899/128)⟩ ⟨(1183/5120),(2397/10240)⟩ := splitX (5775/256) fockLeaf983 fockLeaf984

private theorem fockNode985 : Covered ⟨(719/32),(2899/128)⟩ ⟨(2397/10240),(607/2560)⟩ := splitX (5775/256) fockLeaf986 fockLeaf987

private theorem fockNode981 : Covered ⟨(719/32),(2899/128)⟩ ⟨(1183/5120),(607/2560)⟩ := splitI (2397/10240) fockNode982 fockNode985

private theorem fockNode988 : Covered ⟨(2899/128),(1461/64)⟩ ⟨(1183/5120),(607/2560)⟩ := splitI (2397/10240) fockLeaf989 fockLeaf990

private theorem fockNode980 : Covered ⟨(719/32),(1461/64)⟩ ⟨(1183/5120),(607/2560)⟩ := splitX (2899/128) fockNode981 fockNode988

private theorem fockNode962 : Covered ⟨(719/32),(1461/64)⟩ ⟨(9/40),(607/2560)⟩ := splitI (1183/5120) fockNode963 fockNode980

private theorem fockNode993 : Covered ⟨(1461/64),(2945/128)⟩ ⟨(9/40),(1183/5120)⟩ := splitI (467/2048) fockLeaf994 fockLeaf995

private theorem fockNode996 : Covered ⟨(2945/128),(371/16)⟩ ⟨(9/40),(1183/5120)⟩ := splitI (467/2048) fockLeaf997 fockLeaf998

private theorem fockNode992 : Covered ⟨(1461/64),(371/16)⟩ ⟨(9/40),(1183/5120)⟩ := splitX (2945/128) fockNode993 fockNode996

private theorem fockNode1000 : Covered ⟨(1461/64),(2945/128)⟩ ⟨(1183/5120),(607/2560)⟩ := splitI (2397/10240) fockLeaf1001 fockLeaf1002

private theorem fockNode1003 : Covered ⟨(2945/128),(371/16)⟩ ⟨(1183/5120),(607/2560)⟩ := splitI (2397/10240) fockLeaf1004 fockLeaf1005

private theorem fockNode999 : Covered ⟨(1461/64),(371/16)⟩ ⟨(1183/5120),(607/2560)⟩ := splitX (2945/128) fockNode1000 fockNode1003

private theorem fockNode991 : Covered ⟨(1461/64),(371/16)⟩ ⟨(9/40),(607/2560)⟩ := splitI (1183/5120) fockNode992 fockNode999

private theorem fockNode961 : Covered ⟨(719/32),(371/16)⟩ ⟨(9/40),(607/2560)⟩ := splitX (1461/64) fockNode962 fockNode991

private theorem fockNode1009 : Covered ⟨(719/32),(2899/128)⟩ ⟨(607/2560),(249/1024)⟩ := splitI (2459/10240) fockLeaf1010 fockLeaf1011

private theorem fockNode1012 : Covered ⟨(2899/128),(1461/64)⟩ ⟨(607/2560),(249/1024)⟩ := splitI (2459/10240) fockLeaf1013 fockLeaf1014

private theorem fockNode1008 : Covered ⟨(719/32),(1461/64)⟩ ⟨(607/2560),(249/1024)⟩ := splitX (2899/128) fockNode1009 fockNode1012

private theorem fockNode1016 : Covered ⟨(719/32),(2899/128)⟩ ⟨(249/1024),(319/1280)⟩ := splitI (2521/10240) fockLeaf1017 fockLeaf1018

private theorem fockNode1019 : Covered ⟨(2899/128),(1461/64)⟩ ⟨(249/1024),(319/1280)⟩ := splitI (2521/10240) fockLeaf1020 fockLeaf1021

private theorem fockNode1015 : Covered ⟨(719/32),(1461/64)⟩ ⟨(249/1024),(319/1280)⟩ := splitX (2899/128) fockNode1016 fockNode1019

private theorem fockNode1007 : Covered ⟨(719/32),(1461/64)⟩ ⟨(607/2560),(319/1280)⟩ := splitI (249/1024) fockNode1008 fockNode1015

private theorem fockNode1024 : Covered ⟨(1461/64),(2945/128)⟩ ⟨(607/2560),(249/1024)⟩ := splitI (2459/10240) fockLeaf1025 fockLeaf1026

private theorem fockNode1023 : Covered ⟨(1461/64),(371/16)⟩ ⟨(607/2560),(249/1024)⟩ := splitX (2945/128) fockNode1024 fockLeaf1027

private theorem fockNode1028 : Covered ⟨(1461/64),(371/16)⟩ ⟨(249/1024),(319/1280)⟩ := splitX (2945/128) fockLeaf1029 fockLeaf1030

private theorem fockNode1022 : Covered ⟨(1461/64),(371/16)⟩ ⟨(607/2560),(319/1280)⟩ := splitI (249/1024) fockNode1023 fockNode1028

private theorem fockNode1006 : Covered ⟨(719/32),(371/16)⟩ ⟨(607/2560),(319/1280)⟩ := splitX (1461/64) fockNode1007 fockNode1022

private theorem fockNode960 : Covered ⟨(719/32),(371/16)⟩ ⟨(9/40),(319/1280)⟩ := splitI (607/2560) fockNode961 fockNode1006

private theorem fockNode746 : Covered ⟨(87/4),(371/16)⟩ ⟨(9/40),(319/1280)⟩ := splitX (719/32) fockNode747 fockNode960

private theorem fockNode1036 : Covered ⟨(87/4),(2807/128)⟩ ⟨(319/1280),(1307/5120)⟩ := splitI (2583/10240) fockLeaf1037 fockLeaf1038

private theorem fockNode1039 : Covered ⟨(2807/128),(1415/64)⟩ ⟨(319/1280),(1307/5120)⟩ := splitI (2583/10240) fockLeaf1040 fockLeaf1041

private theorem fockNode1035 : Covered ⟨(87/4),(1415/64)⟩ ⟨(319/1280),(1307/5120)⟩ := splitX (2807/128) fockNode1036 fockNode1039

private theorem fockNode1043 : Covered ⟨(87/4),(2807/128)⟩ ⟨(1307/5120),(669/2560)⟩ := splitI (529/2048) fockLeaf1044 fockLeaf1045

private theorem fockNode1046 : Covered ⟨(2807/128),(1415/64)⟩ ⟨(1307/5120),(669/2560)⟩ := splitI (529/2048) fockLeaf1047 fockLeaf1048

private theorem fockNode1042 : Covered ⟨(87/4),(1415/64)⟩ ⟨(1307/5120),(669/2560)⟩ := splitX (2807/128) fockNode1043 fockNode1046

private theorem fockNode1034 : Covered ⟨(87/4),(1415/64)⟩ ⟨(319/1280),(669/2560)⟩ := splitI (1307/5120) fockNode1035 fockNode1042

private theorem fockNode1051 : Covered ⟨(1415/64),(2853/128)⟩ ⟨(319/1280),(1307/5120)⟩ := splitI (2583/10240) fockLeaf1052 fockLeaf1053

private theorem fockNode1054 : Covered ⟨(2853/128),(719/32)⟩ ⟨(319/1280),(1307/5120)⟩ := splitI (2583/10240) fockLeaf1055 fockLeaf1056

private theorem fockNode1050 : Covered ⟨(1415/64),(719/32)⟩ ⟨(319/1280),(1307/5120)⟩ := splitX (2853/128) fockNode1051 fockNode1054

private theorem fockNode1058 : Covered ⟨(1415/64),(2853/128)⟩ ⟨(1307/5120),(669/2560)⟩ := splitI (529/2048) fockLeaf1059 fockLeaf1060

private theorem fockNode1057 : Covered ⟨(1415/64),(719/32)⟩ ⟨(1307/5120),(669/2560)⟩ := splitX (2853/128) fockNode1058 fockLeaf1061

private theorem fockNode1049 : Covered ⟨(1415/64),(719/32)⟩ ⟨(319/1280),(669/2560)⟩ := splitI (1307/5120) fockNode1050 fockNode1057

private theorem fockNode1033 : Covered ⟨(87/4),(719/32)⟩ ⟨(319/1280),(669/2560)⟩ := splitX (1415/64) fockNode1034 fockNode1049

private theorem fockNode1065 : Covered ⟨(87/4),(2807/128)⟩ ⟨(669/2560),(1369/5120)⟩ := splitI (2707/10240) fockLeaf1066 fockLeaf1067

private theorem fockNode1064 : Covered ⟨(87/4),(1415/64)⟩ ⟨(669/2560),(1369/5120)⟩ := splitX (2807/128) fockNode1065 fockLeaf1068

private theorem fockNode1069 : Covered ⟨(87/4),(1415/64)⟩ ⟨(1369/5120),(35/128)⟩ := splitX (2807/128) fockLeaf1070 fockLeaf1071

private theorem fockNode1063 : Covered ⟨(87/4),(1415/64)⟩ ⟨(669/2560),(35/128)⟩ := splitI (1369/5120) fockNode1064 fockNode1069

private theorem fockNode1073 : Covered ⟨(1415/64),(719/32)⟩ ⟨(669/2560),(1369/5120)⟩ := splitX (2853/128) fockLeaf1074 fockLeaf1075

private theorem fockNode1076 : Covered ⟨(1415/64),(719/32)⟩ ⟨(1369/5120),(35/128)⟩ := splitX (2853/128) fockLeaf1077 fockLeaf1078

private theorem fockNode1072 : Covered ⟨(1415/64),(719/32)⟩ ⟨(669/2560),(35/128)⟩ := splitI (1369/5120) fockNode1073 fockNode1076

private theorem fockNode1062 : Covered ⟨(87/4),(719/32)⟩ ⟨(669/2560),(35/128)⟩ := splitX (1415/64) fockNode1063 fockNode1072

private theorem fockNode1032 : Covered ⟨(87/4),(719/32)⟩ ⟨(319/1280),(35/128)⟩ := splitI (669/2560) fockNode1033 fockNode1062

private theorem fockNode1083 : Covered ⟨(719/32),(2899/128)⟩ ⟨(319/1280),(1307/5120)⟩ := splitI (2583/10240) fockLeaf1084 fockLeaf1085

private theorem fockNode1082 : Covered ⟨(719/32),(1461/64)⟩ ⟨(319/1280),(1307/5120)⟩ := splitX (2899/128) fockNode1083 fockLeaf1086

private theorem fockNode1087 : Covered ⟨(719/32),(1461/64)⟩ ⟨(1307/5120),(669/2560)⟩ := splitX (2899/128) fockLeaf1088 fockLeaf1089

private theorem fockNode1081 : Covered ⟨(719/32),(1461/64)⟩ ⟨(319/1280),(669/2560)⟩ := splitI (1307/5120) fockNode1082 fockNode1087

private theorem fockNode1091 : Covered ⟨(1461/64),(371/16)⟩ ⟨(319/1280),(1307/5120)⟩ := splitX (2945/128) fockLeaf1092 fockLeaf1093

private theorem fockNode1094 : Covered ⟨(1461/64),(371/16)⟩ ⟨(1307/5120),(669/2560)⟩ := splitX (2945/128) fockLeaf1095 fockLeaf1096

private theorem fockNode1090 : Covered ⟨(1461/64),(371/16)⟩ ⟨(319/1280),(669/2560)⟩ := splitI (1307/5120) fockNode1091 fockNode1094

private theorem fockNode1080 : Covered ⟨(719/32),(371/16)⟩ ⟨(319/1280),(669/2560)⟩ := splitX (1461/64) fockNode1081 fockNode1090

private theorem fockNode1099 : Covered ⟨(719/32),(1461/64)⟩ ⟨(669/2560),(1369/5120)⟩ := splitX (2899/128) fockLeaf1100 fockLeaf1101

private theorem fockNode1102 : Covered ⟨(719/32),(1461/64)⟩ ⟨(1369/5120),(35/128)⟩ := splitX (2899/128) fockLeaf1103 fockLeaf1104

private theorem fockNode1098 : Covered ⟨(719/32),(1461/64)⟩ ⟨(669/2560),(35/128)⟩ := splitI (1369/5120) fockNode1099 fockNode1102

private theorem fockNode1105 : Covered ⟨(1461/64),(371/16)⟩ ⟨(669/2560),(35/128)⟩ := splitI (1369/5120) fockLeaf1106 fockLeaf1107

private theorem fockNode1097 : Covered ⟨(719/32),(371/16)⟩ ⟨(669/2560),(35/128)⟩ := splitX (1461/64) fockNode1098 fockNode1105

private theorem fockNode1079 : Covered ⟨(719/32),(371/16)⟩ ⟨(319/1280),(35/128)⟩ := splitI (669/2560) fockNode1080 fockNode1097

private theorem fockNode1031 : Covered ⟨(87/4),(371/16)⟩ ⟨(319/1280),(35/128)⟩ := splitX (719/32) fockNode1032 fockNode1079

private theorem fockNode745 : Covered ⟨(87/4),(371/16)⟩ ⟨(9/40),(35/128)⟩ := splitI (319/1280) fockNode746 fockNode1031

private theorem fockNode1114 : Covered ⟨(371/16),(2991/128)⟩ ⟨(9/40),(1183/5120)⟩ := splitI (467/2048) fockLeaf1115 fockLeaf1116

private theorem fockNode1113 : Covered ⟨(371/16),(1507/64)⟩ ⟨(9/40),(1183/5120)⟩ := splitX (2991/128) fockNode1114 fockLeaf1117

private theorem fockNode1118 : Covered ⟨(371/16),(1507/64)⟩ ⟨(1183/5120),(607/2560)⟩ := splitX (2991/128) fockLeaf1119 fockLeaf1120

private theorem fockNode1112 : Covered ⟨(371/16),(1507/64)⟩ ⟨(9/40),(607/2560)⟩ := splitI (1183/5120) fockNode1113 fockNode1118

private theorem fockNode1122 : Covered ⟨(1507/64),(765/32)⟩ ⟨(9/40),(1183/5120)⟩ := splitX (3037/128) fockLeaf1123 fockLeaf1124

private theorem fockNode1125 : Covered ⟨(1507/64),(765/32)⟩ ⟨(1183/5120),(607/2560)⟩ := splitX (3037/128) fockLeaf1126 fockLeaf1127

private theorem fockNode1121 : Covered ⟨(1507/64),(765/32)⟩ ⟨(9/40),(607/2560)⟩ := splitI (1183/5120) fockNode1122 fockNode1125

private theorem fockNode1111 : Covered ⟨(371/16),(765/32)⟩ ⟨(9/40),(607/2560)⟩ := splitX (1507/64) fockNode1112 fockNode1121

private theorem fockNode1130 : Covered ⟨(371/16),(1507/64)⟩ ⟨(607/2560),(249/1024)⟩ := splitX (2991/128) fockLeaf1131 fockLeaf1132

private theorem fockNode1133 : Covered ⟨(371/16),(1507/64)⟩ ⟨(249/1024),(319/1280)⟩ := splitX (2991/128) fockLeaf1134 fockLeaf1135

private theorem fockNode1129 : Covered ⟨(371/16),(1507/64)⟩ ⟨(607/2560),(319/1280)⟩ := splitI (249/1024) fockNode1130 fockNode1133

private theorem fockNode1136 : Covered ⟨(1507/64),(765/32)⟩ ⟨(607/2560),(319/1280)⟩ := splitI (249/1024) fockLeaf1137 fockLeaf1138

private theorem fockNode1128 : Covered ⟨(371/16),(765/32)⟩ ⟨(607/2560),(319/1280)⟩ := splitX (1507/64) fockNode1129 fockNode1136

private theorem fockNode1110 : Covered ⟨(371/16),(765/32)⟩ ⟨(9/40),(319/1280)⟩ := splitI (607/2560) fockNode1111 fockNode1128

private theorem fockNode1141 : Covered ⟨(765/32),(1553/64)⟩ ⟨(9/40),(607/2560)⟩ := splitI (1183/5120) fockLeaf1142 fockLeaf1143

private theorem fockNode1144 : Covered ⟨(1553/64),(197/8)⟩ ⟨(9/40),(607/2560)⟩ := splitI (1183/5120) fockLeaf1145 fockLeaf1146

private theorem fockNode1140 : Covered ⟨(765/32),(197/8)⟩ ⟨(9/40),(607/2560)⟩ := splitX (1553/64) fockNode1141 fockNode1144

private theorem fockNode1148 : Covered ⟨(765/32),(1553/64)⟩ ⟨(607/2560),(319/1280)⟩ := splitI (249/1024) fockLeaf1149 fockLeaf1150

private theorem fockNode1151 : Covered ⟨(1553/64),(197/8)⟩ ⟨(607/2560),(319/1280)⟩ := splitI (249/1024) fockLeaf1152 fockLeaf1153

private theorem fockNode1147 : Covered ⟨(765/32),(197/8)⟩ ⟨(607/2560),(319/1280)⟩ := splitX (1553/64) fockNode1148 fockNode1151

private theorem fockNode1139 : Covered ⟨(765/32),(197/8)⟩ ⟨(9/40),(319/1280)⟩ := splitI (607/2560) fockNode1140 fockNode1147

private theorem fockNode1109 : Covered ⟨(371/16),(197/8)⟩ ⟨(9/40),(319/1280)⟩ := splitX (765/32) fockNode1110 fockNode1139

private theorem fockNode1157 : Covered ⟨(371/16),(1507/64)⟩ ⟨(319/1280),(669/2560)⟩ := splitI (1307/5120) fockLeaf1158 fockLeaf1159

private theorem fockNode1160 : Covered ⟨(1507/64),(765/32)⟩ ⟨(319/1280),(669/2560)⟩ := splitI (1307/5120) fockLeaf1161 fockLeaf1162

private theorem fockNode1156 : Covered ⟨(371/16),(765/32)⟩ ⟨(319/1280),(669/2560)⟩ := splitX (1507/64) fockNode1157 fockNode1160

private theorem fockNode1164 : Covered ⟨(371/16),(1507/64)⟩ ⟨(669/2560),(35/128)⟩ := splitI (1369/5120) fockLeaf1165 fockLeaf1166

private theorem fockNode1167 : Covered ⟨(1507/64),(765/32)⟩ ⟨(669/2560),(35/128)⟩ := splitI (1369/5120) fockLeaf1168 fockLeaf1169

private theorem fockNode1163 : Covered ⟨(371/16),(765/32)⟩ ⟨(669/2560),(35/128)⟩ := splitX (1507/64) fockNode1164 fockNode1167

private theorem fockNode1155 : Covered ⟨(371/16),(765/32)⟩ ⟨(319/1280),(35/128)⟩ := splitI (669/2560) fockNode1156 fockNode1163

private theorem fockNode1172 : Covered ⟨(765/32),(1553/64)⟩ ⟨(319/1280),(669/2560)⟩ := splitI (1307/5120) fockLeaf1173 fockLeaf1174

private theorem fockNode1171 : Covered ⟨(765/32),(197/8)⟩ ⟨(319/1280),(669/2560)⟩ := splitX (1553/64) fockNode1172 fockLeaf1175

private theorem fockNode1176 : Covered ⟨(765/32),(197/8)⟩ ⟨(669/2560),(35/128)⟩ := splitX (1553/64) fockLeaf1177 fockLeaf1178

private theorem fockNode1170 : Covered ⟨(765/32),(197/8)⟩ ⟨(319/1280),(35/128)⟩ := splitI (669/2560) fockNode1171 fockNode1176

private theorem fockNode1154 : Covered ⟨(371/16),(197/8)⟩ ⟨(319/1280),(35/128)⟩ := splitX (765/32) fockNode1155 fockNode1170

private theorem fockNode1108 : Covered ⟨(371/16),(197/8)⟩ ⟨(9/40),(35/128)⟩ := splitI (319/1280) fockNode1109 fockNode1154

private theorem fockNode744 : Covered ⟨(87/4),(197/8)⟩ ⟨(9/40),(35/128)⟩ := splitX (371/16) fockNode745 fockNode1108

private theorem fockNode1185 : Covered ⟨(87/4),(1415/64)⟩ ⟨(35/128),(1431/5120)⟩ := splitX (2807/128) fockLeaf1186 fockLeaf1187

private theorem fockNode1188 : Covered ⟨(87/4),(1415/64)⟩ ⟨(1431/5120),(731/2560)⟩ := splitX (2807/128) fockLeaf1189 fockLeaf1190

private theorem fockNode1184 : Covered ⟨(87/4),(1415/64)⟩ ⟨(35/128),(731/2560)⟩ := splitI (1431/5120) fockNode1185 fockNode1188

private theorem fockNode1192 : Covered ⟨(1415/64),(719/32)⟩ ⟨(35/128),(1431/5120)⟩ := splitX (2853/128) fockLeaf1193 fockLeaf1194

private theorem fockNode1191 : Covered ⟨(1415/64),(719/32)⟩ ⟨(35/128),(731/2560)⟩ := splitI (1431/5120) fockNode1192 fockLeaf1195

private theorem fockNode1183 : Covered ⟨(87/4),(719/32)⟩ ⟨(35/128),(731/2560)⟩ := splitX (1415/64) fockNode1184 fockNode1191

private theorem fockNode1197 : Covered ⟨(87/4),(1415/64)⟩ ⟨(731/2560),(381/1280)⟩ := splitI (1493/5120) fockLeaf1198 fockLeaf1199

private theorem fockNode1200 : Covered ⟨(1415/64),(719/32)⟩ ⟨(731/2560),(381/1280)⟩ := splitI (1493/5120) fockLeaf1201 fockLeaf1202

private theorem fockNode1196 : Covered ⟨(87/4),(719/32)⟩ ⟨(731/2560),(381/1280)⟩ := splitX (1415/64) fockNode1197 fockNode1200

private theorem fockNode1182 : Covered ⟨(87/4),(719/32)⟩ ⟨(35/128),(381/1280)⟩ := splitI (731/2560) fockNode1183 fockNode1196

private theorem fockNode1205 : Covered ⟨(719/32),(1461/64)⟩ ⟨(35/128),(731/2560)⟩ := splitI (1431/5120) fockLeaf1206 fockLeaf1207

private theorem fockNode1208 : Covered ⟨(1461/64),(371/16)⟩ ⟨(35/128),(731/2560)⟩ := splitI (1431/5120) fockLeaf1209 fockLeaf1210

private theorem fockNode1204 : Covered ⟨(719/32),(371/16)⟩ ⟨(35/128),(731/2560)⟩ := splitX (1461/64) fockNode1205 fockNode1208

private theorem fockNode1212 : Covered ⟨(719/32),(1461/64)⟩ ⟨(731/2560),(381/1280)⟩ := splitI (1493/5120) fockLeaf1213 fockLeaf1214

private theorem fockNode1215 : Covered ⟨(1461/64),(371/16)⟩ ⟨(731/2560),(381/1280)⟩ := splitI (1493/5120) fockLeaf1216 fockLeaf1217

private theorem fockNode1211 : Covered ⟨(719/32),(371/16)⟩ ⟨(731/2560),(381/1280)⟩ := splitX (1461/64) fockNode1212 fockNode1215

private theorem fockNode1203 : Covered ⟨(719/32),(371/16)⟩ ⟨(35/128),(381/1280)⟩ := splitI (731/2560) fockNode1204 fockNode1211

private theorem fockNode1181 : Covered ⟨(87/4),(371/16)⟩ ⟨(35/128),(381/1280)⟩ := splitX (719/32) fockNode1182 fockNode1203

private theorem fockNode1221 : Covered ⟨(87/4),(1415/64)⟩ ⟨(381/1280),(793/2560)⟩ := splitI (311/1024) fockLeaf1222 fockLeaf1223

private theorem fockNode1224 : Covered ⟨(1415/64),(719/32)⟩ ⟨(381/1280),(793/2560)⟩ := splitI (311/1024) fockLeaf1225 fockLeaf1226

private theorem fockNode1220 : Covered ⟨(87/4),(719/32)⟩ ⟨(381/1280),(793/2560)⟩ := splitX (1415/64) fockNode1221 fockNode1224

private theorem fockNode1227 : Covered ⟨(87/4),(719/32)⟩ ⟨(793/2560),(103/320)⟩ := splitX (1415/64) fockLeaf1228 fockLeaf1229

private theorem fockNode1219 : Covered ⟨(87/4),(719/32)⟩ ⟨(381/1280),(103/320)⟩ := splitI (793/2560) fockNode1220 fockNode1227

private theorem fockNode1232 : Covered ⟨(719/32),(1461/64)⟩ ⟨(381/1280),(793/2560)⟩ := splitI (311/1024) fockLeaf1233 fockLeaf1234

private theorem fockNode1231 : Covered ⟨(719/32),(371/16)⟩ ⟨(381/1280),(793/2560)⟩ := splitX (1461/64) fockNode1232 fockLeaf1235

private theorem fockNode1236 : Covered ⟨(719/32),(371/16)⟩ ⟨(793/2560),(103/320)⟩ := splitX (1461/64) fockLeaf1237 fockLeaf1238

private theorem fockNode1230 : Covered ⟨(719/32),(371/16)⟩ ⟨(381/1280),(103/320)⟩ := splitI (793/2560) fockNode1231 fockNode1236

private theorem fockNode1218 : Covered ⟨(87/4),(371/16)⟩ ⟨(381/1280),(103/320)⟩ := splitX (719/32) fockNode1219 fockNode1230

private theorem fockNode1180 : Covered ⟨(87/4),(371/16)⟩ ⟨(35/128),(103/320)⟩ := splitI (381/1280) fockNode1181 fockNode1218

private theorem fockNode1243 : Covered ⟨(371/16),(1507/64)⟩ ⟨(35/128),(731/2560)⟩ := splitI (1431/5120) fockLeaf1244 fockLeaf1245

private theorem fockNode1242 : Covered ⟨(371/16),(765/32)⟩ ⟨(35/128),(731/2560)⟩ := splitX (1507/64) fockNode1243 fockLeaf1246

private theorem fockNode1247 : Covered ⟨(371/16),(765/32)⟩ ⟨(731/2560),(381/1280)⟩ := splitX (1507/64) fockLeaf1248 fockLeaf1249

private theorem fockNode1241 : Covered ⟨(371/16),(765/32)⟩ ⟨(35/128),(381/1280)⟩ := splitI (731/2560) fockNode1242 fockNode1247

private theorem fockNode1251 : Covered ⟨(765/32),(197/8)⟩ ⟨(35/128),(731/2560)⟩ := splitX (1553/64) fockLeaf1252 fockLeaf1253

private theorem fockNode1254 : Covered ⟨(765/32),(197/8)⟩ ⟨(731/2560),(381/1280)⟩ := splitX (1553/64) fockLeaf1255 fockLeaf1256

private theorem fockNode1250 : Covered ⟨(765/32),(197/8)⟩ ⟨(35/128),(381/1280)⟩ := splitI (731/2560) fockNode1251 fockNode1254

private theorem fockNode1240 : Covered ⟨(371/16),(197/8)⟩ ⟨(35/128),(381/1280)⟩ := splitX (765/32) fockNode1241 fockNode1250

private theorem fockNode1259 : Covered ⟨(371/16),(765/32)⟩ ⟨(381/1280),(793/2560)⟩ := splitX (1507/64) fockLeaf1260 fockLeaf1261

private theorem fockNode1262 : Covered ⟨(371/16),(765/32)⟩ ⟨(793/2560),(103/320)⟩ := splitX (1507/64) fockLeaf1263 fockLeaf1264

private theorem fockNode1258 : Covered ⟨(371/16),(765/32)⟩ ⟨(381/1280),(103/320)⟩ := splitI (793/2560) fockNode1259 fockNode1262

private theorem fockNode1265 : Covered ⟨(765/32),(197/8)⟩ ⟨(381/1280),(103/320)⟩ := splitI (793/2560) fockLeaf1266 fockLeaf1267

private theorem fockNode1257 : Covered ⟨(371/16),(197/8)⟩ ⟨(381/1280),(103/320)⟩ := splitX (765/32) fockNode1258 fockNode1265

private theorem fockNode1239 : Covered ⟨(371/16),(197/8)⟩ ⟨(35/128),(103/320)⟩ := splitI (381/1280) fockNode1240 fockNode1257

private theorem fockNode1179 : Covered ⟨(87/4),(197/8)⟩ ⟨(35/128),(103/320)⟩ := splitX (371/16) fockNode1180 fockNode1239

private theorem fockNode743 : Covered ⟨(87/4),(197/8)⟩ ⟨(9/40),(103/320)⟩ := splitI (35/128) fockNode744 fockNode1179

private theorem fockNode1274 : Covered ⟨(197/8),(1599/64)⟩ ⟨(9/40),(607/2560)⟩ := splitI (1183/5120) fockLeaf1275 fockLeaf1276

private theorem fockNode1273 : Covered ⟨(197/8),(811/32)⟩ ⟨(9/40),(607/2560)⟩ := splitX (1599/64) fockNode1274 fockLeaf1277

private theorem fockNode1278 : Covered ⟨(197/8),(811/32)⟩ ⟨(607/2560),(319/1280)⟩ := splitX (1599/64) fockLeaf1279 fockLeaf1280

private theorem fockNode1272 : Covered ⟨(197/8),(811/32)⟩ ⟨(9/40),(319/1280)⟩ := splitI (607/2560) fockNode1273 fockNode1278

private theorem fockNode1282 : Covered ⟨(811/32),(417/16)⟩ ⟨(9/40),(607/2560)⟩ := splitX (1645/64) fockLeaf1283 fockLeaf1284

private theorem fockNode1281 : Covered ⟨(811/32),(417/16)⟩ ⟨(9/40),(319/1280)⟩ := splitI (607/2560) fockNode1282 fockLeaf1285

private theorem fockNode1271 : Covered ⟨(197/8),(417/16)⟩ ⟨(9/40),(319/1280)⟩ := splitX (811/32) fockNode1272 fockNode1281

private theorem fockNode1288 : Covered ⟨(197/8),(811/32)⟩ ⟨(319/1280),(669/2560)⟩ := splitX (1599/64) fockLeaf1289 fockLeaf1290

private theorem fockNode1291 : Covered ⟨(197/8),(811/32)⟩ ⟨(669/2560),(35/128)⟩ := splitX (1599/64) fockLeaf1292 fockLeaf1293

private theorem fockNode1287 : Covered ⟨(197/8),(811/32)⟩ ⟨(319/1280),(35/128)⟩ := splitI (669/2560) fockNode1288 fockNode1291

private theorem fockNode1294 : Covered ⟨(811/32),(417/16)⟩ ⟨(319/1280),(35/128)⟩ := splitI (669/2560) fockLeaf1295 fockLeaf1296

private theorem fockNode1286 : Covered ⟨(197/8),(417/16)⟩ ⟨(319/1280),(35/128)⟩ := splitX (811/32) fockNode1287 fockNode1294

private theorem fockNode1270 : Covered ⟨(197/8),(417/16)⟩ ⟨(9/40),(35/128)⟩ := splitI (319/1280) fockNode1271 fockNode1286

private theorem fockNode1299 : Covered ⟨(417/16),(857/32)⟩ ⟨(9/40),(319/1280)⟩ := splitI (607/2560) fockLeaf1300 fockLeaf1301

private theorem fockNode1302 : Covered ⟨(857/32),(55/2)⟩ ⟨(9/40),(319/1280)⟩ := splitI (607/2560) fockLeaf1303 fockLeaf1304

private theorem fockNode1298 : Covered ⟨(417/16),(55/2)⟩ ⟨(9/40),(319/1280)⟩ := splitX (857/32) fockNode1299 fockNode1302

private theorem fockNode1306 : Covered ⟨(417/16),(857/32)⟩ ⟨(319/1280),(35/128)⟩ := splitI (669/2560) fockLeaf1307 fockLeaf1308

private theorem fockNode1309 : Covered ⟨(857/32),(55/2)⟩ ⟨(319/1280),(35/128)⟩ := splitI (669/2560) fockLeaf1310 fockLeaf1311

private theorem fockNode1305 : Covered ⟨(417/16),(55/2)⟩ ⟨(319/1280),(35/128)⟩ := splitX (857/32) fockNode1306 fockNode1309

private theorem fockNode1297 : Covered ⟨(417/16),(55/2)⟩ ⟨(9/40),(35/128)⟩ := splitI (319/1280) fockNode1298 fockNode1305

private theorem fockNode1269 : Covered ⟨(197/8),(55/2)⟩ ⟨(9/40),(35/128)⟩ := splitX (417/16) fockNode1270 fockNode1297

private theorem fockNode1315 : Covered ⟨(197/8),(811/32)⟩ ⟨(35/128),(381/1280)⟩ := splitI (731/2560) fockLeaf1316 fockLeaf1317

private theorem fockNode1318 : Covered ⟨(811/32),(417/16)⟩ ⟨(35/128),(381/1280)⟩ := splitI (731/2560) fockLeaf1319 fockLeaf1320

private theorem fockNode1314 : Covered ⟨(197/8),(417/16)⟩ ⟨(35/128),(381/1280)⟩ := splitX (811/32) fockNode1315 fockNode1318

private theorem fockNode1322 : Covered ⟨(197/8),(811/32)⟩ ⟨(381/1280),(103/320)⟩ := splitI (793/2560) fockLeaf1323 fockLeaf1324

private theorem fockNode1325 : Covered ⟨(811/32),(417/16)⟩ ⟨(381/1280),(103/320)⟩ := splitI (793/2560) fockLeaf1326 fockLeaf1327

private theorem fockNode1321 : Covered ⟨(197/8),(417/16)⟩ ⟨(381/1280),(103/320)⟩ := splitX (811/32) fockNode1322 fockNode1325

private theorem fockNode1313 : Covered ⟨(197/8),(417/16)⟩ ⟨(35/128),(103/320)⟩ := splitI (381/1280) fockNode1314 fockNode1321

private theorem fockNode1330 : Covered ⟨(417/16),(857/32)⟩ ⟨(35/128),(381/1280)⟩ := splitI (731/2560) fockLeaf1331 fockLeaf1332

private theorem fockNode1329 : Covered ⟨(417/16),(55/2)⟩ ⟨(35/128),(381/1280)⟩ := splitX (857/32) fockNode1330 fockLeaf1333

private theorem fockNode1334 : Covered ⟨(417/16),(55/2)⟩ ⟨(381/1280),(103/320)⟩ := splitX (857/32) fockLeaf1335 fockLeaf1336

private theorem fockNode1328 : Covered ⟨(417/16),(55/2)⟩ ⟨(35/128),(103/320)⟩ := splitI (381/1280) fockNode1329 fockNode1334

private theorem fockNode1312 : Covered ⟨(197/8),(55/2)⟩ ⟨(35/128),(103/320)⟩ := splitX (417/16) fockNode1313 fockNode1328

private theorem fockNode1268 : Covered ⟨(197/8),(55/2)⟩ ⟨(9/40),(103/320)⟩ := splitI (35/128) fockNode1269 fockNode1312

private theorem fockNode742 : Covered ⟨(87/4),(55/2)⟩ ⟨(9/40),(103/320)⟩ := splitX (197/8) fockNode743 fockNode1268

private theorem fockNode1343 : Covered ⟨(87/4),(719/32)⟩ ⟨(103/320),(171/512)⟩ := splitX (1415/64) fockLeaf1344 fockLeaf1345

private theorem fockNode1346 : Covered ⟨(87/4),(719/32)⟩ ⟨(171/512),(443/1280)⟩ := splitX (1415/64) fockLeaf1347 fockLeaf1348

private theorem fockNode1342 : Covered ⟨(87/4),(719/32)⟩ ⟨(103/320),(443/1280)⟩ := splitI (171/512) fockNode1343 fockNode1346

private theorem fockNode1350 : Covered ⟨(719/32),(371/16)⟩ ⟨(103/320),(171/512)⟩ := splitX (1461/64) fockLeaf1351 fockLeaf1352

private theorem fockNode1353 : Covered ⟨(719/32),(371/16)⟩ ⟨(171/512),(443/1280)⟩ := splitX (1461/64) fockLeaf1354 fockLeaf1355

private theorem fockNode1349 : Covered ⟨(719/32),(371/16)⟩ ⟨(103/320),(443/1280)⟩ := splitI (171/512) fockNode1350 fockNode1353

private theorem fockNode1341 : Covered ⟨(87/4),(371/16)⟩ ⟨(103/320),(443/1280)⟩ := splitX (719/32) fockNode1342 fockNode1349

private theorem fockNode1358 : Covered ⟨(87/4),(719/32)⟩ ⟨(443/1280),(917/2560)⟩ := splitX (1415/64) fockLeaf1359 fockLeaf1360

private theorem fockNode1357 : Covered ⟨(87/4),(719/32)⟩ ⟨(443/1280),(237/640)⟩ := splitI (917/2560) fockNode1358 fockLeaf1361

private theorem fockNode1362 : Covered ⟨(719/32),(371/16)⟩ ⟨(443/1280),(237/640)⟩ := splitI (917/2560) fockLeaf1363 fockLeaf1364

private theorem fockNode1356 : Covered ⟨(87/4),(371/16)⟩ ⟨(443/1280),(237/640)⟩ := splitX (719/32) fockNode1357 fockNode1362

private theorem fockNode1340 : Covered ⟨(87/4),(371/16)⟩ ⟨(103/320),(237/640)⟩ := splitI (443/1280) fockNode1341 fockNode1356

private theorem fockNode1367 : Covered ⟨(371/16),(765/32)⟩ ⟨(103/320),(443/1280)⟩ := splitI (171/512) fockLeaf1368 fockLeaf1369

private theorem fockNode1370 : Covered ⟨(765/32),(197/8)⟩ ⟨(103/320),(443/1280)⟩ := splitI (171/512) fockLeaf1371 fockLeaf1372

private theorem fockNode1366 : Covered ⟨(371/16),(197/8)⟩ ⟨(103/320),(443/1280)⟩ := splitX (765/32) fockNode1367 fockNode1370

private theorem fockNode1374 : Covered ⟨(371/16),(765/32)⟩ ⟨(443/1280),(237/640)⟩ := splitI (917/2560) fockLeaf1375 fockLeaf1376

private theorem fockNode1377 : Covered ⟨(765/32),(197/8)⟩ ⟨(443/1280),(237/640)⟩ := splitI (917/2560) fockLeaf1378 fockLeaf1379

private theorem fockNode1373 : Covered ⟨(371/16),(197/8)⟩ ⟨(443/1280),(237/640)⟩ := splitX (765/32) fockNode1374 fockNode1377

private theorem fockNode1365 : Covered ⟨(371/16),(197/8)⟩ ⟨(103/320),(237/640)⟩ := splitI (443/1280) fockNode1366 fockNode1373

private theorem fockNode1339 : Covered ⟨(87/4),(197/8)⟩ ⟨(103/320),(237/640)⟩ := splitX (371/16) fockNode1340 fockNode1365

private theorem fockNode1383 : Covered ⟨(87/4),(719/32)⟩ ⟨(237/640),(101/256)⟩ := splitI (979/2560) fockLeaf1384 fockLeaf1385

private theorem fockNode1386 : Covered ⟨(719/32),(371/16)⟩ ⟨(237/640),(101/256)⟩ := splitI (979/2560) fockLeaf1387 fockLeaf1388

private theorem fockNode1382 : Covered ⟨(87/4),(371/16)⟩ ⟨(237/640),(101/256)⟩ := splitX (719/32) fockNode1383 fockNode1386

private theorem fockNode1390 : Covered ⟨(87/4),(719/32)⟩ ⟨(101/256),(67/160)⟩ := splitI (1041/2560) fockLeaf1391 fockLeaf1392

private theorem fockNode1393 : Covered ⟨(719/32),(371/16)⟩ ⟨(101/256),(67/160)⟩ := splitI (1041/2560) fockLeaf1394 fockLeaf1395

private theorem fockNode1389 : Covered ⟨(87/4),(371/16)⟩ ⟨(101/256),(67/160)⟩ := splitX (719/32) fockNode1390 fockNode1393

private theorem fockNode1381 : Covered ⟨(87/4),(371/16)⟩ ⟨(237/640),(67/160)⟩ := splitI (101/256) fockNode1382 fockNode1389

private theorem fockNode1398 : Covered ⟨(371/16),(765/32)⟩ ⟨(237/640),(101/256)⟩ := splitI (979/2560) fockLeaf1399 fockLeaf1400

private theorem fockNode1397 : Covered ⟨(371/16),(197/8)⟩ ⟨(237/640),(101/256)⟩ := splitX (765/32) fockNode1398 fockLeaf1401

private theorem fockNode1402 : Covered ⟨(371/16),(197/8)⟩ ⟨(101/256),(67/160)⟩ := splitX (765/32) fockLeaf1403 fockLeaf1404

private theorem fockNode1396 : Covered ⟨(371/16),(197/8)⟩ ⟨(237/640),(67/160)⟩ := splitI (101/256) fockNode1397 fockNode1402

private theorem fockNode1380 : Covered ⟨(87/4),(197/8)⟩ ⟨(237/640),(67/160)⟩ := splitX (371/16) fockNode1381 fockNode1396

private theorem fockNode1338 : Covered ⟨(87/4),(197/8)⟩ ⟨(103/320),(67/160)⟩ := splitI (237/640) fockNode1339 fockNode1380

private theorem fockNode1409 : Covered ⟨(197/8),(811/32)⟩ ⟨(103/320),(443/1280)⟩ := splitI (171/512) fockLeaf1410 fockLeaf1411

private theorem fockNode1408 : Covered ⟨(197/8),(417/16)⟩ ⟨(103/320),(443/1280)⟩ := splitX (811/32) fockNode1409 fockLeaf1412

private theorem fockNode1413 : Covered ⟨(197/8),(417/16)⟩ ⟨(443/1280),(237/640)⟩ := splitX (811/32) fockLeaf1414 fockLeaf1415

private theorem fockNode1407 : Covered ⟨(197/8),(417/16)⟩ ⟨(103/320),(237/640)⟩ := splitI (443/1280) fockNode1408 fockNode1413

private theorem fockNode1417 : Covered ⟨(417/16),(55/2)⟩ ⟨(103/320),(443/1280)⟩ := splitX (857/32) fockLeaf1418 fockLeaf1419

private theorem fockNode1420 : Covered ⟨(417/16),(55/2)⟩ ⟨(443/1280),(237/640)⟩ := splitX (857/32) fockLeaf1421 fockLeaf1422

private theorem fockNode1416 : Covered ⟨(417/16),(55/2)⟩ ⟨(103/320),(237/640)⟩ := splitI (443/1280) fockNode1417 fockNode1420

private theorem fockNode1406 : Covered ⟨(197/8),(55/2)⟩ ⟨(103/320),(237/640)⟩ := splitX (417/16) fockNode1407 fockNode1416

private theorem fockNode1425 : Covered ⟨(197/8),(417/16)⟩ ⟨(237/640),(101/256)⟩ := splitX (811/32) fockLeaf1426 fockLeaf1427

private theorem fockNode1428 : Covered ⟨(197/8),(417/16)⟩ ⟨(101/256),(67/160)⟩ := splitX (811/32) fockLeaf1429 fockLeaf1430

private theorem fockNode1424 : Covered ⟨(197/8),(417/16)⟩ ⟨(237/640),(67/160)⟩ := splitI (101/256) fockNode1425 fockNode1428

private theorem fockNode1431 : Covered ⟨(417/16),(55/2)⟩ ⟨(237/640),(67/160)⟩ := splitI (101/256) fockLeaf1432 fockLeaf1433

private theorem fockNode1423 : Covered ⟨(197/8),(55/2)⟩ ⟨(237/640),(67/160)⟩ := splitX (417/16) fockNode1424 fockNode1431

private theorem fockNode1405 : Covered ⟨(197/8),(55/2)⟩ ⟨(103/320),(67/160)⟩ := splitI (237/640) fockNode1406 fockNode1423

private theorem fockNode1337 : Covered ⟨(87/4),(55/2)⟩ ⟨(103/320),(67/160)⟩ := splitX (197/8) fockNode1338 fockNode1405

private theorem fockNode741 : Covered ⟨(87/4),(55/2)⟩ ⟨(9/40),(67/160)⟩ := splitI (103/320) fockNode742 fockNode1337

private theorem fockNode1439 : Covered ⟨(87/4),(371/16)⟩ ⟨(67/160),(567/1280)⟩ := splitX (719/32) fockLeaf1440 fockLeaf1441

private theorem fockNode1442 : Covered ⟨(87/4),(371/16)⟩ ⟨(567/1280),(299/640)⟩ := splitX (719/32) fockLeaf1443 fockLeaf1444

private theorem fockNode1438 : Covered ⟨(87/4),(371/16)⟩ ⟨(67/160),(299/640)⟩ := splitI (567/1280) fockNode1439 fockNode1442

private theorem fockNode1446 : Covered ⟨(371/16),(197/8)⟩ ⟨(67/160),(567/1280)⟩ := splitX (765/32) fockLeaf1447 fockLeaf1448

private theorem fockNode1449 : Covered ⟨(371/16),(197/8)⟩ ⟨(567/1280),(299/640)⟩ := splitX (765/32) fockLeaf1450 fockLeaf1451

private theorem fockNode1445 : Covered ⟨(371/16),(197/8)⟩ ⟨(67/160),(299/640)⟩ := splitI (567/1280) fockNode1446 fockNode1449

private theorem fockNode1437 : Covered ⟨(87/4),(197/8)⟩ ⟨(67/160),(299/640)⟩ := splitX (371/16) fockNode1438 fockNode1445

private theorem fockNode1454 : Covered ⟨(87/4),(371/16)⟩ ⟨(299/640),(629/1280)⟩ := splitX (719/32) fockLeaf1455 fockLeaf1456

private theorem fockNode1457 : Covered ⟨(87/4),(371/16)⟩ ⟨(629/1280),(33/64)⟩ := splitX (719/32) fockLeaf1458 fockLeaf1459

private theorem fockNode1453 : Covered ⟨(87/4),(371/16)⟩ ⟨(299/640),(33/64)⟩ := splitI (629/1280) fockNode1454 fockNode1457

private theorem fockNode1461 : Covered ⟨(371/16),(197/8)⟩ ⟨(299/640),(629/1280)⟩ := splitX (765/32) fockLeaf1462 fockLeaf1463

private theorem fockNode1460 : Covered ⟨(371/16),(197/8)⟩ ⟨(299/640),(33/64)⟩ := splitI (629/1280) fockNode1461 fockLeaf1464

private theorem fockNode1452 : Covered ⟨(87/4),(197/8)⟩ ⟨(299/640),(33/64)⟩ := splitX (371/16) fockNode1453 fockNode1460

private theorem fockNode1436 : Covered ⟨(87/4),(197/8)⟩ ⟨(67/160),(33/64)⟩ := splitI (299/640) fockNode1437 fockNode1452

private theorem fockNode1468 : Covered ⟨(197/8),(417/16)⟩ ⟨(67/160),(567/1280)⟩ := splitX (811/32) fockLeaf1469 fockLeaf1470

private theorem fockNode1467 : Covered ⟨(197/8),(417/16)⟩ ⟨(67/160),(299/640)⟩ := splitI (567/1280) fockNode1468 fockLeaf1471

private theorem fockNode1472 : Covered ⟨(417/16),(55/2)⟩ ⟨(67/160),(299/640)⟩ := splitI (567/1280) fockLeaf1473 fockLeaf1474

private theorem fockNode1466 : Covered ⟨(197/8),(55/2)⟩ ⟨(67/160),(299/640)⟩ := splitX (417/16) fockNode1467 fockNode1472

private theorem fockNode1476 : Covered ⟨(197/8),(417/16)⟩ ⟨(299/640),(33/64)⟩ := splitI (629/1280) fockLeaf1477 fockLeaf1478

private theorem fockNode1479 : Covered ⟨(417/16),(55/2)⟩ ⟨(299/640),(33/64)⟩ := splitI (629/1280) fockLeaf1480 fockLeaf1481

private theorem fockNode1475 : Covered ⟨(197/8),(55/2)⟩ ⟨(299/640),(33/64)⟩ := splitX (417/16) fockNode1476 fockNode1479

private theorem fockNode1465 : Covered ⟨(197/8),(55/2)⟩ ⟨(67/160),(33/64)⟩ := splitI (299/640) fockNode1466 fockNode1475

private theorem fockNode1435 : Covered ⟨(87/4),(55/2)⟩ ⟨(67/160),(33/64)⟩ := splitX (197/8) fockNode1436 fockNode1465

private theorem fockNode1485 : Covered ⟨(87/4),(371/16)⟩ ⟨(33/64),(361/640)⟩ := splitI (691/1280) fockLeaf1486 fockLeaf1487

private theorem fockNode1488 : Covered ⟨(371/16),(197/8)⟩ ⟨(33/64),(361/640)⟩ := splitI (691/1280) fockLeaf1489 fockLeaf1490

private theorem fockNode1484 : Covered ⟨(87/4),(197/8)⟩ ⟨(33/64),(361/640)⟩ := splitX (371/16) fockNode1485 fockNode1488

private theorem fockNode1492 : Covered ⟨(87/4),(371/16)⟩ ⟨(361/640),(49/80)⟩ := splitI (753/1280) fockLeaf1493 fockLeaf1494

private theorem fockNode1495 : Covered ⟨(371/16),(197/8)⟩ ⟨(361/640),(49/80)⟩ := splitI (753/1280) fockLeaf1496 fockLeaf1497

private theorem fockNode1491 : Covered ⟨(87/4),(197/8)⟩ ⟨(361/640),(49/80)⟩ := splitX (371/16) fockNode1492 fockNode1495

private theorem fockNode1483 : Covered ⟨(87/4),(197/8)⟩ ⟨(33/64),(49/80)⟩ := splitI (361/640) fockNode1484 fockNode1491

private theorem fockNode1500 : Covered ⟨(197/8),(417/16)⟩ ⟨(33/64),(361/640)⟩ := splitI (691/1280) fockLeaf1501 fockLeaf1502

private theorem fockNode1503 : Covered ⟨(417/16),(55/2)⟩ ⟨(33/64),(361/640)⟩ := splitI (691/1280) fockLeaf1504 fockLeaf1505

private theorem fockNode1499 : Covered ⟨(197/8),(55/2)⟩ ⟨(33/64),(361/640)⟩ := splitX (417/16) fockNode1500 fockNode1503

private theorem fockNode1507 : Covered ⟨(197/8),(417/16)⟩ ⟨(361/640),(49/80)⟩ := splitI (753/1280) fockLeaf1508 fockLeaf1509

private theorem fockNode1510 : Covered ⟨(417/16),(55/2)⟩ ⟨(361/640),(49/80)⟩ := splitI (753/1280) fockLeaf1511 fockLeaf1512

private theorem fockNode1506 : Covered ⟨(197/8),(55/2)⟩ ⟨(361/640),(49/80)⟩ := splitX (417/16) fockNode1507 fockNode1510

private theorem fockNode1498 : Covered ⟨(197/8),(55/2)⟩ ⟨(33/64),(49/80)⟩ := splitI (361/640) fockNode1499 fockNode1506

private theorem fockNode1482 : Covered ⟨(87/4),(55/2)⟩ ⟨(33/64),(49/80)⟩ := splitX (197/8) fockNode1483 fockNode1498

private theorem fockNode1434 : Covered ⟨(87/4),(55/2)⟩ ⟨(67/160),(49/80)⟩ := splitI (33/64) fockNode1435 fockNode1482

private theorem fockNode740 : Covered ⟨(87/4),(55/2)⟩ ⟨(9/40),(49/80)⟩ := splitI (67/160) fockNode741 fockNode1434

private theorem fockNode6 : Covered ⟨16,(55/2)⟩ ⟨(9/40),(49/80)⟩ := splitX (87/4) fockNode7 fockNode740

private theorem fockNode1516 : Covered ⟨16,(151/8)⟩ ⟨(49/80),(129/160)⟩ := splitI (227/320) fockLeaf1517 fockLeaf1518

private theorem fockNode1522 : Covered ⟨(325/16),(87/4)⟩ ⟨(49/80),(227/320)⟩ := splitI (423/640) fockLeaf1523 fockLeaf1524

private theorem fockNode1520 : Covered ⟨(151/8),(87/4)⟩ ⟨(49/80),(227/320)⟩ := splitX (325/16) fockLeaf1521 fockNode1522

private theorem fockNode1525 : Covered ⟨(151/8),(87/4)⟩ ⟨(227/320),(129/160)⟩ := splitX (325/16) fockLeaf1526 fockLeaf1527

private theorem fockNode1519 : Covered ⟨(151/8),(87/4)⟩ ⟨(49/80),(129/160)⟩ := splitI (227/320) fockNode1520 fockNode1525

private theorem fockNode1515 : Covered ⟨16,(87/4)⟩ ⟨(49/80),(129/160)⟩ := splitX (151/8) fockNode1516 fockNode1519

private theorem fockNode1531 : Covered ⟨(151/8),(87/4)⟩ ⟨(129/160),(289/320)⟩ := splitX (325/16) fockLeaf1532 fockLeaf1533

private theorem fockNode1530 : Covered ⟨(151/8),(87/4)⟩ ⟨(129/160),1⟩ := splitI (289/320) fockNode1531 fockLeaf1534

private theorem fockNode1528 : Covered ⟨16,(87/4)⟩ ⟨(129/160),1⟩ := splitX (151/8) fockLeaf1529 fockNode1530

private theorem fockNode1514 : Covered ⟨16,(87/4)⟩ ⟨(49/80),1⟩ := splitI (129/160) fockNode1515 fockNode1528

private theorem fockNode1541 : Covered ⟨(371/16),(197/8)⟩ ⟨(49/80),(423/640)⟩ := splitI (163/256) fockLeaf1542 fockLeaf1543

private theorem fockNode1539 : Covered ⟨(87/4),(197/8)⟩ ⟨(49/80),(423/640)⟩ := splitX (371/16) fockLeaf1540 fockNode1541

private theorem fockNode1544 : Covered ⟨(87/4),(197/8)⟩ ⟨(423/640),(227/320)⟩ := splitX (371/16) fockLeaf1545 fockLeaf1546

private theorem fockNode1538 : Covered ⟨(87/4),(197/8)⟩ ⟨(49/80),(227/320)⟩ := splitI (423/640) fockNode1539 fockNode1544

private theorem fockNode1549 : Covered ⟨(197/8),(417/16)⟩ ⟨(49/80),(423/640)⟩ := splitI (163/256) fockLeaf1550 fockLeaf1551

private theorem fockNode1548 : Covered ⟨(197/8),(55/2)⟩ ⟨(49/80),(423/640)⟩ := splitX (417/16) fockNode1549 fockLeaf1552

private theorem fockNode1553 : Covered ⟨(197/8),(55/2)⟩ ⟨(423/640),(227/320)⟩ := splitX (417/16) fockLeaf1554 fockLeaf1555

private theorem fockNode1547 : Covered ⟨(197/8),(55/2)⟩ ⟨(49/80),(227/320)⟩ := splitI (423/640) fockNode1548 fockNode1553

private theorem fockNode1537 : Covered ⟨(87/4),(55/2)⟩ ⟨(49/80),(227/320)⟩ := splitX (197/8) fockNode1538 fockNode1547

private theorem fockNode1558 : Covered ⟨(87/4),(197/8)⟩ ⟨(227/320),(97/128)⟩ := splitX (371/16) fockLeaf1559 fockLeaf1560

private theorem fockNode1561 : Covered ⟨(87/4),(197/8)⟩ ⟨(97/128),(129/160)⟩ := splitX (371/16) fockLeaf1562 fockLeaf1563

private theorem fockNode1557 : Covered ⟨(87/4),(197/8)⟩ ⟨(227/320),(129/160)⟩ := splitI (97/128) fockNode1558 fockNode1561

private theorem fockNode1565 : Covered ⟨(197/8),(55/2)⟩ ⟨(227/320),(97/128)⟩ := splitX (417/16) fockLeaf1566 fockLeaf1567

private theorem fockNode1568 : Covered ⟨(197/8),(55/2)⟩ ⟨(97/128),(129/160)⟩ := splitX (417/16) fockLeaf1569 fockLeaf1570

private theorem fockNode1564 : Covered ⟨(197/8),(55/2)⟩ ⟨(227/320),(129/160)⟩ := splitI (97/128) fockNode1565 fockNode1568

private theorem fockNode1556 : Covered ⟨(87/4),(55/2)⟩ ⟨(227/320),(129/160)⟩ := splitX (197/8) fockNode1557 fockNode1564

private theorem fockNode1536 : Covered ⟨(87/4),(55/2)⟩ ⟨(49/80),(129/160)⟩ := splitI (227/320) fockNode1537 fockNode1556

private theorem fockNode1574 : Covered ⟨(87/4),(197/8)⟩ ⟨(129/160),(547/640)⟩ := splitX (371/16) fockLeaf1575 fockLeaf1576

private theorem fockNode1577 : Covered ⟨(87/4),(197/8)⟩ ⟨(547/640),(289/320)⟩ := splitX (371/16) fockLeaf1578 fockLeaf1579

private theorem fockNode1573 : Covered ⟨(87/4),(197/8)⟩ ⟨(129/160),(289/320)⟩ := splitI (547/640) fockNode1574 fockNode1577

private theorem fockNode1581 : Covered ⟨(197/8),(55/2)⟩ ⟨(129/160),(547/640)⟩ := splitX (417/16) fockLeaf1582 fockLeaf1583

private theorem fockNode1584 : Covered ⟨(197/8),(55/2)⟩ ⟨(547/640),(289/320)⟩ := splitX (417/16) fockLeaf1585 fockLeaf1586

private theorem fockNode1580 : Covered ⟨(197/8),(55/2)⟩ ⟨(129/160),(289/320)⟩ := splitI (547/640) fockNode1581 fockNode1584

private theorem fockNode1572 : Covered ⟨(87/4),(55/2)⟩ ⟨(129/160),(289/320)⟩ := splitX (197/8) fockNode1573 fockNode1580

private theorem fockNode1587 : Covered ⟨(87/4),(55/2)⟩ ⟨(289/320),1⟩ := splitX (197/8) fockLeaf1588 fockLeaf1589

private theorem fockNode1571 : Covered ⟨(87/4),(55/2)⟩ ⟨(129/160),1⟩ := splitI (289/320) fockNode1572 fockNode1587

private theorem fockNode1535 : Covered ⟨(87/4),(55/2)⟩ ⟨(49/80),1⟩ := splitI (129/160) fockNode1536 fockNode1571

private theorem fockNode1513 : Covered ⟨16,(55/2)⟩ ⟨(49/80),1⟩ := splitX (87/4) fockNode1514 fockNode1535

private theorem fockNode5 : Covered ⟨16,(55/2)⟩ ⟨(9/40),1⟩ := splitI (49/80) fockNode6 fockNode1513

private theorem fockNode1599 : Covered ⟨(55/2),(903/32)⟩ ⟨(9/40),(319/1280)⟩ := splitI (607/2560) fockLeaf1600 fockLeaf1601

private theorem fockNode1598 : Covered ⟨(55/2),(463/16)⟩ ⟨(9/40),(319/1280)⟩ := splitX (903/32) fockNode1599 fockLeaf1602

private theorem fockNode1603 : Covered ⟨(55/2),(463/16)⟩ ⟨(319/1280),(35/128)⟩ := splitX (903/32) fockLeaf1604 fockLeaf1605

private theorem fockNode1597 : Covered ⟨(55/2),(463/16)⟩ ⟨(9/40),(35/128)⟩ := splitI (319/1280) fockNode1598 fockNode1603

private theorem fockNode1607 : Covered ⟨(463/16),(243/8)⟩ ⟨(9/40),(319/1280)⟩ := splitX (949/32) fockLeaf1608 fockLeaf1609

private theorem fockNode1606 : Covered ⟨(463/16),(243/8)⟩ ⟨(9/40),(35/128)⟩ := splitI (319/1280) fockNode1607 fockLeaf1610

private theorem fockNode1596 : Covered ⟨(55/2),(243/8)⟩ ⟨(9/40),(35/128)⟩ := splitX (463/16) fockNode1597 fockNode1606

private theorem fockNode1613 : Covered ⟨(55/2),(463/16)⟩ ⟨(35/128),(381/1280)⟩ := splitX (903/32) fockLeaf1614 fockLeaf1615

private theorem fockNode1612 : Covered ⟨(55/2),(463/16)⟩ ⟨(35/128),(103/320)⟩ := splitI (381/1280) fockNode1613 fockLeaf1616

private theorem fockNode1617 : Covered ⟨(463/16),(243/8)⟩ ⟨(35/128),(103/320)⟩ := splitI (381/1280) fockLeaf1618 fockLeaf1619

private theorem fockNode1611 : Covered ⟨(55/2),(243/8)⟩ ⟨(35/128),(103/320)⟩ := splitX (463/16) fockNode1612 fockNode1617

private theorem fockNode1595 : Covered ⟨(55/2),(243/8)⟩ ⟨(9/40),(103/320)⟩ := splitI (35/128) fockNode1596 fockNode1611

private theorem fockNode1622 : Covered ⟨(243/8),(509/16)⟩ ⟨(9/40),(35/128)⟩ := splitI (319/1280) fockLeaf1623 fockLeaf1624

private theorem fockNode1625 : Covered ⟨(509/16),(133/4)⟩ ⟨(9/40),(35/128)⟩ := splitI (319/1280) fockLeaf1626 fockLeaf1627

private theorem fockNode1621 : Covered ⟨(243/8),(133/4)⟩ ⟨(9/40),(35/128)⟩ := splitX (509/16) fockNode1622 fockNode1625

private theorem fockNode1629 : Covered ⟨(243/8),(509/16)⟩ ⟨(35/128),(103/320)⟩ := splitI (381/1280) fockLeaf1630 fockLeaf1631

private theorem fockNode1628 : Covered ⟨(243/8),(133/4)⟩ ⟨(35/128),(103/320)⟩ := splitX (509/16) fockNode1629 fockLeaf1632

private theorem fockNode1620 : Covered ⟨(243/8),(133/4)⟩ ⟨(9/40),(103/320)⟩ := splitI (35/128) fockNode1621 fockNode1628

private theorem fockNode1594 : Covered ⟨(55/2),(133/4)⟩ ⟨(9/40),(103/320)⟩ := splitX (243/8) fockNode1595 fockNode1620

private theorem fockNode1636 : Covered ⟨(55/2),(463/16)⟩ ⟨(103/320),(237/640)⟩ := splitI (443/1280) fockLeaf1637 fockLeaf1638

private theorem fockNode1639 : Covered ⟨(463/16),(243/8)⟩ ⟨(103/320),(237/640)⟩ := splitI (443/1280) fockLeaf1640 fockLeaf1641

private theorem fockNode1635 : Covered ⟨(55/2),(243/8)⟩ ⟨(103/320),(237/640)⟩ := splitX (463/16) fockNode1636 fockNode1639

private theorem fockNode1643 : Covered ⟨(55/2),(463/16)⟩ ⟨(237/640),(67/160)⟩ := splitI (101/256) fockLeaf1644 fockLeaf1645

private theorem fockNode1646 : Covered ⟨(463/16),(243/8)⟩ ⟨(237/640),(67/160)⟩ := splitI (101/256) fockLeaf1647 fockLeaf1648

private theorem fockNode1642 : Covered ⟨(55/2),(243/8)⟩ ⟨(237/640),(67/160)⟩ := splitX (463/16) fockNode1643 fockNode1646

private theorem fockNode1634 : Covered ⟨(55/2),(243/8)⟩ ⟨(103/320),(67/160)⟩ := splitI (237/640) fockNode1635 fockNode1642

private theorem fockNode1650 : Covered ⟨(243/8),(133/4)⟩ ⟨(103/320),(237/640)⟩ := splitX (509/16) fockLeaf1651 fockLeaf1652

private theorem fockNode1653 : Covered ⟨(243/8),(133/4)⟩ ⟨(237/640),(67/160)⟩ := splitX (509/16) fockLeaf1654 fockLeaf1655

private theorem fockNode1649 : Covered ⟨(243/8),(133/4)⟩ ⟨(103/320),(67/160)⟩ := splitI (237/640) fockNode1650 fockNode1653

private theorem fockNode1633 : Covered ⟨(55/2),(133/4)⟩ ⟨(103/320),(67/160)⟩ := splitX (243/8) fockNode1634 fockNode1649

private theorem fockNode1593 : Covered ⟨(55/2),(133/4)⟩ ⟨(9/40),(67/160)⟩ := splitI (103/320) fockNode1594 fockNode1633

private theorem fockNode1660 : Covered ⟨(133/4),(555/16)⟩ ⟨(9/40),(35/128)⟩ := splitI (319/1280) fockLeaf1661 fockLeaf1662

private theorem fockNode1659 : Covered ⟨(133/4),(289/8)⟩ ⟨(9/40),(35/128)⟩ := splitX (555/16) fockNode1660 fockLeaf1663

private theorem fockNode1664 : Covered ⟨(133/4),(289/8)⟩ ⟨(35/128),(103/320)⟩ := splitX (555/16) fockLeaf1665 fockLeaf1666

private theorem fockNode1658 : Covered ⟨(133/4),(289/8)⟩ ⟨(9/40),(103/320)⟩ := splitI (35/128) fockNode1659 fockNode1664

private theorem fockNode1668 : Covered ⟨(289/8),39⟩ ⟨(9/40),(35/128)⟩ := splitX (601/16) fockLeaf1669 fockLeaf1670

private theorem fockNode1667 : Covered ⟨(289/8),39⟩ ⟨(9/40),(103/320)⟩ := splitI (35/128) fockNode1668 fockLeaf1671

private theorem fockNode1657 : Covered ⟨(133/4),39⟩ ⟨(9/40),(103/320)⟩ := splitX (289/8) fockNode1658 fockNode1667

private theorem fockNode1673 : Covered ⟨(133/4),(289/8)⟩ ⟨(103/320),(67/160)⟩ := splitI (237/640) fockLeaf1674 fockLeaf1675

private theorem fockNode1676 : Covered ⟨(289/8),39⟩ ⟨(103/320),(67/160)⟩ := splitI (237/640) fockLeaf1677 fockLeaf1678

private theorem fockNode1672 : Covered ⟨(133/4),39⟩ ⟨(103/320),(67/160)⟩ := splitX (289/8) fockNode1673 fockNode1676

private theorem fockNode1656 : Covered ⟨(133/4),39⟩ ⟨(9/40),(67/160)⟩ := splitI (103/320) fockNode1657 fockNode1672

private theorem fockNode1592 : Covered ⟨(55/2),39⟩ ⟨(9/40),(67/160)⟩ := splitX (133/4) fockNode1593 fockNode1656

private theorem fockNode1684 : Covered ⟨(55/2),(463/16)⟩ ⟨(67/160),(299/640)⟩ := splitI (567/1280) fockLeaf1685 fockLeaf1686

private theorem fockNode1683 : Covered ⟨(55/2),(243/8)⟩ ⟨(67/160),(299/640)⟩ := splitX (463/16) fockNode1684 fockLeaf1687

private theorem fockNode1689 : Covered ⟨(55/2),(463/16)⟩ ⟨(299/640),(33/64)⟩ := splitI (629/1280) fockLeaf1690 fockLeaf1691

private theorem fockNode1688 : Covered ⟨(55/2),(243/8)⟩ ⟨(299/640),(33/64)⟩ := splitX (463/16) fockNode1689 fockLeaf1692

private theorem fockNode1682 : Covered ⟨(55/2),(243/8)⟩ ⟨(67/160),(33/64)⟩ := splitI (299/640) fockNode1683 fockNode1688

private theorem fockNode1694 : Covered ⟨(243/8),(133/4)⟩ ⟨(67/160),(299/640)⟩ := splitX (509/16) fockLeaf1695 fockLeaf1696

private theorem fockNode1693 : Covered ⟨(243/8),(133/4)⟩ ⟨(67/160),(33/64)⟩ := splitI (299/640) fockNode1694 fockLeaf1697

private theorem fockNode1681 : Covered ⟨(55/2),(133/4)⟩ ⟨(67/160),(33/64)⟩ := splitX (243/8) fockNode1682 fockNode1693

private theorem fockNode1700 : Covered ⟨(55/2),(243/8)⟩ ⟨(33/64),(361/640)⟩ := splitX (463/16) fockLeaf1701 fockLeaf1702

private theorem fockNode1703 : Covered ⟨(55/2),(243/8)⟩ ⟨(361/640),(49/80)⟩ := splitX (463/16) fockLeaf1704 fockLeaf1705

private theorem fockNode1699 : Covered ⟨(55/2),(243/8)⟩ ⟨(33/64),(49/80)⟩ := splitI (361/640) fockNode1700 fockNode1703

private theorem fockNode1706 : Covered ⟨(243/8),(133/4)⟩ ⟨(33/64),(49/80)⟩ := splitI (361/640) fockLeaf1707 fockLeaf1708

private theorem fockNode1698 : Covered ⟨(55/2),(133/4)⟩ ⟨(33/64),(49/80)⟩ := splitX (243/8) fockNode1699 fockNode1706

private theorem fockNode1680 : Covered ⟨(55/2),(133/4)⟩ ⟨(67/160),(49/80)⟩ := splitI (33/64) fockNode1681 fockNode1698

private theorem fockNode1711 : Covered ⟨(133/4),(289/8)⟩ ⟨(67/160),(33/64)⟩ := splitI (299/640) fockLeaf1712 fockLeaf1713

private theorem fockNode1714 : Covered ⟨(289/8),39⟩ ⟨(67/160),(33/64)⟩ := splitI (299/640) fockLeaf1715 fockLeaf1716

private theorem fockNode1710 : Covered ⟨(133/4),39⟩ ⟨(67/160),(33/64)⟩ := splitX (289/8) fockNode1711 fockNode1714

private theorem fockNode1718 : Covered ⟨(133/4),(289/8)⟩ ⟨(33/64),(49/80)⟩ := splitI (361/640) fockLeaf1719 fockLeaf1720

private theorem fockNode1721 : Covered ⟨(289/8),39⟩ ⟨(33/64),(49/80)⟩ := splitI (361/640) fockLeaf1722 fockLeaf1723

private theorem fockNode1717 : Covered ⟨(133/4),39⟩ ⟨(33/64),(49/80)⟩ := splitX (289/8) fockNode1718 fockNode1721

private theorem fockNode1709 : Covered ⟨(133/4),39⟩ ⟨(67/160),(49/80)⟩ := splitI (33/64) fockNode1710 fockNode1717

private theorem fockNode1679 : Covered ⟨(55/2),39⟩ ⟨(67/160),(49/80)⟩ := splitX (133/4) fockNode1680 fockNode1709

private theorem fockNode1591 : Covered ⟨(55/2),39⟩ ⟨(9/40),(49/80)⟩ := splitI (67/160) fockNode1592 fockNode1679

private theorem fockNode1729 : Covered ⟨(55/2),(243/8)⟩ ⟨(49/80),(423/640)⟩ := splitX (463/16) fockLeaf1730 fockLeaf1731

private theorem fockNode1732 : Covered ⟨(55/2),(243/8)⟩ ⟨(423/640),(227/320)⟩ := splitX (463/16) fockLeaf1733 fockLeaf1734

private theorem fockNode1728 : Covered ⟨(55/2),(243/8)⟩ ⟨(49/80),(227/320)⟩ := splitI (423/640) fockNode1729 fockNode1732

private theorem fockNode1735 : Covered ⟨(243/8),(133/4)⟩ ⟨(49/80),(227/320)⟩ := splitI (423/640) fockLeaf1736 fockLeaf1737

private theorem fockNode1727 : Covered ⟨(55/2),(133/4)⟩ ⟨(49/80),(227/320)⟩ := splitX (243/8) fockNode1728 fockNode1735

private theorem fockNode1740 : Covered ⟨(55/2),(243/8)⟩ ⟨(227/320),(97/128)⟩ := splitX (463/16) fockLeaf1741 fockLeaf1742

private theorem fockNode1743 : Covered ⟨(55/2),(243/8)⟩ ⟨(97/128),(129/160)⟩ := splitX (463/16) fockLeaf1744 fockLeaf1745

private theorem fockNode1739 : Covered ⟨(55/2),(243/8)⟩ ⟨(227/320),(129/160)⟩ := splitI (97/128) fockNode1740 fockNode1743

private theorem fockNode1746 : Covered ⟨(243/8),(133/4)⟩ ⟨(227/320),(129/160)⟩ := splitI (97/128) fockLeaf1747 fockLeaf1748

private theorem fockNode1738 : Covered ⟨(55/2),(133/4)⟩ ⟨(227/320),(129/160)⟩ := splitX (243/8) fockNode1739 fockNode1746

private theorem fockNode1726 : Covered ⟨(55/2),(133/4)⟩ ⟨(49/80),(129/160)⟩ := splitI (227/320) fockNode1727 fockNode1738

private theorem fockNode1751 : Covered ⟨(133/4),(289/8)⟩ ⟨(49/80),(227/320)⟩ := splitI (423/640) fockLeaf1752 fockLeaf1753

private theorem fockNode1754 : Covered ⟨(289/8),39⟩ ⟨(49/80),(227/320)⟩ := splitI (423/640) fockLeaf1755 fockLeaf1756

private theorem fockNode1750 : Covered ⟨(133/4),39⟩ ⟨(49/80),(227/320)⟩ := splitX (289/8) fockNode1751 fockNode1754

private theorem fockNode1758 : Covered ⟨(133/4),(289/8)⟩ ⟨(227/320),(129/160)⟩ := splitI (97/128) fockLeaf1759 fockLeaf1760

private theorem fockNode1761 : Covered ⟨(289/8),39⟩ ⟨(227/320),(129/160)⟩ := splitI (97/128) fockLeaf1762 fockLeaf1763

private theorem fockNode1757 : Covered ⟨(133/4),39⟩ ⟨(227/320),(129/160)⟩ := splitX (289/8) fockNode1758 fockNode1761

private theorem fockNode1749 : Covered ⟨(133/4),39⟩ ⟨(49/80),(129/160)⟩ := splitI (227/320) fockNode1750 fockNode1757

private theorem fockNode1725 : Covered ⟨(55/2),39⟩ ⟨(49/80),(129/160)⟩ := splitX (133/4) fockNode1726 fockNode1749

private theorem fockNode1768 : Covered ⟨(55/2),(243/8)⟩ ⟨(129/160),(547/640)⟩ := splitX (463/16) fockLeaf1769 fockLeaf1770

private theorem fockNode1767 : Covered ⟨(55/2),(243/8)⟩ ⟨(129/160),(289/320)⟩ := splitI (547/640) fockNode1768 fockLeaf1771

private theorem fockNode1772 : Covered ⟨(243/8),(133/4)⟩ ⟨(129/160),(289/320)⟩ := splitI (547/640) fockLeaf1773 fockLeaf1774

private theorem fockNode1766 : Covered ⟨(55/2),(133/4)⟩ ⟨(129/160),(289/320)⟩ := splitX (243/8) fockNode1767 fockNode1772

private theorem fockNode1775 : Covered ⟨(55/2),(133/4)⟩ ⟨(289/320),1⟩ := splitX (243/8) fockLeaf1776 fockLeaf1777

private theorem fockNode1765 : Covered ⟨(55/2),(133/4)⟩ ⟨(129/160),1⟩ := splitI (289/320) fockNode1766 fockNode1775

private theorem fockNode1780 : Covered ⟨(133/4),(289/8)⟩ ⟨(129/160),(289/320)⟩ := splitI (547/640) fockLeaf1781 fockLeaf1782

private theorem fockNode1779 : Covered ⟨(133/4),39⟩ ⟨(129/160),(289/320)⟩ := splitX (289/8) fockNode1780 fockLeaf1783

private theorem fockNode1778 : Covered ⟨(133/4),39⟩ ⟨(129/160),1⟩ := splitI (289/320) fockNode1779 fockLeaf1784

private theorem fockNode1764 : Covered ⟨(55/2),39⟩ ⟨(129/160),1⟩ := splitX (133/4) fockNode1765 fockNode1778

private theorem fockNode1724 : Covered ⟨(55/2),39⟩ ⟨(49/80),1⟩ := splitI (129/160) fockNode1725 fockNode1764

private theorem fockNode1590 : Covered ⟨(55/2),39⟩ ⟨(9/40),1⟩ := splitI (49/80) fockNode1591 fockNode1724

private theorem fockNode4 : Covered ⟨16,39⟩ ⟨(9/40),1⟩ := splitX (55/2) fockNode5 fockNode1590

private theorem fockNode1791 : Covered ⟨39,(335/8)⟩ ⟨(9/40),(103/320)⟩ := splitI (35/128) fockLeaf1792 fockLeaf1793

private theorem fockNode1794 : Covered ⟨(335/8),(179/4)⟩ ⟨(9/40),(103/320)⟩ := splitI (35/128) fockLeaf1795 fockLeaf1796

private theorem fockNode1790 : Covered ⟨39,(179/4)⟩ ⟨(9/40),(103/320)⟩ := splitX (335/8) fockNode1791 fockNode1794

private theorem fockNode1798 : Covered ⟨39,(335/8)⟩ ⟨(103/320),(67/160)⟩ := splitI (237/640) fockLeaf1799 fockLeaf1800

private theorem fockNode1797 : Covered ⟨39,(179/4)⟩ ⟨(103/320),(67/160)⟩ := splitX (335/8) fockNode1798 fockLeaf1801

private theorem fockNode1789 : Covered ⟨39,(179/4)⟩ ⟨(9/40),(67/160)⟩ := splitI (103/320) fockNode1790 fockNode1797

private theorem fockNode1803 : Covered ⟨(179/4),(101/2)⟩ ⟨(9/40),(103/320)⟩ := splitI (35/128) fockLeaf1804 fockLeaf1805

private theorem fockNode1802 : Covered ⟨(179/4),(101/2)⟩ ⟨(9/40),(67/160)⟩ := splitI (103/320) fockNode1803 fockLeaf1806

private theorem fockNode1788 : Covered ⟨39,(101/2)⟩ ⟨(9/40),(67/160)⟩ := splitX (179/4) fockNode1789 fockNode1802

private theorem fockNode1809 : Covered ⟨39,(179/4)⟩ ⟨(67/160),(33/64)⟩ := splitX (335/8) fockLeaf1810 fockLeaf1811

private theorem fockNode1812 : Covered ⟨39,(179/4)⟩ ⟨(33/64),(49/80)⟩ := splitX (335/8) fockLeaf1813 fockLeaf1814

private theorem fockNode1808 : Covered ⟨39,(179/4)⟩ ⟨(67/160),(49/80)⟩ := splitI (33/64) fockNode1809 fockNode1812

private theorem fockNode1815 : Covered ⟨(179/4),(101/2)⟩ ⟨(67/160),(49/80)⟩ := splitI (33/64) fockLeaf1816 fockLeaf1817

private theorem fockNode1807 : Covered ⟨39,(101/2)⟩ ⟨(67/160),(49/80)⟩ := splitX (179/4) fockNode1808 fockNode1815

private theorem fockNode1787 : Covered ⟨39,(101/2)⟩ ⟨(9/40),(49/80)⟩ := splitI (67/160) fockNode1788 fockNode1807

private theorem fockNode1821 : Covered ⟨(101/2),(225/4)⟩ ⟨(9/40),(103/320)⟩ := splitI (35/128) fockLeaf1822 fockLeaf1823

private theorem fockNode1820 : Covered ⟨(101/2),62⟩ ⟨(9/40),(103/320)⟩ := splitX (225/4) fockNode1821 fockLeaf1824

private theorem fockNode1819 : Covered ⟨(101/2),62⟩ ⟨(9/40),(67/160)⟩ := splitI (103/320) fockNode1820 fockLeaf1825

private theorem fockNode1826 : Covered ⟨(101/2),62⟩ ⟨(67/160),(49/80)⟩ := splitI (33/64) fockLeaf1827 fockLeaf1828

private theorem fockNode1818 : Covered ⟨(101/2),62⟩ ⟨(9/40),(49/80)⟩ := splitI (67/160) fockNode1819 fockNode1826

private theorem fockNode1786 : Covered ⟨39,62⟩ ⟨(9/40),(49/80)⟩ := splitX (101/2) fockNode1787 fockNode1818

private theorem fockNode1834 : Covered ⟨39,(335/8)⟩ ⟨(49/80),(227/320)⟩ := splitI (423/640) fockLeaf1835 fockLeaf1836

private theorem fockNode1833 : Covered ⟨39,(179/4)⟩ ⟨(49/80),(227/320)⟩ := splitX (335/8) fockNode1834 fockLeaf1837

private theorem fockNode1839 : Covered ⟨39,(335/8)⟩ ⟨(227/320),(129/160)⟩ := splitI (97/128) fockLeaf1840 fockLeaf1841

private theorem fockNode1838 : Covered ⟨39,(179/4)⟩ ⟨(227/320),(129/160)⟩ := splitX (335/8) fockNode1839 fockLeaf1842

private theorem fockNode1832 : Covered ⟨39,(179/4)⟩ ⟨(49/80),(129/160)⟩ := splitI (227/320) fockNode1833 fockNode1838

private theorem fockNode1845 : Covered ⟨(179/4),(101/2)⟩ ⟨(227/320),(129/160)⟩ := splitI (97/128) fockLeaf1846 fockLeaf1847

private theorem fockNode1843 : Covered ⟨(179/4),(101/2)⟩ ⟨(49/80),(129/160)⟩ := splitI (227/320) fockLeaf1844 fockNode1845

private theorem fockNode1831 : Covered ⟨39,(101/2)⟩ ⟨(49/80),(129/160)⟩ := splitX (179/4) fockNode1832 fockNode1843

private theorem fockNode1849 : Covered ⟨39,(179/4)⟩ ⟨(129/160),1⟩ := splitI (289/320) fockLeaf1850 fockLeaf1851

private theorem fockNode1848 : Covered ⟨39,(101/2)⟩ ⟨(129/160),1⟩ := splitX (179/4) fockNode1849 fockLeaf1852

private theorem fockNode1830 : Covered ⟨39,(101/2)⟩ ⟨(49/80),1⟩ := splitI (129/160) fockNode1831 fockNode1848

private theorem fockNode1856 : Covered ⟨(101/2),62⟩ ⟨(227/320),(129/160)⟩ := splitX (225/4) fockLeaf1857 fockLeaf1858

private theorem fockNode1854 : Covered ⟨(101/2),62⟩ ⟨(49/80),(129/160)⟩ := splitI (227/320) fockLeaf1855 fockNode1856

private theorem fockNode1853 : Covered ⟨(101/2),62⟩ ⟨(49/80),1⟩ := splitI (129/160) fockNode1854 fockLeaf1859

private theorem fockNode1829 : Covered ⟨39,62⟩ ⟨(49/80),1⟩ := splitX (101/2) fockNode1830 fockNode1853

private theorem fockNode1785 : Covered ⟨39,62⟩ ⟨(9/40),1⟩ := splitI (49/80) fockNode1786 fockNode1829

private theorem fockNode3 : Covered ⟨16,62⟩ ⟨(9/40),1⟩ := splitX 39 fockNode4 fockNode1785

private theorem fockNode1864 : Covered ⟨62,(147/2)⟩ ⟨(9/40),(67/160)⟩ := splitI (103/320) fockLeaf1865 fockLeaf1866

private theorem fockNode1867 : Covered ⟨(147/2),85⟩ ⟨(9/40),(67/160)⟩ := splitI (103/320) fockLeaf1868 fockLeaf1869

private theorem fockNode1863 : Covered ⟨62,85⟩ ⟨(9/40),(67/160)⟩ := splitX (147/2) fockNode1864 fockNode1867

private theorem fockNode1871 : Covered ⟨62,(147/2)⟩ ⟨(67/160),(49/80)⟩ := splitI (33/64) fockLeaf1872 fockLeaf1873

private theorem fockNode1874 : Covered ⟨(147/2),85⟩ ⟨(67/160),(49/80)⟩ := splitI (33/64) fockLeaf1875 fockLeaf1876

private theorem fockNode1870 : Covered ⟨62,85⟩ ⟨(67/160),(49/80)⟩ := splitX (147/2) fockNode1871 fockNode1874

private theorem fockNode1862 : Covered ⟨62,85⟩ ⟨(9/40),(49/80)⟩ := splitI (67/160) fockNode1863 fockNode1870

private theorem fockNode1878 : Covered ⟨85,108⟩ ⟨(9/40),(67/160)⟩ := splitI (103/320) fockLeaf1879 fockLeaf1880

private theorem fockNode1877 : Covered ⟨85,108⟩ ⟨(9/40),(49/80)⟩ := splitI (67/160) fockNode1878 fockLeaf1881

private theorem fockNode1861 : Covered ⟨62,108⟩ ⟨(9/40),(49/80)⟩ := splitX 85 fockNode1862 fockNode1877

private theorem fockNode1885 : Covered ⟨62,(147/2)⟩ ⟨(49/80),(129/160)⟩ := splitI (227/320) fockLeaf1886 fockLeaf1887

private theorem fockNode1884 : Covered ⟨62,85⟩ ⟨(49/80),(129/160)⟩ := splitX (147/2) fockNode1885 fockLeaf1888

private theorem fockNode1883 : Covered ⟨62,85⟩ ⟨(49/80),1⟩ := splitI (129/160) fockNode1884 fockLeaf1889

private theorem fockNode1882 : Covered ⟨62,108⟩ ⟨(49/80),1⟩ := splitX 85 fockNode1883 fockLeaf1890

private theorem fockNode1860 : Covered ⟨62,108⟩ ⟨(9/40),1⟩ := splitI (49/80) fockNode1861 fockNode1882

private theorem fockNode2 : Covered ⟨16,108⟩ ⟨(9/40),1⟩ := splitX 62 fockNode3 fockNode1860

private theorem fockNode1894 : Covered ⟨108,154⟩ ⟨(9/40),(67/160)⟩ := splitX 131 fockLeaf1895 fockLeaf1896

private theorem fockNode1893 : Covered ⟨108,154⟩ ⟨(9/40),(49/80)⟩ := splitI (67/160) fockNode1894 fockLeaf1897

private theorem fockNode1898 : Covered ⟨154,200⟩ ⟨(9/40),(49/80)⟩ := splitI (67/160) fockLeaf1899 fockLeaf1900

private theorem fockNode1892 : Covered ⟨108,200⟩ ⟨(9/40),(49/80)⟩ := splitX 154 fockNode1893 fockNode1898

private theorem fockNode1901 : Covered ⟨108,200⟩ ⟨(49/80),1⟩ := splitX 154 fockLeaf1902 fockLeaf1903

private theorem fockNode1891 : Covered ⟨108,200⟩ ⟨(9/40),1⟩ := splitI (49/80) fockNode1892 fockNode1901

private theorem fockNode1 : Covered ⟨16,200⟩ ⟨(9/40),1⟩ := splitX 108 fockNode2 fockNode1891

theorem tenthFockCovered : Covered ⟨16,200⟩ ⟨9/40,1⟩ := fockNode1

end Borcea.TenthFockCells
