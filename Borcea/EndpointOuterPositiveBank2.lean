import Borcea.EndpointOuterPositiveBank2N1
import Borcea.EndpointOuterPositiveBank2N2
import Borcea.EndpointOuterPositiveBank2N3

namespace Borcea.OuterPositive

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private theorem outerPositive2N16 : Covered ⟨⟨(5/2),3⟩,⟨(23855/256),(7205/64)⟩,⟨0,(17/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (17/1600) outerPositive2N17 outerPositive2N18

private theorem outerPositive2N15 : Covered ⟨⟨(5/2),3⟩,⟨(23855/256),(7205/64)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive2N16 outerPositive2N19

private theorem outerPositive2N13 : Covered ⟨⟨2,3⟩,⟨(23855/256),(7205/64)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (5/2) outerPositive2N14 outerPositive2N15

private theorem outerPositive2N11 : Covered ⟨⟨2,3⟩,⟨(9445/128),(7205/64)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (23855/256) outerPositive2N12 outerPositive2N13

private theorem outerPositive2N28 : Covered ⟨⟨2,3⟩,⟨(90455/1024),(23855/256)⟩,⟨(51/1600),(119/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (5/2) outerPositive2N29 outerPositive2N30

private theorem outerPositive2N26 : Covered ⟨⟨2,3⟩,⟨(42745/512),(23855/256)⟩,⟨(51/1600),(119/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (90455/1024) outerPositive2N27 outerPositive2N28

private theorem outerPositive2N25 : Covered ⟨⟨2,3⟩,⟨(42745/512),(23855/256)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (119/3200) outerPositive2N26 outerPositive2N31

private theorem outerPositive2N23 : Covered ⟨⟨2,3⟩,⟨(42745/512),(23855/256)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (51/1600) outerPositive2N24 outerPositive2N25

private theorem outerPositive2N21 : Covered ⟨⟨2,3⟩,⟨(9445/128),(23855/256)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (42745/512) outerPositive2N22 outerPositive2N23

private theorem outerPositive2N35 : Covered ⟨⟨2,3⟩,⟨(23855/256),(52675/512)⟩,⟨(17/800),(51/1600)⟩,⟨0,(23/200)⟩⟩ :=
  splitA (5/2) outerPositive2N36 outerPositive2N37

private theorem outerPositive2N38 : Covered ⟨⟨2,3⟩,⟨(52675/512),(7205/64)⟩,⟨(17/800),(51/1600)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (17/640) outerPositive2N39 outerPositive2N40

private theorem outerPositive2N34 : Covered ⟨⟨2,3⟩,⟨(23855/256),(7205/64)⟩,⟨(17/800),(51/1600)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (52675/512) outerPositive2N35 outerPositive2N38

private theorem outerPositive2N33 : Covered ⟨⟨2,3⟩,⟨(23855/256),(7205/64)⟩,⟨(17/800),(51/1600)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive2N34 outerPositive2N41

private theorem outerPositive2N44 : Covered ⟨⟨2,3⟩,⟨(23855/256),(52675/512)⟩,⟨(51/1600),(119/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (5/2) outerPositive2N45 outerPositive2N46

private theorem outerPositive2N43 : Covered ⟨⟨2,3⟩,⟨(23855/256),(52675/512)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (119/3200) outerPositive2N44 outerPositive2N47

private theorem outerPositive2N48 : Covered ⟨⟨2,3⟩,⟨(52675/512),(7205/64)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (119/3200) outerPositive2N49 outerPositive2N50

private theorem outerPositive2N42 : Covered ⟨⟨2,3⟩,⟨(23855/256),(7205/64)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (52675/512) outerPositive2N43 outerPositive2N48

private theorem outerPositive2N32 : Covered ⟨⟨2,3⟩,⟨(23855/256),(7205/64)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (51/1600) outerPositive2N33 outerPositive2N42

private theorem outerPositive2N20 : Covered ⟨⟨2,3⟩,⟨(9445/128),(7205/64)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (23855/256) outerPositive2N21 outerPositive2N32

private theorem outerPositive2N10 : Covered ⟨⟨2,3⟩,⟨(9445/128),(7205/64)⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/800) outerPositive2N11 outerPositive2N20

private theorem outerPositive2N53 : Covered ⟨⟨2,3⟩,⟨(9445/128),(23855/256)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (42745/512) outerPositive2N54 outerPositive2N55

private theorem outerPositive2N52 : Covered ⟨⟨2,3⟩,⟨(9445/128),(7205/64)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (23855/256) outerPositive2N53 outerPositive2N56

private theorem outerPositive2N51 : Covered ⟨⟨2,3⟩,⟨(9445/128),(7205/64)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (51/800) outerPositive2N52 outerPositive2N57

private theorem outerPositive2N9 : Covered ⟨⟨2,3⟩,⟨(9445/128),(7205/64)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/400) outerPositive2N10 outerPositive2N51

private theorem outerPositive2N7 : Covered ⟨⟨2,3⟩,⟨35,(7205/64)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (9445/128) outerPositive2N8 outerPositive2N9

private theorem outerPositive2N63 : Covered ⟨⟨2,3⟩,⟨(7205/64),(33785/256)⟩,⟨0,(17/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (17/1600) outerPositive2N64 outerPositive2N65

private theorem outerPositive2N66 : Covered ⟨⟨2,3⟩,⟨(33785/256),(19375/128)⟩,⟨0,(17/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (17/1600) outerPositive2N67 outerPositive2N68

private theorem outerPositive2N62 : Covered ⟨⟨2,3⟩,⟨(7205/64),(19375/128)⟩,⟨0,(17/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (33785/256) outerPositive2N63 outerPositive2N66

private theorem outerPositive2N61 : Covered ⟨⟨2,3⟩,⟨(7205/64),(19375/128)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive2N62 outerPositive2N69

private theorem outerPositive2N71 : Covered ⟨⟨2,3⟩,⟨(19375/128),(6085/32)⟩,⟨0,(17/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (17/1600) outerPositive2N72 outerPositive2N73

private theorem outerPositive2N70 : Covered ⟨⟨2,3⟩,⟨(19375/128),(6085/32)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive2N71 outerPositive2N74

private theorem outerPositive2N60 : Covered ⟨⟨2,3⟩,⟨(7205/64),(6085/32)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (19375/128) outerPositive2N61 outerPositive2N70

private theorem outerPositive2N79 : Covered ⟨⟨2,3⟩,⟨(7205/64),(33785/256)⟩,⟨(17/800),(51/1600)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (62605/512) outerPositive2N80 outerPositive2N81

private theorem outerPositive2N78 : Covered ⟨⟨2,3⟩,⟨(7205/64),(33785/256)⟩,⟨(17/800),(51/1600)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive2N79 outerPositive2N82

private theorem outerPositive2N84 : Covered ⟨⟨2,3⟩,⟨(7205/64),(62605/512)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (119/3200) outerPositive2N85 outerPositive2N86

private theorem outerPositive2N83 : Covered ⟨⟨2,3⟩,⟨(7205/64),(33785/256)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (62605/512) outerPositive2N84 outerPositive2N87

private theorem outerPositive2N77 : Covered ⟨⟨2,3⟩,⟨(7205/64),(33785/256)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (51/1600) outerPositive2N78 outerPositive2N83

private theorem outerPositive2N90 : Covered ⟨⟨2,3⟩,⟨(33785/256),(19375/128)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (5/2) outerPositive2N91 outerPositive2N92

private theorem outerPositive2N88 : Covered ⟨⟨2,3⟩,⟨(33785/256),(19375/128)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (51/1600) outerPositive2N89 outerPositive2N90

private theorem outerPositive2N76 : Covered ⟨⟨2,3⟩,⟨(7205/64),(19375/128)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (33785/256) outerPositive2N77 outerPositive2N88

private theorem outerPositive2N95 : Covered ⟨⟨2,3⟩,⟨(19375/128),(6085/32)⟩,⟨(17/800),(51/1600)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (43715/256) outerPositive2N96 outerPositive2N97

private theorem outerPositive2N94 : Covered ⟨⟨2,3⟩,⟨(19375/128),(6085/32)⟩,⟨(17/800),(51/1600)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive2N95 outerPositive2N98

private theorem outerPositive2N99 : Covered ⟨⟨2,3⟩,⟨(19375/128),(6085/32)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (43715/256) outerPositive2N100 outerPositive2N101

private theorem outerPositive2N93 : Covered ⟨⟨2,3⟩,⟨(19375/128),(6085/32)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (51/1600) outerPositive2N94 outerPositive2N99

private theorem outerPositive2N75 : Covered ⟨⟨2,3⟩,⟨(7205/64),(6085/32)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (19375/128) outerPositive2N76 outerPositive2N93

private theorem outerPositive2N59 : Covered ⟨⟨2,3⟩,⟨(7205/64),(6085/32)⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/800) outerPositive2N60 outerPositive2N75

private theorem outerPositive2N104 : Covered ⟨⟨2,3⟩,⟨(7205/64),(19375/128)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (33785/256) outerPositive2N105 outerPositive2N106

private theorem outerPositive2N107 : Covered ⟨⟨2,3⟩,⟨(19375/128),(6085/32)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (43715/256) outerPositive2N108 outerPositive2N109

private theorem outerPositive2N103 : Covered ⟨⟨2,3⟩,⟨(7205/64),(6085/32)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (19375/128) outerPositive2N104 outerPositive2N107

private theorem outerPositive2N102 : Covered ⟨⟨2,3⟩,⟨(7205/64),(6085/32)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (51/800) outerPositive2N103 outerPositive2N110

private theorem outerPositive2N58 : Covered ⟨⟨2,3⟩,⟨(7205/64),(6085/32)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/400) outerPositive2N59 outerPositive2N102

private theorem outerPositive2N6 : Covered ⟨⟨2,3⟩,⟨35,(6085/32)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (7205/64) outerPositive2N7 outerPositive2N58

private theorem outerPositive2N117 : Covered ⟨⟨2,3⟩,⟨(6085/32),(17135/64)⟩,⟨(17/1600),(17/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (29305/128) outerPositive2N118 outerPositive2N119

private theorem outerPositive2N115 : Covered ⟨⟨2,3⟩,⟨(6085/32),(17135/64)⟩,⟨0,(17/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (17/1600) outerPositive2N116 outerPositive2N117

private theorem outerPositive2N114 : Covered ⟨⟨2,3⟩,⟨(6085/32),(17135/64)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive2N115 outerPositive2N120

private theorem outerPositive2N122 : Covered ⟨⟨2,3⟩,⟨(17135/64),(5525/16)⟩,⟨0,(17/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (17/1600) outerPositive2N123 outerPositive2N124

private theorem outerPositive2N121 : Covered ⟨⟨2,3⟩,⟨(17135/64),(5525/16)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive2N122 outerPositive2N125

private theorem outerPositive2N113 : Covered ⟨⟨2,3⟩,⟨(6085/32),(5525/16)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (17135/64) outerPositive2N114 outerPositive2N121

private theorem outerPositive2N128 : Covered ⟨⟨2,3⟩,⟨(6085/32),(29305/128)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (51/1600) outerPositive2N129 outerPositive2N130

private theorem outerPositive2N131 : Covered ⟨⟨2,3⟩,⟨(29305/128),(17135/64)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (51/1600) outerPositive2N132 outerPositive2N133

private theorem outerPositive2N127 : Covered ⟨⟨2,3⟩,⟨(6085/32),(17135/64)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (29305/128) outerPositive2N128 outerPositive2N131

private theorem outerPositive2N134 : Covered ⟨⟨2,3⟩,⟨(17135/64),(5525/16)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (51/1600) outerPositive2N135 outerPositive2N136

private theorem outerPositive2N126 : Covered ⟨⟨2,3⟩,⟨(6085/32),(5525/16)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (17135/64) outerPositive2N127 outerPositive2N134

private theorem outerPositive2N112 : Covered ⟨⟨2,3⟩,⟨(6085/32),(5525/16)⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/800) outerPositive2N113 outerPositive2N126

private theorem outerPositive2N139 : Covered ⟨⟨2,3⟩,⟨(6085/32),(17135/64)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (29305/128) outerPositive2N140 outerPositive2N141

private theorem outerPositive2N138 : Covered ⟨⟨2,3⟩,⟨(6085/32),(17135/64)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (51/800) outerPositive2N139 outerPositive2N142

private theorem outerPositive2N143 : Covered ⟨⟨2,3⟩,⟨(17135/64),(5525/16)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (39235/128) outerPositive2N144 outerPositive2N145

private theorem outerPositive2N137 : Covered ⟨⟨2,3⟩,⟨(6085/32),(5525/16)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (17135/64) outerPositive2N138 outerPositive2N143

private theorem outerPositive2N111 : Covered ⟨⟨2,3⟩,⟨(6085/32),(5525/16)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/400) outerPositive2N112 outerPositive2N137

private theorem outerPositive2N5 : Covered ⟨⟨2,3⟩,⟨35,(5525/16)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (6085/32) outerPositive2N6 outerPositive2N111

private theorem outerPositive2N152 : Covered ⟨⟨2,3⟩,⟨(5525/16),(16015/32)⟩,⟨(17/1600),(17/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (27065/64) outerPositive2N153 outerPositive2N154

private theorem outerPositive2N151 : Covered ⟨⟨2,3⟩,⟨(5525/16),(16015/32)⟩,⟨(17/1600),(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive2N152 outerPositive2N155

private theorem outerPositive2N149 : Covered ⟨⟨2,3⟩,⟨(5525/16),(16015/32)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/1600) outerPositive2N150 outerPositive2N151

private theorem outerPositive2N156 : Covered ⟨⟨2,3⟩,⟨(16015/32),(5245/8)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/1600) outerPositive2N157 outerPositive2N158

private theorem outerPositive2N148 : Covered ⟨⟨2,3⟩,⟨(5525/16),(5245/8)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (16015/32) outerPositive2N149 outerPositive2N156

private theorem outerPositive2N160 : Covered ⟨⟨2,3⟩,⟨(5525/16),(16015/32)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (27065/64) outerPositive2N161 outerPositive2N162

private theorem outerPositive2N159 : Covered ⟨⟨2,3⟩,⟨(5525/16),(5245/8)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (16015/32) outerPositive2N160 outerPositive2N163

private theorem outerPositive2N147 : Covered ⟨⟨2,3⟩,⟨(5525/16),(5245/8)⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/800) outerPositive2N148 outerPositive2N159

private theorem outerPositive2N165 : Covered ⟨⟨2,3⟩,⟨(5525/16),(16015/32)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (51/800) outerPositive2N166 outerPositive2N167

private theorem outerPositive2N164 : Covered ⟨⟨2,3⟩,⟨(5525/16),(5245/8)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (16015/32) outerPositive2N165 outerPositive2N168

private theorem outerPositive2N146 : Covered ⟨⟨2,3⟩,⟨(5525/16),(5245/8)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/400) outerPositive2N147 outerPositive2N164

private theorem outerPositive2N4 : Covered ⟨⟨2,3⟩,⟨35,(5245/8)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (5525/16) outerPositive2N5 outerPositive2N146

private theorem outerPositive2N172 : Covered ⟨⟨2,3⟩,⟨(5245/8),(15455/16)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/1600) outerPositive2N173 outerPositive2N174

private theorem outerPositive2N175 : Covered ⟨⟨2,3⟩,⟨(15455/16),(5105/4)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/1600) outerPositive2N176 outerPositive2N177

private theorem outerPositive2N171 : Covered ⟨⟨2,3⟩,⟨(5245/8),(5105/4)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (15455/16) outerPositive2N172 outerPositive2N175

private theorem outerPositive2N178 : Covered ⟨⟨2,3⟩,⟨(5245/8),(5105/4)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (15455/16) outerPositive2N179 outerPositive2N180

private theorem outerPositive2N170 : Covered ⟨⟨2,3⟩,⟨(5245/8),(5105/4)⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/800) outerPositive2N171 outerPositive2N178

private theorem outerPositive2N181 : Covered ⟨⟨2,3⟩,⟨(5245/8),(5105/4)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (15455/16) outerPositive2N182 outerPositive2N183

private theorem outerPositive2N169 : Covered ⟨⟨2,3⟩,⟨(5245/8),(5105/4)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/400) outerPositive2N170 outerPositive2N181

private theorem outerPositive2N3 : Covered ⟨⟨2,3⟩,⟨35,(5105/4)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (5245/8) outerPositive2N4 outerPositive2N169

private theorem outerPositive2N187 : Covered ⟨⟨2,3⟩,⟨(5105/4),(5035/2)⟩,⟨0,(17/1600)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (15175/8) outerPositive2N188 outerPositive2N189

private theorem outerPositive2N186 : Covered ⟨⟨2,3⟩,⟨(5105/4),(5035/2)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/1600) outerPositive2N187 outerPositive2N190

private theorem outerPositive2N185 : Covered ⟨⟨2,3⟩,⟨(5105/4),(5035/2)⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/800) outerPositive2N186 outerPositive2N191

private theorem outerPositive2N184 : Covered ⟨⟨2,3⟩,⟨(5105/4),(5035/2)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/400) outerPositive2N185 outerPositive2N192

private theorem outerPositive2N2 : Covered ⟨⟨2,3⟩,⟨35,(5035/2)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (5105/4) outerPositive2N3 outerPositive2N184

private theorem outerPositive2N195 : Covered ⟨⟨2,3⟩,⟨(5035/2),5000⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/1600) outerPositive2N196 outerPositive2N197

private theorem outerPositive2N194 : Covered ⟨⟨2,3⟩,⟨(5035/2),5000⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/800) outerPositive2N195 outerPositive2N198

private theorem outerPositive2N193 : Covered ⟨⟨2,3⟩,⟨(5035/2),5000⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/400) outerPositive2N194 outerPositive2N199

private theorem outerPositive2N1 : Covered ⟨⟨2,3⟩,⟨35,5000⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (5035/2) outerPositive2N2 outerPositive2N193

theorem radius2Covered : Covered ⟨⟨2,3⟩,⟨35,5000⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ := outerPositive2N1

end Borcea.OuterPositive
