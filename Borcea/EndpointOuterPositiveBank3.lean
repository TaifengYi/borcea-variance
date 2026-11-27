import Borcea.EndpointOuterPositiveBank3N1
import Borcea.EndpointOuterPositiveBank3N2
import Borcea.EndpointOuterPositiveBank3N3
import Borcea.EndpointOuterPositiveBank3N4

namespace Borcea.OuterPositive

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private theorem outerPositive3N24 : Covered ⟨⟨(15/4),4⟩,⟨(70595/1024),(9445/128)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (146155/2048) outerPositive3N25 outerPositive3N26

private theorem outerPositive3N22 : Covered ⟨⟨(15/4),4⟩,⟨(70595/1024),(9445/128)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (51/1600) outerPositive3N23 outerPositive3N24

private theorem outerPositive3N21 : Covered ⟨⟨(15/4),4⟩,⟨(70595/1024),(9445/128)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive3N22 outerPositive3N27

private theorem outerPositive3N19 : Covered ⟨⟨(15/4),4⟩,⟨(70595/1024),(9445/128)⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/800) outerPositive3N20 outerPositive3N21

private theorem outerPositive3N17 : Covered ⟨⟨(7/2),4⟩,⟨(70595/1024),(9445/128)⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (15/4) outerPositive3N18 outerPositive3N19

private theorem outerPositive3N15 : Covered ⟨⟨3,4⟩,⟨(70595/1024),(9445/128)⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (7/2) outerPositive3N16 outerPositive3N17

private theorem outerPositive3N13 : Covered ⟨⟨3,4⟩,⟨(32815/512),(9445/128)⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (70595/1024) outerPositive3N14 outerPositive3N15

private theorem outerPositive3N11 : Covered ⟨⟨3,4⟩,⟨(13925/256),(9445/128)⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (32815/512) outerPositive3N12 outerPositive3N13

private theorem outerPositive3N37 : Covered ⟨⟨(7/2),4⟩,⟨(70595/1024),(9445/128)⟩,⟨(17/400),(153/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (15/4) outerPositive3N38 outerPositive3N39

private theorem outerPositive3N36 : Covered ⟨⟨(7/2),4⟩,⟨(70595/1024),(9445/128)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (153/3200) outerPositive3N37 outerPositive3N40

private theorem outerPositive3N34 : Covered ⟨⟨(7/2),4⟩,⟨(32815/512),(9445/128)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (70595/1024) outerPositive3N35 outerPositive3N36

private theorem outerPositive3N32 : Covered ⟨⟨3,4⟩,⟨(32815/512),(9445/128)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (7/2) outerPositive3N33 outerPositive3N34

private theorem outerPositive3N31 : Covered ⟨⟨3,4⟩,⟨(32815/512),(9445/128)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/320) outerPositive3N32 outerPositive3N41

private theorem outerPositive3N29 : Covered ⟨⟨3,4⟩,⟨(13925/256),(9445/128)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (32815/512) outerPositive3N30 outerPositive3N31

private theorem outerPositive3N28 : Covered ⟨⟨3,4⟩,⟨(13925/256),(9445/128)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (51/800) outerPositive3N29 outerPositive3N42

private theorem outerPositive3N10 : Covered ⟨⟨3,4⟩,⟨(13925/256),(9445/128)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/400) outerPositive3N11 outerPositive3N28

private theorem outerPositive3N8 : Covered ⟨⟨3,4⟩,⟨35,(9445/128)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (13925/256) outerPositive3N9 outerPositive3N10

private theorem outerPositive3N50 : Covered ⟨⟨3,4⟩,⟨(9445/128),(23855/256)⟩,⟨(17/1600),(17/800)⟩,⟨0,(23/400)⟩⟩ :=
  splitW (42745/512) outerPositive3N51 outerPositive3N52

private theorem outerPositive3N48 : Covered ⟨⟨3,4⟩,⟨(9445/128),(23855/256)⟩,⟨0,(17/800)⟩,⟨0,(23/400)⟩⟩ :=
  splitR (17/1600) outerPositive3N49 outerPositive3N50

private theorem outerPositive3N53 : Covered ⟨⟨3,4⟩,⟨(23855/256),(7205/64)⟩,⟨0,(17/800)⟩,⟨0,(23/400)⟩⟩ :=
  splitR (17/1600) outerPositive3N54 outerPositive3N55

private theorem outerPositive3N47 : Covered ⟨⟨3,4⟩,⟨(9445/128),(7205/64)⟩,⟨0,(17/800)⟩,⟨0,(23/400)⟩⟩ :=
  splitW (23855/256) outerPositive3N48 outerPositive3N53

private theorem outerPositive3N46 : Covered ⟨⟨3,4⟩,⟨(9445/128),(7205/64)⟩,⟨0,(17/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive3N47 outerPositive3N56

private theorem outerPositive3N45 : Covered ⟨⟨3,4⟩,⟨(9445/128),(7205/64)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive3N46 outerPositive3N57

private theorem outerPositive3N62 : Covered ⟨⟨3,4⟩,⟨(9445/128),(42745/512)⟩,⟨(17/800),(51/1600)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (80525/1024) outerPositive3N63 outerPositive3N64

private theorem outerPositive3N66 : Covered ⟨⟨3,4⟩,⟨(9445/128),(80525/1024)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitA (7/2) outerPositive3N67 outerPositive3N68

private theorem outerPositive3N69 : Covered ⟨⟨3,4⟩,⟨(80525/1024),(42745/512)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (119/3200) outerPositive3N70 outerPositive3N71

private theorem outerPositive3N65 : Covered ⟨⟨3,4⟩,⟨(9445/128),(42745/512)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (80525/1024) outerPositive3N66 outerPositive3N69

private theorem outerPositive3N61 : Covered ⟨⟨3,4⟩,⟨(9445/128),(42745/512)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (51/1600) outerPositive3N62 outerPositive3N65

private theorem outerPositive3N74 : Covered ⟨⟨3,4⟩,⟨(42745/512),(23855/256)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (119/3200) outerPositive3N75 outerPositive3N76

private theorem outerPositive3N72 : Covered ⟨⟨3,4⟩,⟨(42745/512),(23855/256)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (51/1600) outerPositive3N73 outerPositive3N74

private theorem outerPositive3N60 : Covered ⟨⟨3,4⟩,⟨(9445/128),(23855/256)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (42745/512) outerPositive3N61 outerPositive3N72

private theorem outerPositive3N78 : Covered ⟨⟨3,4⟩,⟨(23855/256),(7205/64)⟩,⟨(17/800),(51/1600)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (52675/512) outerPositive3N79 outerPositive3N80

private theorem outerPositive3N81 : Covered ⟨⟨3,4⟩,⟨(23855/256),(7205/64)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (52675/512) outerPositive3N82 outerPositive3N83

private theorem outerPositive3N77 : Covered ⟨⟨3,4⟩,⟨(23855/256),(7205/64)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (51/1600) outerPositive3N78 outerPositive3N81

private theorem outerPositive3N59 : Covered ⟨⟨3,4⟩,⟨(9445/128),(7205/64)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (23855/256) outerPositive3N60 outerPositive3N77

private theorem outerPositive3N58 : Covered ⟨⟨3,4⟩,⟨(9445/128),(7205/64)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive3N59 outerPositive3N84

private theorem outerPositive3N44 : Covered ⟨⟨3,4⟩,⟨(9445/128),(7205/64)⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/800) outerPositive3N45 outerPositive3N58

private theorem outerPositive3N92 : Covered ⟨⟨(7/2),4⟩,⟨(9445/128),(42745/512)⟩,⟨(17/400),(153/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (80525/1024) outerPositive3N93 outerPositive3N94

private theorem outerPositive3N91 : Covered ⟨⟨(7/2),4⟩,⟨(9445/128),(42745/512)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (153/3200) outerPositive3N92 outerPositive3N95

private theorem outerPositive3N89 : Covered ⟨⟨3,4⟩,⟨(9445/128),(42745/512)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (7/2) outerPositive3N90 outerPositive3N91

private theorem outerPositive3N97 : Covered ⟨⟨3,4⟩,⟨(42745/512),(23855/256)⟩,⟨(17/400),(153/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (7/2) outerPositive3N98 outerPositive3N99

private theorem outerPositive3N96 : Covered ⟨⟨3,4⟩,⟨(42745/512),(23855/256)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (153/3200) outerPositive3N97 outerPositive3N100

private theorem outerPositive3N88 : Covered ⟨⟨3,4⟩,⟨(9445/128),(23855/256)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (42745/512) outerPositive3N89 outerPositive3N96

private theorem outerPositive3N101 : Covered ⟨⟨3,4⟩,⟨(9445/128),(23855/256)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (42745/512) outerPositive3N102 outerPositive3N103

private theorem outerPositive3N87 : Covered ⟨⟨3,4⟩,⟨(9445/128),(23855/256)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/320) outerPositive3N88 outerPositive3N101

private theorem outerPositive3N106 : Covered ⟨⟨3,4⟩,⟨(23855/256),(52675/512)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (7/2) outerPositive3N107 outerPositive3N108

private theorem outerPositive3N105 : Covered ⟨⟨3,4⟩,⟨(23855/256),(7205/64)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (52675/512) outerPositive3N106 outerPositive3N109

private theorem outerPositive3N104 : Covered ⟨⟨3,4⟩,⟨(23855/256),(7205/64)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/320) outerPositive3N105 outerPositive3N110

private theorem outerPositive3N86 : Covered ⟨⟨3,4⟩,⟨(9445/128),(7205/64)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (23855/256) outerPositive3N87 outerPositive3N104

private theorem outerPositive3N111 : Covered ⟨⟨3,4⟩,⟨(9445/128),(7205/64)⟩,⟨(51/800),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (23855/256) outerPositive3N112 outerPositive3N113

private theorem outerPositive3N85 : Covered ⟨⟨3,4⟩,⟨(9445/128),(7205/64)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (51/800) outerPositive3N86 outerPositive3N111

private theorem outerPositive3N43 : Covered ⟨⟨3,4⟩,⟨(9445/128),(7205/64)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/400) outerPositive3N44 outerPositive3N85

private theorem outerPositive3N7 : Covered ⟨⟨3,4⟩,⟨35,(7205/64)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (9445/128) outerPositive3N8 outerPositive3N43

private theorem outerPositive3N121 : Covered ⟨⟨3,4⟩,⟨(7205/64),(19375/128)⟩,⟨(17/1600),(17/800)⟩,⟨0,(23/400)⟩⟩ :=
  splitW (33785/256) outerPositive3N122 outerPositive3N123

private theorem outerPositive3N119 : Covered ⟨⟨3,4⟩,⟨(7205/64),(19375/128)⟩,⟨0,(17/800)⟩,⟨0,(23/400)⟩⟩ :=
  splitR (17/1600) outerPositive3N120 outerPositive3N121

private theorem outerPositive3N118 : Covered ⟨⟨3,4⟩,⟨(7205/64),(19375/128)⟩,⟨0,(17/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive3N119 outerPositive3N124

private theorem outerPositive3N117 : Covered ⟨⟨3,4⟩,⟨(7205/64),(19375/128)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive3N118 outerPositive3N125

private theorem outerPositive3N128 : Covered ⟨⟨3,4⟩,⟨(19375/128),(6085/32)⟩,⟨0,(17/800)⟩,⟨0,(23/400)⟩⟩ :=
  splitR (17/1600) outerPositive3N129 outerPositive3N130

private theorem outerPositive3N127 : Covered ⟨⟨3,4⟩,⟨(19375/128),(6085/32)⟩,⟨0,(17/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive3N128 outerPositive3N131

private theorem outerPositive3N126 : Covered ⟨⟨3,4⟩,⟨(19375/128),(6085/32)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive3N127 outerPositive3N132

private theorem outerPositive3N116 : Covered ⟨⟨3,4⟩,⟨(7205/64),(6085/32)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (19375/128) outerPositive3N117 outerPositive3N126

private theorem outerPositive3N136 : Covered ⟨⟨3,4⟩,⟨(7205/64),(33785/256)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (51/1600) outerPositive3N137 outerPositive3N138

private theorem outerPositive3N139 : Covered ⟨⟨3,4⟩,⟨(33785/256),(19375/128)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (51/1600) outerPositive3N140 outerPositive3N141

private theorem outerPositive3N135 : Covered ⟨⟨3,4⟩,⟨(7205/64),(19375/128)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (33785/256) outerPositive3N136 outerPositive3N139

private theorem outerPositive3N134 : Covered ⟨⟨3,4⟩,⟨(7205/64),(19375/128)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive3N135 outerPositive3N142

private theorem outerPositive3N144 : Covered ⟨⟨3,4⟩,⟨(19375/128),(6085/32)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (51/1600) outerPositive3N145 outerPositive3N146

private theorem outerPositive3N143 : Covered ⟨⟨3,4⟩,⟨(19375/128),(6085/32)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive3N144 outerPositive3N147

private theorem outerPositive3N133 : Covered ⟨⟨3,4⟩,⟨(7205/64),(6085/32)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (19375/128) outerPositive3N134 outerPositive3N143

private theorem outerPositive3N115 : Covered ⟨⟨3,4⟩,⟨(7205/64),(6085/32)⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/800) outerPositive3N116 outerPositive3N133

private theorem outerPositive3N151 : Covered ⟨⟨3,4⟩,⟨(7205/64),(33785/256)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/320) outerPositive3N152 outerPositive3N153

private theorem outerPositive3N154 : Covered ⟨⟨3,4⟩,⟨(33785/256),(19375/128)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/320) outerPositive3N155 outerPositive3N156

private theorem outerPositive3N150 : Covered ⟨⟨3,4⟩,⟨(7205/64),(19375/128)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (33785/256) outerPositive3N151 outerPositive3N154

private theorem outerPositive3N157 : Covered ⟨⟨3,4⟩,⟨(19375/128),(6085/32)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/320) outerPositive3N158 outerPositive3N159

private theorem outerPositive3N149 : Covered ⟨⟨3,4⟩,⟨(7205/64),(6085/32)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (19375/128) outerPositive3N150 outerPositive3N157

private theorem outerPositive3N160 : Covered ⟨⟨3,4⟩,⟨(7205/64),(6085/32)⟩,⟨(51/800),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (19375/128) outerPositive3N161 outerPositive3N162

private theorem outerPositive3N148 : Covered ⟨⟨3,4⟩,⟨(7205/64),(6085/32)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (51/800) outerPositive3N149 outerPositive3N160

private theorem outerPositive3N114 : Covered ⟨⟨3,4⟩,⟨(7205/64),(6085/32)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/400) outerPositive3N115 outerPositive3N148

private theorem outerPositive3N6 : Covered ⟨⟨3,4⟩,⟨35,(6085/32)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (7205/64) outerPositive3N7 outerPositive3N114

private theorem outerPositive3N168 : Covered ⟨⟨3,4⟩,⟨(6085/32),(17135/64)⟩,⟨0,(17/800)⟩,⟨0,(23/400)⟩⟩ :=
  splitR (17/1600) outerPositive3N169 outerPositive3N170

private theorem outerPositive3N167 : Covered ⟨⟨3,4⟩,⟨(6085/32),(17135/64)⟩,⟨0,(17/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive3N168 outerPositive3N171

private theorem outerPositive3N166 : Covered ⟨⟨3,4⟩,⟨(6085/32),(17135/64)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive3N167 outerPositive3N172

private theorem outerPositive3N165 : Covered ⟨⟨3,4⟩,⟨(6085/32),(5525/16)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (17135/64) outerPositive3N166 outerPositive3N173

private theorem outerPositive3N176 : Covered ⟨⟨3,4⟩,⟨(6085/32),(17135/64)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (29305/128) outerPositive3N177 outerPositive3N178

private theorem outerPositive3N175 : Covered ⟨⟨3,4⟩,⟨(6085/32),(17135/64)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive3N176 outerPositive3N179

private theorem outerPositive3N174 : Covered ⟨⟨3,4⟩,⟨(6085/32),(5525/16)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (17135/64) outerPositive3N175 outerPositive3N180

private theorem outerPositive3N164 : Covered ⟨⟨3,4⟩,⟨(6085/32),(5525/16)⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/800) outerPositive3N165 outerPositive3N174

private theorem outerPositive3N183 : Covered ⟨⟨3,4⟩,⟨(6085/32),(17135/64)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (29305/128) outerPositive3N184 outerPositive3N185

private theorem outerPositive3N182 : Covered ⟨⟨3,4⟩,⟨(6085/32),(17135/64)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (51/800) outerPositive3N183 outerPositive3N186

private theorem outerPositive3N187 : Covered ⟨⟨3,4⟩,⟨(17135/64),(5525/16)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (51/800) outerPositive3N188 outerPositive3N189

private theorem outerPositive3N181 : Covered ⟨⟨3,4⟩,⟨(6085/32),(5525/16)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (17135/64) outerPositive3N182 outerPositive3N187

private theorem outerPositive3N163 : Covered ⟨⟨3,4⟩,⟨(6085/32),(5525/16)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/400) outerPositive3N164 outerPositive3N181

private theorem outerPositive3N5 : Covered ⟨⟨3,4⟩,⟨35,(5525/16)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (6085/32) outerPositive3N6 outerPositive3N163

private theorem outerPositive3N193 : Covered ⟨⟨3,4⟩,⟨(5525/16),(16015/32)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/1600) outerPositive3N194 outerPositive3N195

private theorem outerPositive3N192 : Covered ⟨⟨3,4⟩,⟨(5525/16),(5245/8)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (16015/32) outerPositive3N193 outerPositive3N196

private theorem outerPositive3N197 : Covered ⟨⟨3,4⟩,⟨(5525/16),(5245/8)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (16015/32) outerPositive3N198 outerPositive3N199

private theorem outerPositive3N191 : Covered ⟨⟨3,4⟩,⟨(5525/16),(5245/8)⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/800) outerPositive3N192 outerPositive3N197

private theorem outerPositive3N201 : Covered ⟨⟨3,4⟩,⟨(5525/16),(16015/32)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (51/800) outerPositive3N202 outerPositive3N203

private theorem outerPositive3N200 : Covered ⟨⟨3,4⟩,⟨(5525/16),(5245/8)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (16015/32) outerPositive3N201 outerPositive3N204

private theorem outerPositive3N190 : Covered ⟨⟨3,4⟩,⟨(5525/16),(5245/8)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/400) outerPositive3N191 outerPositive3N200

private theorem outerPositive3N4 : Covered ⟨⟨3,4⟩,⟨35,(5245/8)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (5525/16) outerPositive3N5 outerPositive3N190

private theorem outerPositive3N208 : Covered ⟨⟨3,4⟩,⟨(5245/8),(15455/16)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/1600) outerPositive3N209 outerPositive3N210

private theorem outerPositive3N207 : Covered ⟨⟨3,4⟩,⟨(5245/8),(5105/4)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (15455/16) outerPositive3N208 outerPositive3N211

private theorem outerPositive3N212 : Covered ⟨⟨3,4⟩,⟨(5245/8),(5105/4)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (15455/16) outerPositive3N213 outerPositive3N214

private theorem outerPositive3N206 : Covered ⟨⟨3,4⟩,⟨(5245/8),(5105/4)⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/800) outerPositive3N207 outerPositive3N212

private theorem outerPositive3N205 : Covered ⟨⟨3,4⟩,⟨(5245/8),(5105/4)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/400) outerPositive3N206 outerPositive3N215

private theorem outerPositive3N3 : Covered ⟨⟨3,4⟩,⟨35,(5105/4)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (5245/8) outerPositive3N4 outerPositive3N205

private theorem outerPositive3N218 : Covered ⟨⟨3,4⟩,⟨(5105/4),(5035/2)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (15175/8) outerPositive3N219 outerPositive3N220

private theorem outerPositive3N217 : Covered ⟨⟨3,4⟩,⟨(5105/4),(5035/2)⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/800) outerPositive3N218 outerPositive3N221

private theorem outerPositive3N216 : Covered ⟨⟨3,4⟩,⟨(5105/4),(5035/2)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/400) outerPositive3N217 outerPositive3N222

private theorem outerPositive3N2 : Covered ⟨⟨3,4⟩,⟨35,(5035/2)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (5105/4) outerPositive3N3 outerPositive3N216

private theorem outerPositive3N224 : Covered ⟨⟨3,4⟩,⟨(5035/2),5000⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/800) outerPositive3N225 outerPositive3N226

private theorem outerPositive3N223 : Covered ⟨⟨3,4⟩,⟨(5035/2),5000⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/400) outerPositive3N224 outerPositive3N227

private theorem outerPositive3N1 : Covered ⟨⟨3,4⟩,⟨35,5000⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (5035/2) outerPositive3N2 outerPositive3N223

theorem radius3Covered : Covered ⟨⟨3,4⟩,⟨35,5000⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ := outerPositive3N1

end Borcea.OuterPositive
