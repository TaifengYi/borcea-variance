import Borcea.EndpointOuterPositiveBank5N1
import Borcea.EndpointOuterPositiveBank5N2
import Borcea.EndpointOuterPositiveBank5N3
import Borcea.EndpointOuterPositiveBank5N4
import Borcea.EndpointOuterPositiveBank5N5
import Borcea.EndpointOuterPositiveBank5N6
import Borcea.EndpointOuterPositiveBank5N7
import Borcea.EndpointOuterPositiveBank5N8
import Borcea.EndpointOuterPositiveBank5N9
import Borcea.EndpointOuterPositiveBank5N10
import Borcea.EndpointOuterPositiveBank5N11
import Borcea.EndpointOuterPositiveBank5N12
import Borcea.EndpointOuterPositiveBank5N13
import Borcea.EndpointOuterPositiveBank5N14
import Borcea.EndpointOuterPositiveBank5N15
import Borcea.EndpointOuterPositiveBank5N16
import Borcea.EndpointOuterPositiveBank5N17
import Borcea.EndpointOuterPositiveBank5N18
import Borcea.EndpointOuterPositiveBank5N19
import Borcea.EndpointOuterPositiveBank5N20
import Borcea.EndpointOuterPositiveBank5N21
import Borcea.EndpointOuterPositiveBank5N22
import Borcea.EndpointOuterPositiveBank5N23
import Borcea.EndpointOuterPositiveBank5N24
import Borcea.EndpointOuterPositiveBank5N25
import Borcea.EndpointOuterPositiveBank5N26
import Borcea.EndpointOuterPositiveBank5N27
import Borcea.EndpointOuterPositiveBank5N28
import Borcea.EndpointOuterPositiveBank5N29
import Borcea.EndpointOuterPositiveBank5N30
import Borcea.EndpointOuterPositiveBank5N31
import Borcea.EndpointOuterPositiveBank5N32
import Borcea.EndpointOuterPositiveBank5N33

namespace Borcea.OuterPositive

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private theorem outerPositive5N19 : Covered ⟨⟨5,6⟩,⟨(22885/512),(13925/256)⟩,⟨(51/3200),(17/800)⟩,⟨0,(23/400)⟩⟩ :=
  splitW (50735/1024) outerPositive5N20 outerPositive5N21

private theorem outerPositive5N18 : Covered ⟨⟨5,6⟩,⟨(22885/512),(13925/256)⟩,⟨(51/3200),(17/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N19 outerPositive5N22

private theorem outerPositive5N16 : Covered ⟨⟨5,6⟩,⟨(22885/512),(13925/256)⟩,⟨(17/1600),(17/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (51/3200) outerPositive5N17 outerPositive5N18

private theorem outerPositive5N14 : Covered ⟨⟨5,6⟩,⟨(22885/512),(13925/256)⟩,⟨0,(17/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (17/1600) outerPositive5N15 outerPositive5N16

private theorem outerPositive5N29 : Covered ⟨⟨(11/2),6⟩,⟨(96505/2048),(50735/1024)⟩,⟨(17/800),(51/1600)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (17/640) outerPositive5N30 outerPositive5N31

private theorem outerPositive5N27 : Covered ⟨⟨(11/2),6⟩,⟨(22885/512),(50735/1024)⟩,⟨(17/800),(51/1600)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (96505/2048) outerPositive5N28 outerPositive5N29

private theorem outerPositive5N35 : Covered ⟨⟨(11/2),6⟩,⟨(96505/2048),(50735/1024)⟩,⟨(51/1600),(119/3200)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (197975/4096) outerPositive5N36 outerPositive5N37

private theorem outerPositive5N42 : Covered ⟨⟨(23/4),6⟩,⟨(197975/4096),(50735/1024)⟩,⟨(119/3200),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (51/1280) outerPositive5N43 outerPositive5N44

private theorem outerPositive5N40 : Covered ⟨⟨(11/2),6⟩,⟨(197975/4096),(50735/1024)⟩,⟨(119/3200),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitA (23/4) outerPositive5N41 outerPositive5N42

private theorem outerPositive5N38 : Covered ⟨⟨(11/2),6⟩,⟨(96505/2048),(50735/1024)⟩,⟨(119/3200),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (197975/4096) outerPositive5N39 outerPositive5N40

private theorem outerPositive5N34 : Covered ⟨⟨(11/2),6⟩,⟨(96505/2048),(50735/1024)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (119/3200) outerPositive5N35 outerPositive5N38

private theorem outerPositive5N32 : Covered ⟨⟨(11/2),6⟩,⟨(22885/512),(50735/1024)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (96505/2048) outerPositive5N33 outerPositive5N34

private theorem outerPositive5N26 : Covered ⟨⟨(11/2),6⟩,⟨(22885/512),(50735/1024)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (51/1600) outerPositive5N27 outerPositive5N32

private theorem outerPositive5N24 : Covered ⟨⟨5,6⟩,⟨(22885/512),(50735/1024)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitA (11/2) outerPositive5N25 outerPositive5N26

private theorem outerPositive5N48 : Covered ⟨⟨5,6⟩,⟨(50735/1024),(13925/256)⟩,⟨(17/640),(51/1600)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (106435/2048) outerPositive5N49 outerPositive5N50

private theorem outerPositive5N46 : Covered ⟨⟨5,6⟩,⟨(50735/1024),(13925/256)⟩,⟨(17/800),(51/1600)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (17/640) outerPositive5N47 outerPositive5N48

private theorem outerPositive5N55 : Covered ⟨⟨(11/2),6⟩,⟨(50735/1024),(106435/2048)⟩,⟨(51/1600),(119/3200)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (207905/4096) outerPositive5N56 outerPositive5N57

private theorem outerPositive5N61 : Covered ⟨⟨(11/2),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(119/3200),(17/400)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitA (23/4) outerPositive5N62 outerPositive5N63

private theorem outerPositive5N60 : Covered ⟨⟨(11/2),6⟩,⟨(50735/1024),(106435/2048)⟩,⟨(119/3200),(17/400)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitW (207905/4096) outerPositive5N61 outerPositive5N64

private theorem outerPositive5N58 : Covered ⟨⟨(11/2),6⟩,⟨(50735/1024),(106435/2048)⟩,⟨(119/3200),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N59 outerPositive5N60

private theorem outerPositive5N54 : Covered ⟨⟨(11/2),6⟩,⟨(50735/1024),(106435/2048)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (119/3200) outerPositive5N55 outerPositive5N58

private theorem outerPositive5N52 : Covered ⟨⟨5,6⟩,⟨(50735/1024),(106435/2048)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitA (11/2) outerPositive5N53 outerPositive5N54

private theorem outerPositive5N66 : Covered ⟨⟨5,6⟩,⟨(106435/2048),(13925/256)⟩,⟨(51/1600),(119/3200)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (221/6400) outerPositive5N67 outerPositive5N68

private theorem outerPositive5N72 : Covered ⟨⟨5,6⟩,⟨(106435/2048),(217835/4096)⟩,⟨(119/3200),(17/400)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitA (11/2) outerPositive5N73 outerPositive5N74

private theorem outerPositive5N75 : Covered ⟨⟨5,6⟩,⟨(217835/4096),(13925/256)⟩,⟨(119/3200),(17/400)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitR (51/1280) outerPositive5N76 outerPositive5N77

private theorem outerPositive5N71 : Covered ⟨⟨5,6⟩,⟨(106435/2048),(13925/256)⟩,⟨(119/3200),(17/400)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitW (217835/4096) outerPositive5N72 outerPositive5N75

private theorem outerPositive5N69 : Covered ⟨⟨5,6⟩,⟨(106435/2048),(13925/256)⟩,⟨(119/3200),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N70 outerPositive5N71

private theorem outerPositive5N65 : Covered ⟨⟨5,6⟩,⟨(106435/2048),(13925/256)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (119/3200) outerPositive5N66 outerPositive5N69

private theorem outerPositive5N51 : Covered ⟨⟨5,6⟩,⟨(50735/1024),(13925/256)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (106435/2048) outerPositive5N52 outerPositive5N65

private theorem outerPositive5N45 : Covered ⟨⟨5,6⟩,⟨(50735/1024),(13925/256)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (51/1600) outerPositive5N46 outerPositive5N51

private theorem outerPositive5N23 : Covered ⟨⟨5,6⟩,⟨(22885/512),(13925/256)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (50735/1024) outerPositive5N24 outerPositive5N45

private theorem outerPositive5N13 : Covered ⟨⟨5,6⟩,⟨(22885/512),(13925/256)⟩,⟨0,(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (17/800) outerPositive5N14 outerPositive5N23

private theorem outerPositive5N12 : Covered ⟨⟨5,6⟩,⟨(22885/512),(13925/256)⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N13 outerPositive5N78

private theorem outerPositive5N10 : Covered ⟨⟨5,6⟩,⟨35,(13925/256)⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (22885/512) outerPositive5N11 outerPositive5N12

private theorem outerPositive5N91 : Covered ⟨⟨(23/4),6⟩,⟨(86575/2048),(22885/512)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/400)⟩⟩ :=
  splitR (17/320) outerPositive5N92 outerPositive5N93

private theorem outerPositive5N95 : Covered ⟨⟨(23/4),6⟩,⟨(86575/2048),(22885/512)⟩,⟨(51/800),(119/1600)⟩,⟨0,(23/400)⟩⟩ :=
  splitW (178115/4096) outerPositive5N96 outerPositive5N97

private theorem outerPositive5N94 : Covered ⟨⟨(23/4),6⟩,⟨(86575/2048),(22885/512)⟩,⟨(51/800),(17/200)⟩,⟨0,(23/400)⟩⟩ :=
  splitR (119/1600) outerPositive5N95 outerPositive5N98

private theorem outerPositive5N90 : Covered ⟨⟨(23/4),6⟩,⟨(86575/2048),(22885/512)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/400)⟩⟩ :=
  splitR (51/800) outerPositive5N91 outerPositive5N94

private theorem outerPositive5N89 : Covered ⟨⟨(23/4),6⟩,⟨(86575/2048),(22885/512)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N90 outerPositive5N99

private theorem outerPositive5N88 : Covered ⟨⟨(23/4),6⟩,⟨(86575/2048),(22885/512)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N89 outerPositive5N100

private theorem outerPositive5N86 : Covered ⟨⟨(11/2),6⟩,⟨(86575/2048),(22885/512)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (23/4) outerPositive5N87 outerPositive5N88

private theorem outerPositive5N84 : Covered ⟨⟨5,6⟩,⟨(86575/2048),(22885/512)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (11/2) outerPositive5N85 outerPositive5N86

private theorem outerPositive5N82 : Covered ⟨⟨5,6⟩,⟨(40805/1024),(22885/512)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (86575/2048) outerPositive5N83 outerPositive5N84

private theorem outerPositive5N80 : Covered ⟨⟨5,6⟩,⟨35,(22885/512)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (40805/1024) outerPositive5N81 outerPositive5N82

private theorem outerPositive5N111 : Covered ⟨⟨(23/4),6⟩,⟨(22885/512),(96505/2048)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/400)⟩⟩ :=
  splitW (188045/4096) outerPositive5N112 outerPositive5N113

private theorem outerPositive5N110 : Covered ⟨⟨(23/4),6⟩,⟨(22885/512),(96505/2048)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N111 outerPositive5N114

private theorem outerPositive5N108 : Covered ⟨⟨(11/2),6⟩,⟨(22885/512),(96505/2048)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/200)⟩⟩ :=
  splitA (23/4) outerPositive5N109 outerPositive5N110

private theorem outerPositive5N116 : Covered ⟨⟨(11/2),6⟩,⟨(22885/512),(188045/4096)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitA (23/4) outerPositive5N117 outerPositive5N118

private theorem outerPositive5N123 : Covered ⟨⟨(23/4),6⟩,⟨(188045/4096),(96505/2048)⟩,⟨(187/3200),(51/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (381055/8192) outerPositive5N124 outerPositive5N125

private theorem outerPositive5N121 : Covered ⟨⟨(23/4),6⟩,⟨(188045/4096),(96505/2048)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (187/3200) outerPositive5N122 outerPositive5N123

private theorem outerPositive5N119 : Covered ⟨⟨(11/2),6⟩,⟨(188045/4096),(96505/2048)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitA (23/4) outerPositive5N120 outerPositive5N121

private theorem outerPositive5N115 : Covered ⟨⟨(11/2),6⟩,⟨(22885/512),(96505/2048)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (188045/4096) outerPositive5N116 outerPositive5N119

private theorem outerPositive5N107 : Covered ⟨⟨(11/2),6⟩,⟨(22885/512),(96505/2048)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (17/320) outerPositive5N108 outerPositive5N115

private theorem outerPositive5N106 : Covered ⟨⟨(11/2),6⟩,⟨(22885/512),(96505/2048)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N107 outerPositive5N126

private theorem outerPositive5N104 : Covered ⟨⟨5,6⟩,⟨(22885/512),(96505/2048)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (11/2) outerPositive5N105 outerPositive5N106

private theorem outerPositive5N136 : Covered ⟨⟨(23/4),6⟩,⟨(96505/2048),(197975/4096)⟩,⟨(153/3200),(17/320)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (390985/8192) outerPositive5N137 outerPositive5N138

private theorem outerPositive5N134 : Covered ⟨⟨(23/4),6⟩,⟨(96505/2048),(197975/4096)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (153/3200) outerPositive5N135 outerPositive5N136

private theorem outerPositive5N132 : Covered ⟨⟨(11/2),6⟩,⟨(96505/2048),(197975/4096)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/200)⟩⟩ :=
  splitA (23/4) outerPositive5N133 outerPositive5N134

private theorem outerPositive5N131 : Covered ⟨⟨(11/2),6⟩,⟨(96505/2048),(197975/4096)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N132 outerPositive5N139

private theorem outerPositive5N148 : Covered ⟨⟨(23/4),6⟩,⟨(400915/8192),(50735/1024)⟩,⟨(17/400),(153/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitR (289/6400) outerPositive5N149 outerPositive5N150

private theorem outerPositive5N146 : Covered ⟨⟨(23/4),6⟩,⟨(197975/4096),(50735/1024)⟩,⟨(17/400),(153/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitW (400915/8192) outerPositive5N147 outerPositive5N148

private theorem outerPositive5N144 : Covered ⟨⟨(23/4),6⟩,⟨(197975/4096),(50735/1024)⟩,⟨(17/400),(153/3200)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N145 outerPositive5N146

private theorem outerPositive5N143 : Covered ⟨⟨(23/4),6⟩,⟨(197975/4096),(50735/1024)⟩,⟨(17/400),(153/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N144 outerPositive5N151

private theorem outerPositive5N156 : Covered ⟨⟨(23/4),6⟩,⟨(197975/4096),(400915/8192)⟩,⟨(153/3200),(17/320)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitR (323/6400) outerPositive5N157 outerPositive5N158

private theorem outerPositive5N154 : Covered ⟨⟨(23/4),6⟩,⟨(197975/4096),(400915/8192)⟩,⟨(153/3200),(17/320)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N155 outerPositive5N156

private theorem outerPositive5N153 : Covered ⟨⟨(23/4),6⟩,⟨(197975/4096),(400915/8192)⟩,⟨(153/3200),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N154 outerPositive5N159

private theorem outerPositive5N162 : Covered ⟨⟨(23/4),6⟩,⟨(400915/8192),(50735/1024)⟩,⟨(153/3200),(323/6400)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N163 outerPositive5N164

private theorem outerPositive5N161 : Covered ⟨⟨(23/4),6⟩,⟨(400915/8192),(50735/1024)⟩,⟨(153/3200),(323/6400)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N162 outerPositive5N165

private theorem outerPositive5N171 : Covered ⟨⟨(47/8),6⟩,⟨(400915/8192),(50735/1024)⟩,⟨(323/6400),(17/320)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitJ (69/800) outerPositive5N172 outerPositive5N173

private theorem outerPositive5N169 : Covered ⟨⟨(47/8),6⟩,⟨(400915/8192),(50735/1024)⟩,⟨(323/6400),(17/320)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N170 outerPositive5N171

private theorem outerPositive5N168 : Covered ⟨⟨(47/8),6⟩,⟨(400915/8192),(50735/1024)⟩,⟨(323/6400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N169 outerPositive5N174

private theorem outerPositive5N166 : Covered ⟨⟨(23/4),6⟩,⟨(400915/8192),(50735/1024)⟩,⟨(323/6400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (47/8) outerPositive5N167 outerPositive5N168

private theorem outerPositive5N160 : Covered ⟨⟨(23/4),6⟩,⟨(400915/8192),(50735/1024)⟩,⟨(153/3200),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (323/6400) outerPositive5N161 outerPositive5N166

private theorem outerPositive5N152 : Covered ⟨⟨(23/4),6⟩,⟨(197975/4096),(50735/1024)⟩,⟨(153/3200),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (400915/8192) outerPositive5N153 outerPositive5N160

private theorem outerPositive5N142 : Covered ⟨⟨(23/4),6⟩,⟨(197975/4096),(50735/1024)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (153/3200) outerPositive5N143 outerPositive5N152

private theorem outerPositive5N140 : Covered ⟨⟨(11/2),6⟩,⟨(197975/4096),(50735/1024)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (23/4) outerPositive5N141 outerPositive5N142

private theorem outerPositive5N130 : Covered ⟨⟨(11/2),6⟩,⟨(96505/2048),(50735/1024)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (197975/4096) outerPositive5N131 outerPositive5N140

private theorem outerPositive5N128 : Covered ⟨⟨5,6⟩,⟨(96505/2048),(50735/1024)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (11/2) outerPositive5N129 outerPositive5N130

private theorem outerPositive5N183 : Covered ⟨⟨(11/2),(23/4)⟩,⟨(197975/4096),(50735/1024)⟩,⟨(187/3200),(51/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (400915/8192) outerPositive5N184 outerPositive5N185

private theorem outerPositive5N181 : Covered ⟨⟨(11/2),(23/4)⟩,⟨(197975/4096),(50735/1024)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (187/3200) outerPositive5N182 outerPositive5N183

private theorem outerPositive5N179 : Covered ⟨⟨(11/2),(23/4)⟩,⟨(96505/2048),(50735/1024)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (197975/4096) outerPositive5N180 outerPositive5N181

private theorem outerPositive5N178 : Covered ⟨⟨(11/2),(23/4)⟩,⟨(96505/2048),(50735/1024)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N179 outerPositive5N186

private theorem outerPositive5N196 : Covered ⟨⟨(47/8),6⟩,⟨(390985/8192),(197975/4096)⟩,⟨(17/320),(187/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitR (357/6400) outerPositive5N197 outerPositive5N198

private theorem outerPositive5N194 : Covered ⟨⟨(23/4),6⟩,⟨(390985/8192),(197975/4096)⟩,⟨(17/320),(187/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitA (47/8) outerPositive5N195 outerPositive5N196

private theorem outerPositive5N192 : Covered ⟨⟨(23/4),6⟩,⟨(96505/2048),(197975/4096)⟩,⟨(17/320),(187/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitW (390985/8192) outerPositive5N193 outerPositive5N194

private theorem outerPositive5N190 : Covered ⟨⟨(23/4),6⟩,⟨(96505/2048),(197975/4096)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N191 outerPositive5N192

private theorem outerPositive5N204 : Covered ⟨⟨(47/8),6⟩,⟨(96505/2048),(390985/8192)⟩,⟨(187/3200),(51/800)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitR (391/6400) outerPositive5N205 outerPositive5N206

private theorem outerPositive5N202 : Covered ⟨⟨(23/4),6⟩,⟨(96505/2048),(390985/8192)⟩,⟨(187/3200),(51/800)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitA (47/8) outerPositive5N203 outerPositive5N204

private theorem outerPositive5N213 : Covered ⟨⟨(47/8),6⟩,⟨(390985/8192),(197975/4096)⟩,⟨(391/6400),(51/800)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitW (786935/16384) outerPositive5N214 outerPositive5N215

private theorem outerPositive5N211 : Covered ⟨⟨(47/8),6⟩,⟨(390985/8192),(197975/4096)⟩,⟨(391/6400),(51/800)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitJ (69/800) outerPositive5N212 outerPositive5N213

private theorem outerPositive5N209 : Covered ⟨⟨(47/8),6⟩,⟨(390985/8192),(197975/4096)⟩,⟨(187/3200),(51/800)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitR (391/6400) outerPositive5N210 outerPositive5N211

private theorem outerPositive5N207 : Covered ⟨⟨(23/4),6⟩,⟨(390985/8192),(197975/4096)⟩,⟨(187/3200),(51/800)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitA (47/8) outerPositive5N208 outerPositive5N209

private theorem outerPositive5N201 : Covered ⟨⟨(23/4),6⟩,⟨(96505/2048),(197975/4096)⟩,⟨(187/3200),(51/800)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitW (390985/8192) outerPositive5N202 outerPositive5N207

private theorem outerPositive5N199 : Covered ⟨⟨(23/4),6⟩,⟨(96505/2048),(197975/4096)⟩,⟨(187/3200),(51/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N200 outerPositive5N201

private theorem outerPositive5N189 : Covered ⟨⟨(23/4),6⟩,⟨(96505/2048),(197975/4096)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (187/3200) outerPositive5N190 outerPositive5N199

private theorem outerPositive5N188 : Covered ⟨⟨(23/4),6⟩,⟨(96505/2048),(197975/4096)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N189 outerPositive5N216

private theorem outerPositive5N228 : Covered ⟨⟨(47/8),6⟩,⟨(197975/4096),(400915/8192)⟩,⟨(357/6400),(187/3200)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitW (796865/16384) outerPositive5N229 outerPositive5N230

private theorem outerPositive5N226 : Covered ⟨⟨(47/8),6⟩,⟨(197975/4096),(400915/8192)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitJ (69/800) outerPositive5N227 outerPositive5N228

private theorem outerPositive5N224 : Covered ⟨⟨(47/8),6⟩,⟨(197975/4096),(400915/8192)⟩,⟨(17/320),(187/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitR (357/6400) outerPositive5N225 outerPositive5N226

private theorem outerPositive5N222 : Covered ⟨⟨(23/4),6⟩,⟨(197975/4096),(400915/8192)⟩,⟨(17/320),(187/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitA (47/8) outerPositive5N223 outerPositive5N224

private theorem outerPositive5N220 : Covered ⟨⟨(23/4),6⟩,⟨(197975/4096),(400915/8192)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N221 outerPositive5N222

private theorem outerPositive5N219 : Covered ⟨⟨(23/4),6⟩,⟨(197975/4096),(400915/8192)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N220 outerPositive5N231

private theorem outerPositive5N234 : Covered ⟨⟨(23/4),(47/8)⟩,⟨(400915/8192),(50735/1024)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N235 outerPositive5N236

private theorem outerPositive5N233 : Covered ⟨⟨(23/4),(47/8)⟩,⟨(400915/8192),(50735/1024)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N234 outerPositive5N237

private theorem outerPositive5N241 : Covered ⟨⟨(47/8),6⟩,⟨(400915/8192),(806795/16384)⟩,⟨(17/320),(357/6400)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N242 outerPositive5N243

private theorem outerPositive5N240 : Covered ⟨⟨(47/8),6⟩,⟨(400915/8192),(806795/16384)⟩,⟨(17/320),(357/6400)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N241 outerPositive5N244

private theorem outerPositive5N246 : Covered ⟨⟨(47/8),6⟩,⟨(806795/16384),(50735/1024)⟩,⟨(17/320),(697/12800)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (95/16) outerPositive5N247 outerPositive5N248

private theorem outerPositive5N251 : Covered ⟨⟨(95/16),6⟩,⟨(806795/16384),(50735/1024)⟩,⟨(697/12800),(357/6400)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N252 outerPositive5N253

private theorem outerPositive5N249 : Covered ⟨⟨(47/8),6⟩,⟨(806795/16384),(50735/1024)⟩,⟨(697/12800),(357/6400)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (95/16) outerPositive5N250 outerPositive5N251

private theorem outerPositive5N245 : Covered ⟨⟨(47/8),6⟩,⟨(806795/16384),(50735/1024)⟩,⟨(17/320),(357/6400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (697/12800) outerPositive5N246 outerPositive5N249

private theorem outerPositive5N239 : Covered ⟨⟨(47/8),6⟩,⟨(400915/8192),(50735/1024)⟩,⟨(17/320),(357/6400)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (806795/16384) outerPositive5N240 outerPositive5N245

private theorem outerPositive5N259 : Covered ⟨⟨(47/8),6⟩,⟨(400915/8192),(50735/1024)⟩,⟨(357/6400),(187/3200)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitR (731/12800) outerPositive5N260 outerPositive5N261

private theorem outerPositive5N257 : Covered ⟨⟨(47/8),6⟩,⟨(400915/8192),(50735/1024)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitJ (69/800) outerPositive5N258 outerPositive5N259

private theorem outerPositive5N255 : Covered ⟨⟨(47/8),6⟩,⟨(400915/8192),(50735/1024)⟩,⟨(357/6400),(187/3200)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N256 outerPositive5N257

private theorem outerPositive5N269 : Covered ⟨⟨(95/16),6⟩,⟨(806795/16384),(50735/1024)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/200),(207/1600)⟩⟩ :=
  splitR (731/12800) outerPositive5N270 outerPositive5N271

private theorem outerPositive5N267 : Covered ⟨⟨(95/16),6⟩,⟨(400915/8192),(50735/1024)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/200),(207/1600)⟩⟩ :=
  splitW (806795/16384) outerPositive5N268 outerPositive5N269

private theorem outerPositive5N266 : Covered ⟨⟨(95/16),6⟩,⟨(400915/8192),(50735/1024)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitJ (207/1600) outerPositive5N267 outerPositive5N272

private theorem outerPositive5N265 : Covered ⟨⟨(95/16),6⟩,⟨(400915/8192),(50735/1024)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitJ (23/160) outerPositive5N266 outerPositive5N273

private theorem outerPositive5N264 : Covered ⟨⟨(95/16),6⟩,⟨(400915/8192),(50735/1024)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/200),(23/100)⟩⟩ :=
  splitJ (69/400) outerPositive5N265 outerPositive5N274

private theorem outerPositive5N262 : Covered ⟨⟨(47/8),6⟩,⟨(400915/8192),(50735/1024)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/200),(23/100)⟩⟩ :=
  splitA (95/16) outerPositive5N263 outerPositive5N264

private theorem outerPositive5N254 : Covered ⟨⟨(47/8),6⟩,⟨(400915/8192),(50735/1024)⟩,⟨(357/6400),(187/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N255 outerPositive5N262

private theorem outerPositive5N238 : Covered ⟨⟨(47/8),6⟩,⟨(400915/8192),(50735/1024)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (357/6400) outerPositive5N239 outerPositive5N254

private theorem outerPositive5N232 : Covered ⟨⟨(23/4),6⟩,⟨(400915/8192),(50735/1024)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (47/8) outerPositive5N233 outerPositive5N238

private theorem outerPositive5N218 : Covered ⟨⟨(23/4),6⟩,⟨(197975/4096),(50735/1024)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (400915/8192) outerPositive5N219 outerPositive5N232

private theorem outerPositive5N286 : Covered ⟨⟨(47/8),6⟩,⟨(796865/16384),(400915/8192)⟩,⟨(187/3200),(391/6400)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitR (153/2560) outerPositive5N287 outerPositive5N288

private theorem outerPositive5N284 : Covered ⟨⟨(47/8),6⟩,⟨(197975/4096),(400915/8192)⟩,⟨(187/3200),(391/6400)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitW (796865/16384) outerPositive5N285 outerPositive5N286

private theorem outerPositive5N282 : Covered ⟨⟨(23/4),6⟩,⟨(197975/4096),(400915/8192)⟩,⟨(187/3200),(391/6400)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitA (47/8) outerPositive5N283 outerPositive5N284

private theorem outerPositive5N291 : Covered ⟨⟨(47/8),6⟩,⟨(400915/8192),(50735/1024)⟩,⟨(187/3200),(391/6400)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitR (153/2560) outerPositive5N292 outerPositive5N293

private theorem outerPositive5N289 : Covered ⟨⟨(23/4),6⟩,⟨(400915/8192),(50735/1024)⟩,⟨(187/3200),(391/6400)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitA (47/8) outerPositive5N290 outerPositive5N291

private theorem outerPositive5N281 : Covered ⟨⟨(23/4),6⟩,⟨(197975/4096),(50735/1024)⟩,⟨(187/3200),(391/6400)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitW (400915/8192) outerPositive5N282 outerPositive5N289

private theorem outerPositive5N279 : Covered ⟨⟨(23/4),6⟩,⟨(197975/4096),(50735/1024)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitJ (69/800) outerPositive5N280 outerPositive5N281

private theorem outerPositive5N300 : Covered ⟨⟨(47/8),6⟩,⟨(197975/4096),(400915/8192)⟩,⟨(391/6400),(799/12800)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitW (796865/16384) outerPositive5N301 outerPositive5N302

private theorem outerPositive5N299 : Covered ⟨⟨(47/8),6⟩,⟨(197975/4096),(400915/8192)⟩,⟨(391/6400),(51/800)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitR (799/12800) outerPositive5N300 outerPositive5N303

private theorem outerPositive5N297 : Covered ⟨⟨(23/4),6⟩,⟨(197975/4096),(400915/8192)⟩,⟨(391/6400),(51/800)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitA (47/8) outerPositive5N298 outerPositive5N299

private theorem outerPositive5N305 : Covered ⟨⟨(23/4),6⟩,⟨(400915/8192),(50735/1024)⟩,⟨(391/6400),(799/12800)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitJ (161/1600) outerPositive5N306 outerPositive5N307

private theorem outerPositive5N304 : Covered ⟨⟨(23/4),6⟩,⟨(400915/8192),(50735/1024)⟩,⟨(391/6400),(51/800)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitR (799/12800) outerPositive5N305 outerPositive5N308

private theorem outerPositive5N296 : Covered ⟨⟨(23/4),6⟩,⟨(197975/4096),(50735/1024)⟩,⟨(391/6400),(51/800)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitW (400915/8192) outerPositive5N297 outerPositive5N304

private theorem outerPositive5N294 : Covered ⟨⟨(23/4),6⟩,⟨(197975/4096),(50735/1024)⟩,⟨(391/6400),(51/800)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitJ (69/800) outerPositive5N295 outerPositive5N296

private theorem outerPositive5N278 : Covered ⟨⟨(23/4),6⟩,⟨(197975/4096),(50735/1024)⟩,⟨(187/3200),(51/800)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitR (391/6400) outerPositive5N279 outerPositive5N294

private theorem outerPositive5N276 : Covered ⟨⟨(23/4),6⟩,⟨(197975/4096),(50735/1024)⟩,⟨(187/3200),(51/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N277 outerPositive5N278

private theorem outerPositive5N320 : Covered ⟨⟨(95/16),6⟩,⟨(796865/16384),(400915/8192)⟩,⟨(391/6400),(51/800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (799/12800) outerPositive5N321 outerPositive5N322

private theorem outerPositive5N318 : Covered ⟨⟨(95/16),6⟩,⟨(796865/16384),(400915/8192)⟩,⟨(187/3200),(51/800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (391/6400) outerPositive5N319 outerPositive5N320

private theorem outerPositive5N316 : Covered ⟨⟨(47/8),6⟩,⟨(796865/16384),(400915/8192)⟩,⟨(187/3200),(51/800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (95/16) outerPositive5N317 outerPositive5N318

private theorem outerPositive5N314 : Covered ⟨⟨(47/8),6⟩,⟨(197975/4096),(400915/8192)⟩,⟨(187/3200),(51/800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (796865/16384) outerPositive5N315 outerPositive5N316

private theorem outerPositive5N331 : Covered ⟨⟨(191/32),6⟩,⟨(400915/8192),(806795/16384)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(391/3200)⟩⟩ :=
  splitR (153/2560) outerPositive5N332 outerPositive5N333

private theorem outerPositive5N330 : Covered ⟨⟨(191/32),6⟩,⟨(400915/8192),(806795/16384)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(207/1600)⟩⟩ :=
  splitJ (391/3200) outerPositive5N331 outerPositive5N334

private theorem outerPositive5N329 : Covered ⟨⟨(191/32),6⟩,⟨(400915/8192),(806795/16384)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitJ (207/1600) outerPositive5N330 outerPositive5N335

private theorem outerPositive5N327 : Covered ⟨⟨(95/16),6⟩,⟨(400915/8192),(806795/16384)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (191/32) outerPositive5N328 outerPositive5N329

private theorem outerPositive5N325 : Covered ⟨⟨(47/8),6⟩,⟨(400915/8192),(806795/16384)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (95/16) outerPositive5N326 outerPositive5N327

private theorem outerPositive5N343 : Covered ⟨⟨(95/16),6⟩,⟨(1618555/32768),(50735/1024)⟩,⟨(153/2560),(391/6400)⟩,⟨(23/200),(207/1600)⟩⟩ :=
  splitA (191/32) outerPositive5N344 outerPositive5N345

private theorem outerPositive5N341 : Covered ⟨⟨(95/16),6⟩,⟨(806795/16384),(50735/1024)⟩,⟨(153/2560),(391/6400)⟩,⟨(23/200),(207/1600)⟩⟩ :=
  splitW (1618555/32768) outerPositive5N342 outerPositive5N343

private theorem outerPositive5N339 : Covered ⟨⟨(95/16),6⟩,⟨(806795/16384),(50735/1024)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(207/1600)⟩⟩ :=
  splitR (153/2560) outerPositive5N340 outerPositive5N341

private theorem outerPositive5N338 : Covered ⟨⟨(95/16),6⟩,⟨(806795/16384),(50735/1024)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitJ (207/1600) outerPositive5N339 outerPositive5N346

private theorem outerPositive5N336 : Covered ⟨⟨(47/8),6⟩,⟨(806795/16384),(50735/1024)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (95/16) outerPositive5N337 outerPositive5N338

private theorem outerPositive5N324 : Covered ⟨⟨(47/8),6⟩,⟨(400915/8192),(50735/1024)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (806795/16384) outerPositive5N325 outerPositive5N336

private theorem outerPositive5N349 : Covered ⟨⟨(47/8),6⟩,⟨(400915/8192),(806795/16384)⟩,⟨(391/6400),(799/12800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (1581/25600) outerPositive5N350 outerPositive5N351

private theorem outerPositive5N352 : Covered ⟨⟨(47/8),6⟩,⟨(806795/16384),(50735/1024)⟩,⟨(391/6400),(799/12800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (1581/25600) outerPositive5N353 outerPositive5N354

private theorem outerPositive5N348 : Covered ⟨⟨(47/8),6⟩,⟨(400915/8192),(50735/1024)⟩,⟨(391/6400),(799/12800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (806795/16384) outerPositive5N349 outerPositive5N352

private theorem outerPositive5N347 : Covered ⟨⟨(47/8),6⟩,⟨(400915/8192),(50735/1024)⟩,⟨(391/6400),(51/800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (799/12800) outerPositive5N348 outerPositive5N355

private theorem outerPositive5N323 : Covered ⟨⟨(47/8),6⟩,⟨(400915/8192),(50735/1024)⟩,⟨(187/3200),(51/800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (391/6400) outerPositive5N324 outerPositive5N347

private theorem outerPositive5N313 : Covered ⟨⟨(47/8),6⟩,⟨(197975/4096),(50735/1024)⟩,⟨(187/3200),(51/800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (400915/8192) outerPositive5N314 outerPositive5N323

private theorem outerPositive5N312 : Covered ⟨⟨(47/8),6⟩,⟨(197975/4096),(50735/1024)⟩,⟨(187/3200),(51/800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitJ (23/160) outerPositive5N313 outerPositive5N356

private theorem outerPositive5N311 : Covered ⟨⟨(47/8),6⟩,⟨(197975/4096),(50735/1024)⟩,⟨(187/3200),(51/800)⟩,⟨(23/200),(23/100)⟩⟩ :=
  splitJ (69/400) outerPositive5N312 outerPositive5N357

private theorem outerPositive5N309 : Covered ⟨⟨(23/4),6⟩,⟨(197975/4096),(50735/1024)⟩,⟨(187/3200),(51/800)⟩,⟨(23/200),(23/100)⟩⟩ :=
  splitA (47/8) outerPositive5N310 outerPositive5N311

private theorem outerPositive5N275 : Covered ⟨⟨(23/4),6⟩,⟨(197975/4096),(50735/1024)⟩,⟨(187/3200),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N276 outerPositive5N309

private theorem outerPositive5N217 : Covered ⟨⟨(23/4),6⟩,⟨(197975/4096),(50735/1024)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (187/3200) outerPositive5N218 outerPositive5N275

private theorem outerPositive5N187 : Covered ⟨⟨(23/4),6⟩,⟨(96505/2048),(50735/1024)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (197975/4096) outerPositive5N188 outerPositive5N217

private theorem outerPositive5N177 : Covered ⟨⟨(11/2),6⟩,⟨(96505/2048),(50735/1024)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (23/4) outerPositive5N178 outerPositive5N187

private theorem outerPositive5N175 : Covered ⟨⟨5,6⟩,⟨(96505/2048),(50735/1024)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (11/2) outerPositive5N176 outerPositive5N177

private theorem outerPositive5N127 : Covered ⟨⟨5,6⟩,⟨(96505/2048),(50735/1024)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/320) outerPositive5N128 outerPositive5N175

private theorem outerPositive5N103 : Covered ⟨⟨5,6⟩,⟨(22885/512),(50735/1024)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (96505/2048) outerPositive5N104 outerPositive5N127

private theorem outerPositive5N364 : Covered ⟨⟨(21/4),(11/2)⟩,⟨(50735/1024),(106435/2048)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (207905/4096) outerPositive5N365 outerPositive5N366

private theorem outerPositive5N362 : Covered ⟨⟨5,(11/2)⟩,⟨(50735/1024),(106435/2048)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/200)⟩⟩ :=
  splitA (21/4) outerPositive5N363 outerPositive5N364

private theorem outerPositive5N361 : Covered ⟨⟨5,(11/2)⟩,⟨(50735/1024),(106435/2048)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N362 outerPositive5N367

private theorem outerPositive5N379 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(289/6400),(153/3200)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitW (410845/8192) outerPositive5N380 outerPositive5N381

private theorem outerPositive5N377 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(289/6400),(153/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitJ (69/800) outerPositive5N378 outerPositive5N379

private theorem outerPositive5N375 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(17/400),(153/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitR (289/6400) outerPositive5N376 outerPositive5N377

private theorem outerPositive5N373 : Covered ⟨⟨(11/2),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(17/400),(153/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitA (23/4) outerPositive5N374 outerPositive5N375

private theorem outerPositive5N386 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(289/6400),(153/3200)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitA (23/4) outerPositive5N387 outerPositive5N388

private theorem outerPositive5N384 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(289/6400),(153/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitJ (69/800) outerPositive5N385 outerPositive5N386

private theorem outerPositive5N382 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(17/400),(153/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitR (289/6400) outerPositive5N383 outerPositive5N384

private theorem outerPositive5N372 : Covered ⟨⟨(11/2),6⟩,⟨(50735/1024),(106435/2048)⟩,⟨(17/400),(153/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitW (207905/4096) outerPositive5N373 outerPositive5N382

private theorem outerPositive5N370 : Covered ⟨⟨(11/2),6⟩,⟨(50735/1024),(106435/2048)⟩,⟨(17/400),(153/3200)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N371 outerPositive5N372

private theorem outerPositive5N369 : Covered ⟨⟨(11/2),6⟩,⟨(50735/1024),(106435/2048)⟩,⟨(17/400),(153/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N370 outerPositive5N389

private theorem outerPositive5N393 : Covered ⟨⟨(11/2),(23/4)⟩,⟨(50735/1024),(207905/4096)⟩,⟨(153/3200),(17/320)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (410845/8192) outerPositive5N394 outerPositive5N395

private theorem outerPositive5N392 : Covered ⟨⟨(11/2),(23/4)⟩,⟨(50735/1024),(207905/4096)⟩,⟨(153/3200),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N393 outerPositive5N396

private theorem outerPositive5N403 : Covered ⟨⟨(47/8),6⟩,⟨(50735/1024),(410845/8192)⟩,⟨(629/12800),(323/6400)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N404 outerPositive5N405

private theorem outerPositive5N401 : Covered ⟨⟨(47/8),6⟩,⟨(50735/1024),(410845/8192)⟩,⟨(153/3200),(323/6400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (629/12800) outerPositive5N402 outerPositive5N403

private theorem outerPositive5N399 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(410845/8192)⟩,⟨(153/3200),(323/6400)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (47/8) outerPositive5N400 outerPositive5N401

private theorem outerPositive5N408 : Covered ⟨⟨(23/4),6⟩,⟨(410845/8192),(207905/4096)⟩,⟨(629/12800),(323/6400)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N409 outerPositive5N410

private theorem outerPositive5N406 : Covered ⟨⟨(23/4),6⟩,⟨(410845/8192),(207905/4096)⟩,⟨(153/3200),(323/6400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (629/12800) outerPositive5N407 outerPositive5N408

private theorem outerPositive5N398 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(153/3200),(323/6400)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (410845/8192) outerPositive5N399 outerPositive5N406

private theorem outerPositive5N417 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(410845/8192)⟩,⟨(323/6400),(17/320)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitA (47/8) outerPositive5N418 outerPositive5N419

private theorem outerPositive5N416 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(323/6400),(17/320)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitW (410845/8192) outerPositive5N417 outerPositive5N420

private theorem outerPositive5N414 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(323/6400),(17/320)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitJ (69/800) outerPositive5N415 outerPositive5N416

private theorem outerPositive5N412 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(323/6400),(17/320)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N413 outerPositive5N414

private theorem outerPositive5N429 : Covered ⟨⟨(95/16),6⟩,⟨(50735/1024),(410845/8192)⟩,⟨(323/6400),(17/320)⟩,⟨(23/200),(207/1600)⟩⟩ :=
  splitR (663/12800) outerPositive5N430 outerPositive5N431

private theorem outerPositive5N427 : Covered ⟨⟨(47/8),6⟩,⟨(50735/1024),(410845/8192)⟩,⟨(323/6400),(17/320)⟩,⟨(23/200),(207/1600)⟩⟩ :=
  splitA (95/16) outerPositive5N428 outerPositive5N429

private theorem outerPositive5N425 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(410845/8192)⟩,⟨(323/6400),(17/320)⟩,⟨(23/200),(207/1600)⟩⟩ :=
  splitA (47/8) outerPositive5N426 outerPositive5N427

private theorem outerPositive5N432 : Covered ⟨⟨(23/4),6⟩,⟨(410845/8192),(207905/4096)⟩,⟨(323/6400),(17/320)⟩,⟨(23/200),(207/1600)⟩⟩ :=
  splitR (663/12800) outerPositive5N433 outerPositive5N434

private theorem outerPositive5N424 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(323/6400),(17/320)⟩,⟨(23/200),(207/1600)⟩⟩ :=
  splitW (410845/8192) outerPositive5N425 outerPositive5N432

private theorem outerPositive5N423 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(323/6400),(17/320)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitJ (207/1600) outerPositive5N424 outerPositive5N435

private theorem outerPositive5N422 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(323/6400),(17/320)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitJ (23/160) outerPositive5N423 outerPositive5N436

private theorem outerPositive5N421 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(323/6400),(17/320)⟩,⟨(23/200),(23/100)⟩⟩ :=
  splitJ (69/400) outerPositive5N422 outerPositive5N437

private theorem outerPositive5N411 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(323/6400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N412 outerPositive5N421

private theorem outerPositive5N397 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(153/3200),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (323/6400) outerPositive5N398 outerPositive5N411

private theorem outerPositive5N391 : Covered ⟨⟨(11/2),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(153/3200),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (23/4) outerPositive5N392 outerPositive5N397

private theorem outerPositive5N442 : Covered ⟨⟨(23/4),6⟩,⟨(207905/4096),(420775/8192)⟩,⟨(153/3200),(323/6400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (629/12800) outerPositive5N443 outerPositive5N444

private theorem outerPositive5N440 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(420775/8192)⟩,⟨(153/3200),(323/6400)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (23/4) outerPositive5N441 outerPositive5N442

private theorem outerPositive5N446 : Covered ⟨⟨(11/2),(23/4)⟩,⟨(420775/8192),(106435/2048)⟩,⟨(153/3200),(323/6400)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (45/8) outerPositive5N447 outerPositive5N448

private theorem outerPositive5N449 : Covered ⟨⟨(23/4),6⟩,⟨(420775/8192),(106435/2048)⟩,⟨(153/3200),(323/6400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (629/12800) outerPositive5N450 outerPositive5N451

private theorem outerPositive5N445 : Covered ⟨⟨(11/2),6⟩,⟨(420775/8192),(106435/2048)⟩,⟨(153/3200),(323/6400)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (23/4) outerPositive5N446 outerPositive5N449

private theorem outerPositive5N439 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(153/3200),(323/6400)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (420775/8192) outerPositive5N440 outerPositive5N445

private theorem outerPositive5N457 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(323/6400),(17/320)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitW (420775/8192) outerPositive5N458 outerPositive5N459

private theorem outerPositive5N455 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(323/6400),(17/320)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitJ (69/800) outerPositive5N456 outerPositive5N457

private theorem outerPositive5N453 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(323/6400),(17/320)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N454 outerPositive5N455

private theorem outerPositive5N464 : Covered ⟨⟨(11/2),(23/4)⟩,⟨(207905/4096),(106435/2048)⟩,⟨(323/6400),(17/320)⟩,⟨(23/200),(207/1600)⟩⟩ :=
  splitW (420775/8192) outerPositive5N465 outerPositive5N466

private theorem outerPositive5N468 : Covered ⟨⟨(23/4),6⟩,⟨(207905/4096),(420775/8192)⟩,⟨(323/6400),(17/320)⟩,⟨(23/200),(207/1600)⟩⟩ :=
  splitR (663/12800) outerPositive5N469 outerPositive5N470

private theorem outerPositive5N467 : Covered ⟨⟨(23/4),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(323/6400),(17/320)⟩,⟨(23/200),(207/1600)⟩⟩ :=
  splitW (420775/8192) outerPositive5N468 outerPositive5N471

private theorem outerPositive5N463 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(323/6400),(17/320)⟩,⟨(23/200),(207/1600)⟩⟩ :=
  splitA (23/4) outerPositive5N464 outerPositive5N467

private theorem outerPositive5N462 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(323/6400),(17/320)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitJ (207/1600) outerPositive5N463 outerPositive5N472

private theorem outerPositive5N461 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(323/6400),(17/320)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitJ (23/160) outerPositive5N462 outerPositive5N473

private theorem outerPositive5N460 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(323/6400),(17/320)⟩,⟨(23/200),(23/100)⟩⟩ :=
  splitJ (69/400) outerPositive5N461 outerPositive5N474

private theorem outerPositive5N452 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(323/6400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N453 outerPositive5N460

private theorem outerPositive5N438 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(153/3200),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (323/6400) outerPositive5N439 outerPositive5N452

private theorem outerPositive5N390 : Covered ⟨⟨(11/2),6⟩,⟨(50735/1024),(106435/2048)⟩,⟨(153/3200),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (207905/4096) outerPositive5N391 outerPositive5N438

private theorem outerPositive5N368 : Covered ⟨⟨(11/2),6⟩,⟨(50735/1024),(106435/2048)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (153/3200) outerPositive5N369 outerPositive5N390

private theorem outerPositive5N360 : Covered ⟨⟨5,6⟩,⟨(50735/1024),(106435/2048)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (11/2) outerPositive5N361 outerPositive5N368

private theorem outerPositive5N482 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(217835/4096)⟩,⟨(17/400),(153/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitR (289/6400) outerPositive5N483 outerPositive5N484

private theorem outerPositive5N480 : Covered ⟨⟨5,6⟩,⟨(106435/2048),(217835/4096)⟩,⟨(17/400),(153/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitA (11/2) outerPositive5N481 outerPositive5N482

private theorem outerPositive5N487 : Covered ⟨⟨5,6⟩,⟨(217835/4096),(13925/256)⟩,⟨(289/6400),(153/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitA (11/2) outerPositive5N488 outerPositive5N489

private theorem outerPositive5N485 : Covered ⟨⟨5,6⟩,⟨(217835/4096),(13925/256)⟩,⟨(17/400),(153/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitR (289/6400) outerPositive5N486 outerPositive5N487

private theorem outerPositive5N479 : Covered ⟨⟨5,6⟩,⟨(106435/2048),(13925/256)⟩,⟨(17/400),(153/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitW (217835/4096) outerPositive5N480 outerPositive5N485

private theorem outerPositive5N477 : Covered ⟨⟨5,6⟩,⟨(106435/2048),(13925/256)⟩,⟨(17/400),(153/3200)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N478 outerPositive5N479

private theorem outerPositive5N476 : Covered ⟨⟨5,6⟩,⟨(106435/2048),(13925/256)⟩,⟨(17/400),(153/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N477 outerPositive5N490

private theorem outerPositive5N494 : Covered ⟨⟨5,(11/2)⟩,⟨(106435/2048),(217835/4096)⟩,⟨(153/3200),(17/320)⟩,⟨0,(23/200)⟩⟩ :=
  splitA (21/4) outerPositive5N495 outerPositive5N496

private theorem outerPositive5N493 : Covered ⟨⟨5,(11/2)⟩,⟨(106435/2048),(217835/4096)⟩,⟨(153/3200),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N494 outerPositive5N497

private theorem outerPositive5N500 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(430705/8192)⟩,⟨(153/3200),(323/6400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (629/12800) outerPositive5N501 outerPositive5N502

private theorem outerPositive5N503 : Covered ⟨⟨(11/2),6⟩,⟨(430705/8192),(217835/4096)⟩,⟨(153/3200),(323/6400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (629/12800) outerPositive5N504 outerPositive5N505

private theorem outerPositive5N499 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(217835/4096)⟩,⟨(153/3200),(323/6400)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (430705/8192) outerPositive5N500 outerPositive5N503

private theorem outerPositive5N509 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(217835/4096)⟩,⟨(323/6400),(17/320)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitJ (69/800) outerPositive5N510 outerPositive5N511

private theorem outerPositive5N507 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(217835/4096)⟩,⟨(323/6400),(17/320)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N508 outerPositive5N509

private theorem outerPositive5N516 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(430705/8192)⟩,⟨(323/6400),(17/320)⟩,⟨(23/200),(207/1600)⟩⟩ :=
  splitR (663/12800) outerPositive5N517 outerPositive5N518

private theorem outerPositive5N515 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(217835/4096)⟩,⟨(323/6400),(17/320)⟩,⟨(23/200),(207/1600)⟩⟩ :=
  splitW (430705/8192) outerPositive5N516 outerPositive5N519

private theorem outerPositive5N514 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(217835/4096)⟩,⟨(323/6400),(17/320)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitJ (207/1600) outerPositive5N515 outerPositive5N520

private theorem outerPositive5N513 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(217835/4096)⟩,⟨(323/6400),(17/320)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitJ (23/160) outerPositive5N514 outerPositive5N521

private theorem outerPositive5N512 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(217835/4096)⟩,⟨(323/6400),(17/320)⟩,⟨(23/200),(23/100)⟩⟩ :=
  splitJ (69/400) outerPositive5N513 outerPositive5N522

private theorem outerPositive5N506 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(217835/4096)⟩,⟨(323/6400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N507 outerPositive5N512

private theorem outerPositive5N498 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(217835/4096)⟩,⟨(153/3200),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (323/6400) outerPositive5N499 outerPositive5N506

private theorem outerPositive5N492 : Covered ⟨⟨5,6⟩,⟨(106435/2048),(217835/4096)⟩,⟨(153/3200),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (11/2) outerPositive5N493 outerPositive5N498

private theorem outerPositive5N525 : Covered ⟨⟨5,(11/2)⟩,⟨(217835/4096),(13925/256)⟩,⟨(153/3200),(323/6400)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (21/4) outerPositive5N526 outerPositive5N527

private theorem outerPositive5N528 : Covered ⟨⟨(11/2),6⟩,⟨(217835/4096),(13925/256)⟩,⟨(153/3200),(323/6400)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (440635/8192) outerPositive5N529 outerPositive5N530

private theorem outerPositive5N524 : Covered ⟨⟨5,6⟩,⟨(217835/4096),(13925/256)⟩,⟨(153/3200),(323/6400)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (11/2) outerPositive5N525 outerPositive5N528

private theorem outerPositive5N536 : Covered ⟨⟨(43/8),(11/2)⟩,⟨(217835/4096),(13925/256)⟩,⟨(323/6400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (440635/8192) outerPositive5N537 outerPositive5N538

private theorem outerPositive5N534 : Covered ⟨⟨(21/4),(11/2)⟩,⟨(217835/4096),(13925/256)⟩,⟨(323/6400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (43/8) outerPositive5N535 outerPositive5N536

private theorem outerPositive5N532 : Covered ⟨⟨5,(11/2)⟩,⟨(217835/4096),(13925/256)⟩,⟨(323/6400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (21/4) outerPositive5N533 outerPositive5N534

private theorem outerPositive5N540 : Covered ⟨⟨(11/2),6⟩,⟨(217835/4096),(13925/256)⟩,⟨(323/6400),(17/320)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N541 outerPositive5N542

private theorem outerPositive5N546 : Covered ⟨⟨(11/2),6⟩,⟨(217835/4096),(13925/256)⟩,⟨(323/6400),(17/320)⟩,⟨(23/200),(207/1600)⟩⟩ :=
  splitW (440635/8192) outerPositive5N547 outerPositive5N548

private theorem outerPositive5N545 : Covered ⟨⟨(11/2),6⟩,⟨(217835/4096),(13925/256)⟩,⟨(323/6400),(17/320)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitJ (207/1600) outerPositive5N546 outerPositive5N549

private theorem outerPositive5N544 : Covered ⟨⟨(11/2),6⟩,⟨(217835/4096),(13925/256)⟩,⟨(323/6400),(17/320)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitJ (23/160) outerPositive5N545 outerPositive5N550

private theorem outerPositive5N543 : Covered ⟨⟨(11/2),6⟩,⟨(217835/4096),(13925/256)⟩,⟨(323/6400),(17/320)⟩,⟨(23/200),(23/100)⟩⟩ :=
  splitJ (69/400) outerPositive5N544 outerPositive5N551

private theorem outerPositive5N539 : Covered ⟨⟨(11/2),6⟩,⟨(217835/4096),(13925/256)⟩,⟨(323/6400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N540 outerPositive5N543

private theorem outerPositive5N531 : Covered ⟨⟨5,6⟩,⟨(217835/4096),(13925/256)⟩,⟨(323/6400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (11/2) outerPositive5N532 outerPositive5N539

private theorem outerPositive5N523 : Covered ⟨⟨5,6⟩,⟨(217835/4096),(13925/256)⟩,⟨(153/3200),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (323/6400) outerPositive5N524 outerPositive5N531

private theorem outerPositive5N491 : Covered ⟨⟨5,6⟩,⟨(106435/2048),(13925/256)⟩,⟨(153/3200),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (217835/4096) outerPositive5N492 outerPositive5N523

private theorem outerPositive5N475 : Covered ⟨⟨5,6⟩,⟨(106435/2048),(13925/256)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (153/3200) outerPositive5N476 outerPositive5N491

private theorem outerPositive5N359 : Covered ⟨⟨5,6⟩,⟨(50735/1024),(13925/256)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (106435/2048) outerPositive5N360 outerPositive5N475

private theorem outerPositive5N559 : Covered ⟨⟨(21/4),(11/2)⟩,⟨(207905/4096),(106435/2048)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (187/3200) outerPositive5N560 outerPositive5N561

private theorem outerPositive5N557 : Covered ⟨⟨(21/4),(11/2)⟩,⟨(50735/1024),(106435/2048)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (207905/4096) outerPositive5N558 outerPositive5N559

private theorem outerPositive5N555 : Covered ⟨⟨5,(11/2)⟩,⟨(50735/1024),(106435/2048)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitA (21/4) outerPositive5N556 outerPositive5N557

private theorem outerPositive5N554 : Covered ⟨⟨5,(11/2)⟩,⟨(50735/1024),(106435/2048)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N555 outerPositive5N562

private theorem outerPositive5N571 : Covered ⟨⟨(45/8),(23/4)⟩,⟨(50735/1024),(207905/4096)⟩,⟨(17/320),(187/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitW (410845/8192) outerPositive5N572 outerPositive5N573

private theorem outerPositive5N569 : Covered ⟨⟨(11/2),(23/4)⟩,⟨(50735/1024),(207905/4096)⟩,⟨(17/320),(187/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitA (45/8) outerPositive5N570 outerPositive5N571

private theorem outerPositive5N567 : Covered ⟨⟨(11/2),(23/4)⟩,⟨(50735/1024),(207905/4096)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N568 outerPositive5N569

private theorem outerPositive5N566 : Covered ⟨⟨(11/2),(23/4)⟩,⟨(50735/1024),(207905/4096)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N567 outerPositive5N574

private theorem outerPositive5N582 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(410845/8192)⟩,⟨(17/320),(357/6400)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitR (697/12800) outerPositive5N583 outerPositive5N584

private theorem outerPositive5N581 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(17/320),(357/6400)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitW (410845/8192) outerPositive5N582 outerPositive5N585

private theorem outerPositive5N579 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(17/320),(357/6400)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitJ (69/800) outerPositive5N580 outerPositive5N581

private theorem outerPositive5N589 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(410845/8192)⟩,⟨(357/6400),(187/3200)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitR (731/12800) outerPositive5N590 outerPositive5N591

private theorem outerPositive5N588 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(357/6400),(187/3200)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitW (410845/8192) outerPositive5N589 outerPositive5N592

private theorem outerPositive5N586 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitJ (69/800) outerPositive5N587 outerPositive5N588

private theorem outerPositive5N578 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(17/320),(187/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitR (357/6400) outerPositive5N579 outerPositive5N586

private theorem outerPositive5N576 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N577 outerPositive5N578

private theorem outerPositive5N601 : Covered ⟨⟨(47/8),6⟩,⟨(50735/1024),(410845/8192)⟩,⟨(17/320),(697/12800)⟩,⟨(23/200),(207/1600)⟩⟩ :=
  splitW (816725/16384) outerPositive5N602 outerPositive5N603

private theorem outerPositive5N600 : Covered ⟨⟨(47/8),6⟩,⟨(50735/1024),(410845/8192)⟩,⟨(17/320),(697/12800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitJ (207/1600) outerPositive5N601 outerPositive5N604

private theorem outerPositive5N609 : Covered ⟨⟨(95/16),6⟩,⟨(816725/16384),(410845/8192)⟩,⟨(697/12800),(357/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (1411/25600) outerPositive5N610 outerPositive5N611

private theorem outerPositive5N607 : Covered ⟨⟨(47/8),6⟩,⟨(816725/16384),(410845/8192)⟩,⟨(697/12800),(357/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (95/16) outerPositive5N608 outerPositive5N609

private theorem outerPositive5N605 : Covered ⟨⟨(47/8),6⟩,⟨(50735/1024),(410845/8192)⟩,⟨(697/12800),(357/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (816725/16384) outerPositive5N606 outerPositive5N607

private theorem outerPositive5N599 : Covered ⟨⟨(47/8),6⟩,⟨(50735/1024),(410845/8192)⟩,⟨(17/320),(357/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (697/12800) outerPositive5N600 outerPositive5N605

private theorem outerPositive5N597 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(410845/8192)⟩,⟨(17/320),(357/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (47/8) outerPositive5N598 outerPositive5N599

private theorem outerPositive5N614 : Covered ⟨⟨(23/4),6⟩,⟨(410845/8192),(207905/4096)⟩,⟨(17/320),(697/12800)⟩,⟨(23/200),(207/1600)⟩⟩ :=
  splitA (47/8) outerPositive5N615 outerPositive5N616

private theorem outerPositive5N613 : Covered ⟨⟨(23/4),6⟩,⟨(410845/8192),(207905/4096)⟩,⟨(17/320),(697/12800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitJ (207/1600) outerPositive5N614 outerPositive5N617

private theorem outerPositive5N621 : Covered ⟨⟨(47/8),6⟩,⟨(410845/8192),(826655/16384)⟩,⟨(697/12800),(357/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (1411/25600) outerPositive5N622 outerPositive5N623

private theorem outerPositive5N620 : Covered ⟨⟨(47/8),6⟩,⟨(410845/8192),(207905/4096)⟩,⟨(697/12800),(357/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (826655/16384) outerPositive5N621 outerPositive5N624

private theorem outerPositive5N618 : Covered ⟨⟨(23/4),6⟩,⟨(410845/8192),(207905/4096)⟩,⟨(697/12800),(357/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (47/8) outerPositive5N619 outerPositive5N620

private theorem outerPositive5N612 : Covered ⟨⟨(23/4),6⟩,⟨(410845/8192),(207905/4096)⟩,⟨(17/320),(357/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (697/12800) outerPositive5N613 outerPositive5N618

private theorem outerPositive5N596 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(17/320),(357/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (410845/8192) outerPositive5N597 outerPositive5N612

private theorem outerPositive5N630 : Covered ⟨⟨(47/8),6⟩,⟨(50735/1024),(816725/16384)⟩,⟨(357/6400),(731/12800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (95/16) outerPositive5N631 outerPositive5N632

private theorem outerPositive5N637 : Covered ⟨⟨(95/16),6⟩,⟨(816725/16384),(410845/8192)⟩,⟨(289/5120),(731/12800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (1638415/32768) outerPositive5N638 outerPositive5N639

private theorem outerPositive5N635 : Covered ⟨⟨(95/16),6⟩,⟨(816725/16384),(410845/8192)⟩,⟨(357/6400),(731/12800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (289/5120) outerPositive5N636 outerPositive5N637

private theorem outerPositive5N633 : Covered ⟨⟨(47/8),6⟩,⟨(816725/16384),(410845/8192)⟩,⟨(357/6400),(731/12800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (95/16) outerPositive5N634 outerPositive5N635

private theorem outerPositive5N629 : Covered ⟨⟨(47/8),6⟩,⟨(50735/1024),(410845/8192)⟩,⟨(357/6400),(731/12800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (816725/16384) outerPositive5N630 outerPositive5N633

private theorem outerPositive5N645 : Covered ⟨⟨(191/32),6⟩,⟨(50735/1024),(816725/16384)⟩,⟨(731/12800),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (1628485/32768) outerPositive5N646 outerPositive5N647

private theorem outerPositive5N643 : Covered ⟨⟨(95/16),6⟩,⟨(50735/1024),(816725/16384)⟩,⟨(731/12800),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (191/32) outerPositive5N644 outerPositive5N645

private theorem outerPositive5N641 : Covered ⟨⟨(47/8),6⟩,⟨(50735/1024),(816725/16384)⟩,⟨(731/12800),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (95/16) outerPositive5N642 outerPositive5N643

private theorem outerPositive5N653 : Covered ⟨⟨(95/16),6⟩,⟨(1638415/32768),(410845/8192)⟩,⟨(731/12800),(1479/25600)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitJ (207/1600) outerPositive5N654 outerPositive5N655

private theorem outerPositive5N651 : Covered ⟨⟨(95/16),6⟩,⟨(816725/16384),(410845/8192)⟩,⟨(731/12800),(1479/25600)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (1638415/32768) outerPositive5N652 outerPositive5N653

private theorem outerPositive5N663 : Covered ⟨⟨(191/32),6⟩,⟨(1638415/32768),(410845/8192)⟩,⟨(1479/25600),(187/3200)⟩,⟨(207/1600),(437/3200)⟩⟩ :=
  splitR (119/2048) outerPositive5N664 outerPositive5N665

private theorem outerPositive5N661 : Covered ⟨⟨(95/16),6⟩,⟨(1638415/32768),(410845/8192)⟩,⟨(1479/25600),(187/3200)⟩,⟨(207/1600),(437/3200)⟩⟩ :=
  splitA (191/32) outerPositive5N662 outerPositive5N663

private theorem outerPositive5N659 : Covered ⟨⟨(95/16),6⟩,⟨(816725/16384),(410845/8192)⟩,⟨(1479/25600),(187/3200)⟩,⟨(207/1600),(437/3200)⟩⟩ :=
  splitW (1638415/32768) outerPositive5N660 outerPositive5N661

private theorem outerPositive5N658 : Covered ⟨⟨(95/16),6⟩,⟨(816725/16384),(410845/8192)⟩,⟨(1479/25600),(187/3200)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitJ (437/3200) outerPositive5N659 outerPositive5N666

private theorem outerPositive5N656 : Covered ⟨⟨(95/16),6⟩,⟨(816725/16384),(410845/8192)⟩,⟨(1479/25600),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitJ (207/1600) outerPositive5N657 outerPositive5N658

private theorem outerPositive5N650 : Covered ⟨⟨(95/16),6⟩,⟨(816725/16384),(410845/8192)⟩,⟨(731/12800),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (1479/25600) outerPositive5N651 outerPositive5N656

private theorem outerPositive5N648 : Covered ⟨⟨(47/8),6⟩,⟨(816725/16384),(410845/8192)⟩,⟨(731/12800),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (95/16) outerPositive5N649 outerPositive5N650

private theorem outerPositive5N640 : Covered ⟨⟨(47/8),6⟩,⟨(50735/1024),(410845/8192)⟩,⟨(731/12800),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (816725/16384) outerPositive5N641 outerPositive5N648

private theorem outerPositive5N628 : Covered ⟨⟨(47/8),6⟩,⟨(50735/1024),(410845/8192)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (731/12800) outerPositive5N629 outerPositive5N640

private theorem outerPositive5N626 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(410845/8192)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (47/8) outerPositive5N627 outerPositive5N628

private theorem outerPositive5N673 : Covered ⟨⟨(47/8),6⟩,⟨(410845/8192),(826655/16384)⟩,⟨(289/5120),(731/12800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (95/16) outerPositive5N674 outerPositive5N675

private theorem outerPositive5N671 : Covered ⟨⟨(47/8),6⟩,⟨(410845/8192),(826655/16384)⟩,⟨(357/6400),(731/12800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (289/5120) outerPositive5N672 outerPositive5N673

private theorem outerPositive5N676 : Covered ⟨⟨(47/8),6⟩,⟨(826655/16384),(207905/4096)⟩,⟨(357/6400),(731/12800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (289/5120) outerPositive5N677 outerPositive5N678

private theorem outerPositive5N670 : Covered ⟨⟨(47/8),6⟩,⟨(410845/8192),(207905/4096)⟩,⟨(357/6400),(731/12800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (826655/16384) outerPositive5N671 outerPositive5N676

private theorem outerPositive5N668 : Covered ⟨⟨(23/4),6⟩,⟨(410845/8192),(207905/4096)⟩,⟨(357/6400),(731/12800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (47/8) outerPositive5N669 outerPositive5N670

private theorem outerPositive5N680 : Covered ⟨⟨(23/4),(47/8)⟩,⟨(410845/8192),(207905/4096)⟩,⟨(731/12800),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (93/16) outerPositive5N681 outerPositive5N682

private theorem outerPositive5N687 : Covered ⟨⟨(95/16),6⟩,⟨(410845/8192),(826655/16384)⟩,⟨(731/12800),(1479/25600)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitJ (207/1600) outerPositive5N688 outerPositive5N689

private theorem outerPositive5N685 : Covered ⟨⟨(47/8),6⟩,⟨(410845/8192),(826655/16384)⟩,⟨(731/12800),(1479/25600)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (95/16) outerPositive5N686 outerPositive5N687

private theorem outerPositive5N696 : Covered ⟨⟨(95/16),6⟩,⟨(410845/8192),(1648345/32768)⟩,⟨(1479/25600),(187/3200)⟩,⟨(207/1600),(437/3200)⟩⟩ :=
  splitR (119/2048) outerPositive5N697 outerPositive5N698

private theorem outerPositive5N695 : Covered ⟨⟨(95/16),6⟩,⟨(410845/8192),(826655/16384)⟩,⟨(1479/25600),(187/3200)⟩,⟨(207/1600),(437/3200)⟩⟩ :=
  splitW (1648345/32768) outerPositive5N696 outerPositive5N699

private theorem outerPositive5N694 : Covered ⟨⟨(95/16),6⟩,⟨(410845/8192),(826655/16384)⟩,⟨(1479/25600),(187/3200)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitJ (437/3200) outerPositive5N695 outerPositive5N700

private theorem outerPositive5N692 : Covered ⟨⟨(47/8),6⟩,⟨(410845/8192),(826655/16384)⟩,⟨(1479/25600),(187/3200)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (95/16) outerPositive5N693 outerPositive5N694

private theorem outerPositive5N690 : Covered ⟨⟨(47/8),6⟩,⟨(410845/8192),(826655/16384)⟩,⟨(1479/25600),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitJ (207/1600) outerPositive5N691 outerPositive5N692

private theorem outerPositive5N684 : Covered ⟨⟨(47/8),6⟩,⟨(410845/8192),(826655/16384)⟩,⟨(731/12800),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (1479/25600) outerPositive5N685 outerPositive5N690

private theorem outerPositive5N702 : Covered ⟨⟨(47/8),6⟩,⟨(826655/16384),(207905/4096)⟩,⟨(731/12800),(1479/25600)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitJ (207/1600) outerPositive5N703 outerPositive5N704

private theorem outerPositive5N708 : Covered ⟨⟨(47/8),6⟩,⟨(826655/16384),(1658275/32768)⟩,⟨(1479/25600),(187/3200)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (95/16) outerPositive5N709 outerPositive5N710

private theorem outerPositive5N707 : Covered ⟨⟨(47/8),6⟩,⟨(826655/16384),(207905/4096)⟩,⟨(1479/25600),(187/3200)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitW (1658275/32768) outerPositive5N708 outerPositive5N711

private theorem outerPositive5N705 : Covered ⟨⟨(47/8),6⟩,⟨(826655/16384),(207905/4096)⟩,⟨(1479/25600),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitJ (207/1600) outerPositive5N706 outerPositive5N707

private theorem outerPositive5N701 : Covered ⟨⟨(47/8),6⟩,⟨(826655/16384),(207905/4096)⟩,⟨(731/12800),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (1479/25600) outerPositive5N702 outerPositive5N705

private theorem outerPositive5N683 : Covered ⟨⟨(47/8),6⟩,⟨(410845/8192),(207905/4096)⟩,⟨(731/12800),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (826655/16384) outerPositive5N684 outerPositive5N701

private theorem outerPositive5N679 : Covered ⟨⟨(23/4),6⟩,⟨(410845/8192),(207905/4096)⟩,⟨(731/12800),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (47/8) outerPositive5N680 outerPositive5N683

private theorem outerPositive5N667 : Covered ⟨⟨(23/4),6⟩,⟨(410845/8192),(207905/4096)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (731/12800) outerPositive5N668 outerPositive5N679

private theorem outerPositive5N625 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (410845/8192) outerPositive5N626 outerPositive5N667

private theorem outerPositive5N595 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(17/320),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (357/6400) outerPositive5N596 outerPositive5N625

private theorem outerPositive5N594 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(17/320),(187/3200)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitJ (23/160) outerPositive5N595 outerPositive5N712

private theorem outerPositive5N593 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(17/320),(187/3200)⟩,⟨(23/200),(23/100)⟩⟩ :=
  splitJ (69/400) outerPositive5N594 outerPositive5N713

private theorem outerPositive5N575 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N576 outerPositive5N593

private theorem outerPositive5N565 : Covered ⟨⟨(11/2),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (23/4) outerPositive5N566 outerPositive5N575

private theorem outerPositive5N721 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(420775/8192)⟩,⟨(17/320),(357/6400)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitA (23/4) outerPositive5N722 outerPositive5N723

private theorem outerPositive5N720 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(17/320),(357/6400)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitW (420775/8192) outerPositive5N721 outerPositive5N724

private theorem outerPositive5N718 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(17/320),(357/6400)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitJ (69/800) outerPositive5N719 outerPositive5N720

private theorem outerPositive5N728 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(420775/8192)⟩,⟨(357/6400),(187/3200)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitA (23/4) outerPositive5N729 outerPositive5N730

private theorem outerPositive5N727 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(357/6400),(187/3200)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitW (420775/8192) outerPositive5N728 outerPositive5N731

private theorem outerPositive5N725 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitJ (69/800) outerPositive5N726 outerPositive5N727

private theorem outerPositive5N717 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(17/320),(187/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitR (357/6400) outerPositive5N718 outerPositive5N725

private theorem outerPositive5N715 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N716 outerPositive5N717

private theorem outerPositive5N738 : Covered ⟨⟨(11/2),(23/4)⟩,⟨(420775/8192),(106435/2048)⟩,⟨(17/320),(357/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (45/8) outerPositive5N739 outerPositive5N740

private theorem outerPositive5N736 : Covered ⟨⟨(11/2),(23/4)⟩,⟨(207905/4096),(106435/2048)⟩,⟨(17/320),(357/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (420775/8192) outerPositive5N737 outerPositive5N738

private theorem outerPositive5N745 : Covered ⟨⟨(23/4),6⟩,⟨(207905/4096),(836585/16384)⟩,⟨(697/12800),(357/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (47/8) outerPositive5N746 outerPositive5N747

private theorem outerPositive5N744 : Covered ⟨⟨(23/4),6⟩,⟨(207905/4096),(420775/8192)⟩,⟨(697/12800),(357/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (836585/16384) outerPositive5N745 outerPositive5N748

private theorem outerPositive5N742 : Covered ⟨⟨(23/4),6⟩,⟨(207905/4096),(420775/8192)⟩,⟨(17/320),(357/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (697/12800) outerPositive5N743 outerPositive5N744

private theorem outerPositive5N751 : Covered ⟨⟨(23/4),6⟩,⟨(420775/8192),(106435/2048)⟩,⟨(697/12800),(357/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (846515/16384) outerPositive5N752 outerPositive5N753

private theorem outerPositive5N749 : Covered ⟨⟨(23/4),6⟩,⟨(420775/8192),(106435/2048)⟩,⟨(17/320),(357/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (697/12800) outerPositive5N750 outerPositive5N751

private theorem outerPositive5N741 : Covered ⟨⟨(23/4),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(17/320),(357/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (420775/8192) outerPositive5N742 outerPositive5N749

private theorem outerPositive5N735 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(17/320),(357/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (23/4) outerPositive5N736 outerPositive5N741

private theorem outerPositive5N761 : Covered ⟨⟨(91/16),(23/4)⟩,⟨(420775/8192),(106435/2048)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (731/12800) outerPositive5N762 outerPositive5N763

private theorem outerPositive5N759 : Covered ⟨⟨(45/8),(23/4)⟩,⟨(420775/8192),(106435/2048)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (91/16) outerPositive5N760 outerPositive5N761

private theorem outerPositive5N757 : Covered ⟨⟨(45/8),(23/4)⟩,⟨(207905/4096),(106435/2048)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (420775/8192) outerPositive5N758 outerPositive5N759

private theorem outerPositive5N755 : Covered ⟨⟨(11/2),(23/4)⟩,⟨(207905/4096),(106435/2048)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (45/8) outerPositive5N756 outerPositive5N757

private theorem outerPositive5N768 : Covered ⟨⟨(23/4),(47/8)⟩,⟨(207905/4096),(836585/16384)⟩,⟨(357/6400),(731/12800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (93/16) outerPositive5N769 outerPositive5N770

private theorem outerPositive5N771 : Covered ⟨⟨(47/8),6⟩,⟨(207905/4096),(836585/16384)⟩,⟨(357/6400),(731/12800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (289/5120) outerPositive5N772 outerPositive5N773

private theorem outerPositive5N767 : Covered ⟨⟨(23/4),6⟩,⟨(207905/4096),(836585/16384)⟩,⟨(357/6400),(731/12800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (47/8) outerPositive5N768 outerPositive5N771

private theorem outerPositive5N774 : Covered ⟨⟨(23/4),6⟩,⟨(836585/16384),(420775/8192)⟩,⟨(357/6400),(731/12800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (289/5120) outerPositive5N775 outerPositive5N776

private theorem outerPositive5N766 : Covered ⟨⟨(23/4),6⟩,⟨(207905/4096),(420775/8192)⟩,⟨(357/6400),(731/12800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (836585/16384) outerPositive5N767 outerPositive5N774

private theorem outerPositive5N781 : Covered ⟨⟨(93/16),(47/8)⟩,⟨(207905/4096),(836585/16384)⟩,⟨(731/12800),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (187/32) outerPositive5N782 outerPositive5N783

private theorem outerPositive5N779 : Covered ⟨⟨(23/4),(47/8)⟩,⟨(207905/4096),(836585/16384)⟩,⟨(731/12800),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (93/16) outerPositive5N780 outerPositive5N781

private theorem outerPositive5N786 : Covered ⟨⟨(47/8),6⟩,⟨(207905/4096),(836585/16384)⟩,⟨(1479/25600),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitJ (207/1600) outerPositive5N787 outerPositive5N788

private theorem outerPositive5N784 : Covered ⟨⟨(47/8),6⟩,⟨(207905/4096),(836585/16384)⟩,⟨(731/12800),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (1479/25600) outerPositive5N785 outerPositive5N786

private theorem outerPositive5N778 : Covered ⟨⟨(23/4),6⟩,⟨(207905/4096),(836585/16384)⟩,⟨(731/12800),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (47/8) outerPositive5N779 outerPositive5N784

private theorem outerPositive5N792 : Covered ⟨⟨(23/4),(47/8)⟩,⟨(836585/16384),(420775/8192)⟩,⟨(731/12800),(187/3200)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (93/16) outerPositive5N793 outerPositive5N794

private theorem outerPositive5N795 : Covered ⟨⟨(47/8),6⟩,⟨(836585/16384),(420775/8192)⟩,⟨(731/12800),(187/3200)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (1479/25600) outerPositive5N796 outerPositive5N797

private theorem outerPositive5N791 : Covered ⟨⟨(23/4),6⟩,⟨(836585/16384),(420775/8192)⟩,⟨(731/12800),(187/3200)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (47/8) outerPositive5N792 outerPositive5N795

private theorem outerPositive5N789 : Covered ⟨⟨(23/4),6⟩,⟨(836585/16384),(420775/8192)⟩,⟨(731/12800),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitJ (207/1600) outerPositive5N790 outerPositive5N791

private theorem outerPositive5N777 : Covered ⟨⟨(23/4),6⟩,⟨(207905/4096),(420775/8192)⟩,⟨(731/12800),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (836585/16384) outerPositive5N778 outerPositive5N789

private theorem outerPositive5N765 : Covered ⟨⟨(23/4),6⟩,⟨(207905/4096),(420775/8192)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (731/12800) outerPositive5N766 outerPositive5N777

private theorem outerPositive5N800 : Covered ⟨⟨(23/4),6⟩,⟨(420775/8192),(846515/16384)⟩,⟨(357/6400),(731/12800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (289/5120) outerPositive5N801 outerPositive5N802

private theorem outerPositive5N799 : Covered ⟨⟨(23/4),6⟩,⟨(420775/8192),(106435/2048)⟩,⟨(357/6400),(731/12800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (846515/16384) outerPositive5N800 outerPositive5N803

private theorem outerPositive5N809 : Covered ⟨⟨(23/4),6⟩,⟨(420775/8192),(846515/16384)⟩,⟨(1479/25600),(187/3200)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (47/8) outerPositive5N810 outerPositive5N811

private theorem outerPositive5N807 : Covered ⟨⟨(23/4),6⟩,⟨(420775/8192),(846515/16384)⟩,⟨(731/12800),(187/3200)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (1479/25600) outerPositive5N808 outerPositive5N809

private theorem outerPositive5N805 : Covered ⟨⟨(23/4),6⟩,⟨(420775/8192),(846515/16384)⟩,⟨(731/12800),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitJ (207/1600) outerPositive5N806 outerPositive5N807

private theorem outerPositive5N814 : Covered ⟨⟨(23/4),6⟩,⟨(846515/16384),(106435/2048)⟩,⟨(731/12800),(187/3200)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (1479/25600) outerPositive5N815 outerPositive5N816

private theorem outerPositive5N812 : Covered ⟨⟨(23/4),6⟩,⟨(846515/16384),(106435/2048)⟩,⟨(731/12800),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitJ (207/1600) outerPositive5N813 outerPositive5N814

private theorem outerPositive5N804 : Covered ⟨⟨(23/4),6⟩,⟨(420775/8192),(106435/2048)⟩,⟨(731/12800),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (846515/16384) outerPositive5N805 outerPositive5N812

private theorem outerPositive5N798 : Covered ⟨⟨(23/4),6⟩,⟨(420775/8192),(106435/2048)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (731/12800) outerPositive5N799 outerPositive5N804

private theorem outerPositive5N764 : Covered ⟨⟨(23/4),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (420775/8192) outerPositive5N765 outerPositive5N798

private theorem outerPositive5N754 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (23/4) outerPositive5N755 outerPositive5N764

private theorem outerPositive5N734 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(17/320),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (357/6400) outerPositive5N735 outerPositive5N754

private theorem outerPositive5N733 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(17/320),(187/3200)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitJ (23/160) outerPositive5N734 outerPositive5N817

private theorem outerPositive5N732 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(17/320),(187/3200)⟩,⟨(23/200),(23/100)⟩⟩ :=
  splitJ (69/400) outerPositive5N733 outerPositive5N818

private theorem outerPositive5N714 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N715 outerPositive5N732

private theorem outerPositive5N564 : Covered ⟨⟨(11/2),6⟩,⟨(50735/1024),(106435/2048)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (207905/4096) outerPositive5N565 outerPositive5N714

private theorem outerPositive5N829 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(410845/8192)⟩,⟨(187/3200),(391/6400)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitR (153/2560) outerPositive5N830 outerPositive5N831

private theorem outerPositive5N827 : Covered ⟨⟨(11/2),6⟩,⟨(50735/1024),(410845/8192)⟩,⟨(187/3200),(391/6400)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitA (23/4) outerPositive5N828 outerPositive5N829

private theorem outerPositive5N832 : Covered ⟨⟨(11/2),6⟩,⟨(410845/8192),(207905/4096)⟩,⟨(187/3200),(391/6400)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitA (23/4) outerPositive5N833 outerPositive5N834

private theorem outerPositive5N826 : Covered ⟨⟨(11/2),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(187/3200),(391/6400)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitW (410845/8192) outerPositive5N827 outerPositive5N832

private theorem outerPositive5N824 : Covered ⟨⟨(11/2),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitJ (69/800) outerPositive5N825 outerPositive5N826

private theorem outerPositive5N840 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(410845/8192)⟩,⟨(391/6400),(51/800)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitR (799/12800) outerPositive5N841 outerPositive5N842

private theorem outerPositive5N839 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(391/6400),(51/800)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitW (410845/8192) outerPositive5N840 outerPositive5N843

private theorem outerPositive5N837 : Covered ⟨⟨(11/2),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(391/6400),(51/800)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitA (23/4) outerPositive5N838 outerPositive5N839

private theorem outerPositive5N835 : Covered ⟨⟨(11/2),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(391/6400),(51/800)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitJ (69/800) outerPositive5N836 outerPositive5N837

private theorem outerPositive5N823 : Covered ⟨⟨(11/2),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(187/3200),(51/800)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitR (391/6400) outerPositive5N824 outerPositive5N835

private theorem outerPositive5N848 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(420775/8192)⟩,⟨(187/3200),(391/6400)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitA (23/4) outerPositive5N849 outerPositive5N850

private theorem outerPositive5N847 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(187/3200),(391/6400)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitW (420775/8192) outerPositive5N848 outerPositive5N851

private theorem outerPositive5N845 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitJ (69/800) outerPositive5N846 outerPositive5N847

private theorem outerPositive5N856 : Covered ⟨⟨(23/4),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(391/6400),(51/800)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitW (420775/8192) outerPositive5N857 outerPositive5N858

private theorem outerPositive5N854 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(391/6400),(51/800)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitA (23/4) outerPositive5N855 outerPositive5N856

private theorem outerPositive5N852 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(391/6400),(51/800)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitJ (69/800) outerPositive5N853 outerPositive5N854

private theorem outerPositive5N844 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(187/3200),(51/800)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitR (391/6400) outerPositive5N845 outerPositive5N852

private theorem outerPositive5N822 : Covered ⟨⟨(11/2),6⟩,⟨(50735/1024),(106435/2048)⟩,⟨(187/3200),(51/800)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitW (207905/4096) outerPositive5N823 outerPositive5N844

private theorem outerPositive5N820 : Covered ⟨⟨(11/2),6⟩,⟨(50735/1024),(106435/2048)⟩,⟨(187/3200),(51/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N821 outerPositive5N822

private theorem outerPositive5N862 : Covered ⟨⟨(11/2),(23/4)⟩,⟨(50735/1024),(207905/4096)⟩,⟨(187/3200),(51/800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitA (45/8) outerPositive5N863 outerPositive5N864

private theorem outerPositive5N869 : Covered ⟨⟨(23/4),(47/8)⟩,⟨(50735/1024),(410845/8192)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (816725/16384) outerPositive5N870 outerPositive5N871

private theorem outerPositive5N880 : Covered ⟨⟨(191/32),6⟩,⟨(1628485/32768),(816725/16384)⟩,⟨(187/3200),(153/2560)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (1513/25600) outerPositive5N881 outerPositive5N882

private theorem outerPositive5N878 : Covered ⟨⟨(191/32),6⟩,⟨(50735/1024),(816725/16384)⟩,⟨(187/3200),(153/2560)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (1628485/32768) outerPositive5N879 outerPositive5N880

private theorem outerPositive5N876 : Covered ⟨⟨(95/16),6⟩,⟨(50735/1024),(816725/16384)⟩,⟨(187/3200),(153/2560)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (191/32) outerPositive5N877 outerPositive5N878

private theorem outerPositive5N874 : Covered ⟨⟨(47/8),6⟩,⟨(50735/1024),(816725/16384)⟩,⟨(187/3200),(153/2560)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (95/16) outerPositive5N875 outerPositive5N876

private theorem outerPositive5N886 : Covered ⟨⟨(95/16),6⟩,⟨(816725/16384),(410845/8192)⟩,⟨(187/3200),(153/2560)⟩,⟨(23/200),(207/1600)⟩⟩ :=
  splitR (1513/25600) outerPositive5N887 outerPositive5N888

private theorem outerPositive5N891 : Covered ⟨⟨(95/16),6⟩,⟨(816725/16384),(1638415/32768)⟩,⟨(187/3200),(1513/25600)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (191/32) outerPositive5N892 outerPositive5N893

private theorem outerPositive5N898 : Covered ⟨⟨(191/32),6⟩,⟨(1638415/32768),(410845/8192)⟩,⟨(3009/51200),(1513/25600)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitW (3281795/65536) outerPositive5N899 outerPositive5N900

private theorem outerPositive5N896 : Covered ⟨⟨(191/32),6⟩,⟨(1638415/32768),(410845/8192)⟩,⟨(187/3200),(1513/25600)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (3009/51200) outerPositive5N897 outerPositive5N898

private theorem outerPositive5N894 : Covered ⟨⟨(95/16),6⟩,⟨(1638415/32768),(410845/8192)⟩,⟨(187/3200),(1513/25600)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (191/32) outerPositive5N895 outerPositive5N896

private theorem outerPositive5N890 : Covered ⟨⟨(95/16),6⟩,⟨(816725/16384),(410845/8192)⟩,⟨(187/3200),(1513/25600)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitW (1638415/32768) outerPositive5N891 outerPositive5N894

private theorem outerPositive5N907 : Covered ⟨⟨(383/64),6⟩,⟨(816725/16384),(1638415/32768)⟩,⟨(1513/25600),(153/2560)⟩,⟨(207/1600),(437/3200)⟩⟩ :=
  splitW (3271865/65536) outerPositive5N908 outerPositive5N909

private theorem outerPositive5N905 : Covered ⟨⟨(191/32),6⟩,⟨(816725/16384),(1638415/32768)⟩,⟨(1513/25600),(153/2560)⟩,⟨(207/1600),(437/3200)⟩⟩ :=
  splitA (383/64) outerPositive5N906 outerPositive5N907

private theorem outerPositive5N904 : Covered ⟨⟨(191/32),6⟩,⟨(816725/16384),(1638415/32768)⟩,⟨(1513/25600),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitJ (437/3200) outerPositive5N905 outerPositive5N910

private theorem outerPositive5N902 : Covered ⟨⟨(95/16),6⟩,⟨(816725/16384),(1638415/32768)⟩,⟨(1513/25600),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (191/32) outerPositive5N903 outerPositive5N904

private theorem outerPositive5N916 : Covered ⟨⟨(191/32),6⟩,⟨(3281795/65536),(410845/8192)⟩,⟨(1513/25600),(3043/51200)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (383/64) outerPositive5N917 outerPositive5N918

private theorem outerPositive5N914 : Covered ⟨⟨(191/32),6⟩,⟨(1638415/32768),(410845/8192)⟩,⟨(1513/25600),(3043/51200)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitW (3281795/65536) outerPositive5N915 outerPositive5N916

private theorem outerPositive5N920 : Covered ⟨⟨(191/32),6⟩,⟨(1638415/32768),(3281795/65536)⟩,⟨(3043/51200),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (383/64) outerPositive5N921 outerPositive5N922

private theorem outerPositive5N928 : Covered ⟨⟨(383/64),6⟩,⟨(3281795/65536),(410845/8192)⟩,⟨(3043/51200),(153/2560)⟩,⟨(437/3200),(897/6400)⟩⟩ :=
  splitR (6103/102400) outerPositive5N929 outerPositive5N930

private theorem outerPositive5N927 : Covered ⟨⟨(383/64),6⟩,⟨(3281795/65536),(410845/8192)⟩,⟨(3043/51200),(153/2560)⟩,⟨(437/3200),(23/160)⟩⟩ :=
  splitJ (897/6400) outerPositive5N928 outerPositive5N931

private theorem outerPositive5N925 : Covered ⟨⟨(191/32),6⟩,⟨(3281795/65536),(410845/8192)⟩,⟨(3043/51200),(153/2560)⟩,⟨(437/3200),(23/160)⟩⟩ :=
  splitA (383/64) outerPositive5N926 outerPositive5N927

private theorem outerPositive5N923 : Covered ⟨⟨(191/32),6⟩,⟨(3281795/65536),(410845/8192)⟩,⟨(3043/51200),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitJ (437/3200) outerPositive5N924 outerPositive5N925

private theorem outerPositive5N919 : Covered ⟨⟨(191/32),6⟩,⟨(1638415/32768),(410845/8192)⟩,⟨(3043/51200),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitW (3281795/65536) outerPositive5N920 outerPositive5N923

private theorem outerPositive5N913 : Covered ⟨⟨(191/32),6⟩,⟨(1638415/32768),(410845/8192)⟩,⟨(1513/25600),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (3043/51200) outerPositive5N914 outerPositive5N919

private theorem outerPositive5N911 : Covered ⟨⟨(95/16),6⟩,⟨(1638415/32768),(410845/8192)⟩,⟨(1513/25600),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (191/32) outerPositive5N912 outerPositive5N913

private theorem outerPositive5N901 : Covered ⟨⟨(95/16),6⟩,⟨(816725/16384),(410845/8192)⟩,⟨(1513/25600),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitW (1638415/32768) outerPositive5N902 outerPositive5N911

private theorem outerPositive5N889 : Covered ⟨⟨(95/16),6⟩,⟨(816725/16384),(410845/8192)⟩,⟨(187/3200),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (1513/25600) outerPositive5N890 outerPositive5N901

private theorem outerPositive5N885 : Covered ⟨⟨(95/16),6⟩,⟨(816725/16384),(410845/8192)⟩,⟨(187/3200),(153/2560)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitJ (207/1600) outerPositive5N886 outerPositive5N889

private theorem outerPositive5N883 : Covered ⟨⟨(47/8),6⟩,⟨(816725/16384),(410845/8192)⟩,⟨(187/3200),(153/2560)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (95/16) outerPositive5N884 outerPositive5N885

private theorem outerPositive5N873 : Covered ⟨⟨(47/8),6⟩,⟨(50735/1024),(410845/8192)⟩,⟨(187/3200),(153/2560)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (816725/16384) outerPositive5N874 outerPositive5N883

private theorem outerPositive5N940 : Covered ⟨⟨(191/32),6⟩,⟨(1628485/32768),(816725/16384)⟩,⟨(153/2560),(1547/25600)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitJ (207/1600) outerPositive5N941 outerPositive5N942

private theorem outerPositive5N938 : Covered ⟨⟨(95/16),6⟩,⟨(1628485/32768),(816725/16384)⟩,⟨(153/2560),(1547/25600)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (191/32) outerPositive5N939 outerPositive5N940

private theorem outerPositive5N936 : Covered ⟨⟨(95/16),6⟩,⟨(50735/1024),(816725/16384)⟩,⟨(153/2560),(1547/25600)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (1628485/32768) outerPositive5N937 outerPositive5N938

private theorem outerPositive5N943 : Covered ⟨⟨(95/16),6⟩,⟨(50735/1024),(816725/16384)⟩,⟨(1547/25600),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (1628485/32768) outerPositive5N944 outerPositive5N945

private theorem outerPositive5N935 : Covered ⟨⟨(95/16),6⟩,⟨(50735/1024),(816725/16384)⟩,⟨(153/2560),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (1547/25600) outerPositive5N936 outerPositive5N943

private theorem outerPositive5N933 : Covered ⟨⟨(47/8),6⟩,⟨(50735/1024),(816725/16384)⟩,⟨(153/2560),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (95/16) outerPositive5N934 outerPositive5N935

private theorem outerPositive5N955 : Covered ⟨⟨(191/32),6⟩,⟨(816725/16384),(1638415/32768)⟩,⟨(153/2560),(3077/51200)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (383/64) outerPositive5N956 outerPositive5N957

private theorem outerPositive5N954 : Covered ⟨⟨(191/32),6⟩,⟨(816725/16384),(1638415/32768)⟩,⟨(153/2560),(1547/25600)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (3077/51200) outerPositive5N955 outerPositive5N958

private theorem outerPositive5N952 : Covered ⟨⟨(95/16),6⟩,⟨(816725/16384),(1638415/32768)⟩,⟨(153/2560),(1547/25600)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (191/32) outerPositive5N953 outerPositive5N954

private theorem outerPositive5N963 : Covered ⟨⟨(191/32),6⟩,⟨(1638415/32768),(3281795/65536)⟩,⟨(153/2560),(3077/51200)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (6137/102400) outerPositive5N964 outerPositive5N965

private theorem outerPositive5N967 : Covered ⟨⟨(191/32),6⟩,⟨(3281795/65536),(410845/8192)⟩,⟨(153/2560),(6137/102400)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (383/64) outerPositive5N968 outerPositive5N969

private theorem outerPositive5N966 : Covered ⟨⟨(191/32),6⟩,⟨(3281795/65536),(410845/8192)⟩,⟨(153/2560),(3077/51200)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (6137/102400) outerPositive5N967 outerPositive5N970

private theorem outerPositive5N962 : Covered ⟨⟨(191/32),6⟩,⟨(1638415/32768),(410845/8192)⟩,⟨(153/2560),(3077/51200)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitW (3281795/65536) outerPositive5N963 outerPositive5N966

private theorem outerPositive5N960 : Covered ⟨⟨(95/16),6⟩,⟨(1638415/32768),(410845/8192)⟩,⟨(153/2560),(3077/51200)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (191/32) outerPositive5N961 outerPositive5N962

private theorem outerPositive5N959 : Covered ⟨⟨(95/16),6⟩,⟨(1638415/32768),(410845/8192)⟩,⟨(153/2560),(1547/25600)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (3077/51200) outerPositive5N960 outerPositive5N971

private theorem outerPositive5N951 : Covered ⟨⟨(95/16),6⟩,⟨(816725/16384),(410845/8192)⟩,⟨(153/2560),(1547/25600)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitW (1638415/32768) outerPositive5N952 outerPositive5N959

private theorem outerPositive5N949 : Covered ⟨⟨(95/16),6⟩,⟨(816725/16384),(410845/8192)⟩,⟨(153/2560),(1547/25600)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitJ (207/1600) outerPositive5N950 outerPositive5N951

private theorem outerPositive5N947 : Covered ⟨⟨(47/8),6⟩,⟨(816725/16384),(410845/8192)⟩,⟨(153/2560),(1547/25600)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (95/16) outerPositive5N948 outerPositive5N949

private theorem outerPositive5N974 : Covered ⟨⟨(95/16),6⟩,⟨(816725/16384),(410845/8192)⟩,⟨(1547/25600),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (1638415/32768) outerPositive5N975 outerPositive5N976

private theorem outerPositive5N972 : Covered ⟨⟨(47/8),6⟩,⟨(816725/16384),(410845/8192)⟩,⟨(1547/25600),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (95/16) outerPositive5N973 outerPositive5N974

private theorem outerPositive5N946 : Covered ⟨⟨(47/8),6⟩,⟨(816725/16384),(410845/8192)⟩,⟨(153/2560),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (1547/25600) outerPositive5N947 outerPositive5N972

private theorem outerPositive5N932 : Covered ⟨⟨(47/8),6⟩,⟨(50735/1024),(410845/8192)⟩,⟨(153/2560),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (816725/16384) outerPositive5N933 outerPositive5N946

private theorem outerPositive5N872 : Covered ⟨⟨(47/8),6⟩,⟨(50735/1024),(410845/8192)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (153/2560) outerPositive5N873 outerPositive5N932

private theorem outerPositive5N868 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(410845/8192)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (47/8) outerPositive5N869 outerPositive5N872

private theorem outerPositive5N981 : Covered ⟨⟨(93/16),(47/8)⟩,⟨(410845/8192),(207905/4096)⟩,⟨(187/3200),(153/2560)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (826655/16384) outerPositive5N982 outerPositive5N983

private theorem outerPositive5N979 : Covered ⟨⟨(23/4),(47/8)⟩,⟨(410845/8192),(207905/4096)⟩,⟨(187/3200),(153/2560)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (93/16) outerPositive5N980 outerPositive5N981

private theorem outerPositive5N985 : Covered ⟨⟨(47/8),6⟩,⟨(410845/8192),(207905/4096)⟩,⟨(187/3200),(153/2560)⟩,⟨(23/200),(207/1600)⟩⟩ :=
  splitW (826655/16384) outerPositive5N986 outerPositive5N987

private theorem outerPositive5N995 : Covered ⟨⟨(95/16),6⟩,⟨(410845/8192),(1648345/32768)⟩,⟨(3009/51200),(1513/25600)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (191/32) outerPositive5N996 outerPositive5N997

private theorem outerPositive5N993 : Covered ⟨⟨(95/16),6⟩,⟨(410845/8192),(1648345/32768)⟩,⟨(187/3200),(1513/25600)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (3009/51200) outerPositive5N994 outerPositive5N995

private theorem outerPositive5N998 : Covered ⟨⟨(95/16),6⟩,⟨(1648345/32768),(826655/16384)⟩,⟨(187/3200),(1513/25600)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (3009/51200) outerPositive5N999 outerPositive5N1000

private theorem outerPositive5N992 : Covered ⟨⟨(95/16),6⟩,⟨(410845/8192),(826655/16384)⟩,⟨(187/3200),(1513/25600)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitW (1648345/32768) outerPositive5N993 outerPositive5N998

private theorem outerPositive5N990 : Covered ⟨⟨(47/8),6⟩,⟨(410845/8192),(826655/16384)⟩,⟨(187/3200),(1513/25600)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (95/16) outerPositive5N991 outerPositive5N992

private theorem outerPositive5N1002 : Covered ⟨⟨(47/8),(95/16)⟩,⟨(410845/8192),(826655/16384)⟩,⟨(1513/25600),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (189/32) outerPositive5N1003 outerPositive5N1004

private theorem outerPositive5N1009 : Covered ⟨⟨(191/32),6⟩,⟨(410845/8192),(1648345/32768)⟩,⟨(1513/25600),(3043/51200)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitJ (437/3200) outerPositive5N1010 outerPositive5N1011

private theorem outerPositive5N1007 : Covered ⟨⟨(95/16),6⟩,⟨(410845/8192),(1648345/32768)⟩,⟨(1513/25600),(3043/51200)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (191/32) outerPositive5N1008 outerPositive5N1009

private theorem outerPositive5N1018 : Covered ⟨⟨(191/32),6⟩,⟨(410845/8192),(3291725/65536)⟩,⟨(3043/51200),(153/2560)⟩,⟨(437/3200),(897/6400)⟩⟩ :=
  splitR (6103/102400) outerPositive5N1019 outerPositive5N1020

private theorem outerPositive5N1017 : Covered ⟨⟨(191/32),6⟩,⟨(410845/8192),(1648345/32768)⟩,⟨(3043/51200),(153/2560)⟩,⟨(437/3200),(897/6400)⟩⟩ :=
  splitW (3291725/65536) outerPositive5N1018 outerPositive5N1021

private theorem outerPositive5N1016 : Covered ⟨⟨(191/32),6⟩,⟨(410845/8192),(1648345/32768)⟩,⟨(3043/51200),(153/2560)⟩,⟨(437/3200),(23/160)⟩⟩ :=
  splitJ (897/6400) outerPositive5N1017 outerPositive5N1022

private theorem outerPositive5N1014 : Covered ⟨⟨(191/32),6⟩,⟨(410845/8192),(1648345/32768)⟩,⟨(3043/51200),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitJ (437/3200) outerPositive5N1015 outerPositive5N1016

private theorem outerPositive5N1012 : Covered ⟨⟨(95/16),6⟩,⟨(410845/8192),(1648345/32768)⟩,⟨(3043/51200),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (191/32) outerPositive5N1013 outerPositive5N1014

private theorem outerPositive5N1006 : Covered ⟨⟨(95/16),6⟩,⟨(410845/8192),(1648345/32768)⟩,⟨(1513/25600),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (3043/51200) outerPositive5N1007 outerPositive5N1012

private theorem outerPositive5N1024 : Covered ⟨⟨(95/16),6⟩,⟨(1648345/32768),(826655/16384)⟩,⟨(1513/25600),(3043/51200)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitJ (437/3200) outerPositive5N1025 outerPositive5N1026

private theorem outerPositive5N1031 : Covered ⟨⟨(95/16),6⟩,⟨(1648345/32768),(3301655/65536)⟩,⟨(3043/51200),(153/2560)⟩,⟨(437/3200),(897/6400)⟩⟩ :=
  splitA (191/32) outerPositive5N1032 outerPositive5N1033

private theorem outerPositive5N1030 : Covered ⟨⟨(95/16),6⟩,⟨(1648345/32768),(826655/16384)⟩,⟨(3043/51200),(153/2560)⟩,⟨(437/3200),(897/6400)⟩⟩ :=
  splitW (3301655/65536) outerPositive5N1031 outerPositive5N1034

private theorem outerPositive5N1029 : Covered ⟨⟨(95/16),6⟩,⟨(1648345/32768),(826655/16384)⟩,⟨(3043/51200),(153/2560)⟩,⟨(437/3200),(23/160)⟩⟩ :=
  splitJ (897/6400) outerPositive5N1030 outerPositive5N1035

private theorem outerPositive5N1027 : Covered ⟨⟨(95/16),6⟩,⟨(1648345/32768),(826655/16384)⟩,⟨(3043/51200),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitJ (437/3200) outerPositive5N1028 outerPositive5N1029

private theorem outerPositive5N1023 : Covered ⟨⟨(95/16),6⟩,⟨(1648345/32768),(826655/16384)⟩,⟨(1513/25600),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (3043/51200) outerPositive5N1024 outerPositive5N1027

private theorem outerPositive5N1005 : Covered ⟨⟨(95/16),6⟩,⟨(410845/8192),(826655/16384)⟩,⟨(1513/25600),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitW (1648345/32768) outerPositive5N1006 outerPositive5N1023

private theorem outerPositive5N1001 : Covered ⟨⟨(47/8),6⟩,⟨(410845/8192),(826655/16384)⟩,⟨(1513/25600),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (95/16) outerPositive5N1002 outerPositive5N1005

private theorem outerPositive5N989 : Covered ⟨⟨(47/8),6⟩,⟨(410845/8192),(826655/16384)⟩,⟨(187/3200),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (1513/25600) outerPositive5N990 outerPositive5N1001

private theorem outerPositive5N1040 : Covered ⟨⟨(95/16),6⟩,⟨(826655/16384),(1658275/32768)⟩,⟨(187/3200),(1513/25600)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (3009/51200) outerPositive5N1041 outerPositive5N1042

private theorem outerPositive5N1038 : Covered ⟨⟨(47/8),6⟩,⟨(826655/16384),(1658275/32768)⟩,⟨(187/3200),(1513/25600)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (95/16) outerPositive5N1039 outerPositive5N1040

private theorem outerPositive5N1043 : Covered ⟨⟨(47/8),6⟩,⟨(1658275/32768),(207905/4096)⟩,⟨(187/3200),(1513/25600)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (95/16) outerPositive5N1044 outerPositive5N1045

private theorem outerPositive5N1037 : Covered ⟨⟨(47/8),6⟩,⟨(826655/16384),(207905/4096)⟩,⟨(187/3200),(1513/25600)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitW (1658275/32768) outerPositive5N1038 outerPositive5N1043

private theorem outerPositive5N1048 : Covered ⟨⟨(47/8),(95/16)⟩,⟨(826655/16384),(1658275/32768)⟩,⟨(1513/25600),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (189/32) outerPositive5N1049 outerPositive5N1050

private theorem outerPositive5N1053 : Covered ⟨⟨(95/16),6⟩,⟨(826655/16384),(1658275/32768)⟩,⟨(3043/51200),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitJ (437/3200) outerPositive5N1054 outerPositive5N1055

private theorem outerPositive5N1051 : Covered ⟨⟨(95/16),6⟩,⟨(826655/16384),(1658275/32768)⟩,⟨(1513/25600),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (3043/51200) outerPositive5N1052 outerPositive5N1053

private theorem outerPositive5N1047 : Covered ⟨⟨(47/8),6⟩,⟨(826655/16384),(1658275/32768)⟩,⟨(1513/25600),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (95/16) outerPositive5N1048 outerPositive5N1051

private theorem outerPositive5N1057 : Covered ⟨⟨(47/8),6⟩,⟨(1658275/32768),(207905/4096)⟩,⟨(1513/25600),(3043/51200)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (95/16) outerPositive5N1058 outerPositive5N1059

private theorem outerPositive5N1060 : Covered ⟨⟨(47/8),6⟩,⟨(1658275/32768),(207905/4096)⟩,⟨(3043/51200),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (95/16) outerPositive5N1061 outerPositive5N1062

private theorem outerPositive5N1056 : Covered ⟨⟨(47/8),6⟩,⟨(1658275/32768),(207905/4096)⟩,⟨(1513/25600),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (3043/51200) outerPositive5N1057 outerPositive5N1060

private theorem outerPositive5N1046 : Covered ⟨⟨(47/8),6⟩,⟨(826655/16384),(207905/4096)⟩,⟨(1513/25600),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitW (1658275/32768) outerPositive5N1047 outerPositive5N1056

private theorem outerPositive5N1036 : Covered ⟨⟨(47/8),6⟩,⟨(826655/16384),(207905/4096)⟩,⟨(187/3200),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (1513/25600) outerPositive5N1037 outerPositive5N1046

private theorem outerPositive5N988 : Covered ⟨⟨(47/8),6⟩,⟨(410845/8192),(207905/4096)⟩,⟨(187/3200),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitW (826655/16384) outerPositive5N989 outerPositive5N1036

private theorem outerPositive5N984 : Covered ⟨⟨(47/8),6⟩,⟨(410845/8192),(207905/4096)⟩,⟨(187/3200),(153/2560)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitJ (207/1600) outerPositive5N985 outerPositive5N988

private theorem outerPositive5N978 : Covered ⟨⟨(23/4),6⟩,⟨(410845/8192),(207905/4096)⟩,⟨(187/3200),(153/2560)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (47/8) outerPositive5N979 outerPositive5N984

private theorem outerPositive5N1064 : Covered ⟨⟨(23/4),(47/8)⟩,⟨(410845/8192),(207905/4096)⟩,⟨(153/2560),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (826655/16384) outerPositive5N1065 outerPositive5N1066

private theorem outerPositive5N1069 : Covered ⟨⟨(47/8),6⟩,⟨(410845/8192),(826655/16384)⟩,⟨(153/2560),(391/6400)⟩,⟨(23/200),(207/1600)⟩⟩ :=
  splitR (1547/25600) outerPositive5N1070 outerPositive5N1071

private theorem outerPositive5N1068 : Covered ⟨⟨(47/8),6⟩,⟨(410845/8192),(207905/4096)⟩,⟨(153/2560),(391/6400)⟩,⟨(23/200),(207/1600)⟩⟩ :=
  splitW (826655/16384) outerPositive5N1069 outerPositive5N1072

private theorem outerPositive5N1082 : Covered ⟨⟨(191/32),6⟩,⟨(410845/8192),(3291725/65536)⟩,⟨(153/2560),(3077/51200)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (6137/102400) outerPositive5N1083 outerPositive5N1084

private theorem outerPositive5N1085 : Covered ⟨⟨(191/32),6⟩,⟨(3291725/65536),(1648345/32768)⟩,⟨(153/2560),(3077/51200)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (6137/102400) outerPositive5N1086 outerPositive5N1087

private theorem outerPositive5N1081 : Covered ⟨⟨(191/32),6⟩,⟨(410845/8192),(1648345/32768)⟩,⟨(153/2560),(3077/51200)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitW (3291725/65536) outerPositive5N1082 outerPositive5N1085

private theorem outerPositive5N1079 : Covered ⟨⟨(95/16),6⟩,⟨(410845/8192),(1648345/32768)⟩,⟨(153/2560),(3077/51200)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (191/32) outerPositive5N1080 outerPositive5N1081

private theorem outerPositive5N1090 : Covered ⟨⟨(191/32),6⟩,⟨(1648345/32768),(826655/16384)⟩,⟨(153/2560),(3077/51200)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitW (3301655/65536) outerPositive5N1091 outerPositive5N1092

private theorem outerPositive5N1088 : Covered ⟨⟨(95/16),6⟩,⟨(1648345/32768),(826655/16384)⟩,⟨(153/2560),(3077/51200)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (191/32) outerPositive5N1089 outerPositive5N1090

private theorem outerPositive5N1078 : Covered ⟨⟨(95/16),6⟩,⟨(410845/8192),(826655/16384)⟩,⟨(153/2560),(3077/51200)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitW (1648345/32768) outerPositive5N1079 outerPositive5N1088

private theorem outerPositive5N1093 : Covered ⟨⟨(95/16),6⟩,⟨(410845/8192),(826655/16384)⟩,⟨(3077/51200),(1547/25600)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitW (1648345/32768) outerPositive5N1094 outerPositive5N1095

private theorem outerPositive5N1077 : Covered ⟨⟨(95/16),6⟩,⟨(410845/8192),(826655/16384)⟩,⟨(153/2560),(1547/25600)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (3077/51200) outerPositive5N1078 outerPositive5N1093

private theorem outerPositive5N1075 : Covered ⟨⟨(47/8),6⟩,⟨(410845/8192),(826655/16384)⟩,⟨(153/2560),(1547/25600)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (95/16) outerPositive5N1076 outerPositive5N1077

private theorem outerPositive5N1098 : Covered ⟨⟨(95/16),6⟩,⟨(410845/8192),(826655/16384)⟩,⟨(1547/25600),(391/6400)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (3111/51200) outerPositive5N1099 outerPositive5N1100

private theorem outerPositive5N1096 : Covered ⟨⟨(47/8),6⟩,⟨(410845/8192),(826655/16384)⟩,⟨(1547/25600),(391/6400)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (95/16) outerPositive5N1097 outerPositive5N1098

private theorem outerPositive5N1074 : Covered ⟨⟨(47/8),6⟩,⟨(410845/8192),(826655/16384)⟩,⟨(153/2560),(391/6400)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (1547/25600) outerPositive5N1075 outerPositive5N1096

private theorem outerPositive5N1108 : Covered ⟨⟨(191/32),6⟩,⟨(826655/16384),(1658275/32768)⟩,⟨(153/2560),(3077/51200)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitW (3311585/65536) outerPositive5N1109 outerPositive5N1110

private theorem outerPositive5N1106 : Covered ⟨⟨(95/16),6⟩,⟨(826655/16384),(1658275/32768)⟩,⟨(153/2560),(3077/51200)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (191/32) outerPositive5N1107 outerPositive5N1108

private theorem outerPositive5N1111 : Covered ⟨⟨(95/16),6⟩,⟨(1658275/32768),(207905/4096)⟩,⟨(153/2560),(3077/51200)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (191/32) outerPositive5N1112 outerPositive5N1113

private theorem outerPositive5N1105 : Covered ⟨⟨(95/16),6⟩,⟨(826655/16384),(207905/4096)⟩,⟨(153/2560),(3077/51200)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitW (1658275/32768) outerPositive5N1106 outerPositive5N1111

private theorem outerPositive5N1114 : Covered ⟨⟨(95/16),6⟩,⟨(826655/16384),(207905/4096)⟩,⟨(3077/51200),(1547/25600)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitW (1658275/32768) outerPositive5N1115 outerPositive5N1116

private theorem outerPositive5N1104 : Covered ⟨⟨(95/16),6⟩,⟨(826655/16384),(207905/4096)⟩,⟨(153/2560),(1547/25600)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (3077/51200) outerPositive5N1105 outerPositive5N1114

private theorem outerPositive5N1102 : Covered ⟨⟨(47/8),6⟩,⟨(826655/16384),(207905/4096)⟩,⟨(153/2560),(1547/25600)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (95/16) outerPositive5N1103 outerPositive5N1104

private theorem outerPositive5N1117 : Covered ⟨⟨(47/8),6⟩,⟨(826655/16384),(207905/4096)⟩,⟨(1547/25600),(391/6400)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (95/16) outerPositive5N1118 outerPositive5N1119

private theorem outerPositive5N1101 : Covered ⟨⟨(47/8),6⟩,⟨(826655/16384),(207905/4096)⟩,⟨(153/2560),(391/6400)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (1547/25600) outerPositive5N1102 outerPositive5N1117

private theorem outerPositive5N1073 : Covered ⟨⟨(47/8),6⟩,⟨(410845/8192),(207905/4096)⟩,⟨(153/2560),(391/6400)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitW (826655/16384) outerPositive5N1074 outerPositive5N1101

private theorem outerPositive5N1067 : Covered ⟨⟨(47/8),6⟩,⟨(410845/8192),(207905/4096)⟩,⟨(153/2560),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitJ (207/1600) outerPositive5N1068 outerPositive5N1073

private theorem outerPositive5N1063 : Covered ⟨⟨(23/4),6⟩,⟨(410845/8192),(207905/4096)⟩,⟨(153/2560),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (47/8) outerPositive5N1064 outerPositive5N1067

private theorem outerPositive5N977 : Covered ⟨⟨(23/4),6⟩,⟨(410845/8192),(207905/4096)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (153/2560) outerPositive5N978 outerPositive5N1063

private theorem outerPositive5N867 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (410845/8192) outerPositive5N868 outerPositive5N977

private theorem outerPositive5N866 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitJ (23/160) outerPositive5N867 outerPositive5N1120

private theorem outerPositive5N1127 : Covered ⟨⟨(47/8),6⟩,⟨(50735/1024),(816725/16384)⟩,⟨(391/6400),(799/12800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (1581/25600) outerPositive5N1128 outerPositive5N1129

private theorem outerPositive5N1126 : Covered ⟨⟨(47/8),6⟩,⟨(50735/1024),(410845/8192)⟩,⟨(391/6400),(799/12800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (816725/16384) outerPositive5N1127 outerPositive5N1130

private theorem outerPositive5N1125 : Covered ⟨⟨(47/8),6⟩,⟨(50735/1024),(410845/8192)⟩,⟨(391/6400),(799/12800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitJ (23/160) outerPositive5N1126 outerPositive5N1131

private theorem outerPositive5N1123 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(410845/8192)⟩,⟨(391/6400),(799/12800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitA (47/8) outerPositive5N1124 outerPositive5N1125

private theorem outerPositive5N1122 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(410845/8192)⟩,⟨(391/6400),(51/800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitR (799/12800) outerPositive5N1123 outerPositive5N1132

private theorem outerPositive5N1137 : Covered ⟨⟨(47/8),6⟩,⟨(410845/8192),(207905/4096)⟩,⟨(391/6400),(799/12800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (826655/16384) outerPositive5N1138 outerPositive5N1139

private theorem outerPositive5N1136 : Covered ⟨⟨(47/8),6⟩,⟨(410845/8192),(207905/4096)⟩,⟨(391/6400),(799/12800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitJ (23/160) outerPositive5N1137 outerPositive5N1140

private theorem outerPositive5N1134 : Covered ⟨⟨(23/4),6⟩,⟨(410845/8192),(207905/4096)⟩,⟨(391/6400),(799/12800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitA (47/8) outerPositive5N1135 outerPositive5N1136

private theorem outerPositive5N1133 : Covered ⟨⟨(23/4),6⟩,⟨(410845/8192),(207905/4096)⟩,⟨(391/6400),(51/800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitR (799/12800) outerPositive5N1134 outerPositive5N1141

private theorem outerPositive5N1121 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(391/6400),(51/800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitW (410845/8192) outerPositive5N1122 outerPositive5N1133

private theorem outerPositive5N865 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(187/3200),(51/800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitR (391/6400) outerPositive5N866 outerPositive5N1121

private theorem outerPositive5N861 : Covered ⟨⟨(11/2),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(187/3200),(51/800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitA (23/4) outerPositive5N862 outerPositive5N865

private theorem outerPositive5N1149 : Covered ⟨⟨(45/8),(23/4)⟩,⟨(420775/8192),(106435/2048)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (153/2560) outerPositive5N1150 outerPositive5N1151

private theorem outerPositive5N1147 : Covered ⟨⟨(45/8),(23/4)⟩,⟨(207905/4096),(106435/2048)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (420775/8192) outerPositive5N1148 outerPositive5N1149

private theorem outerPositive5N1146 : Covered ⟨⟨(45/8),(23/4)⟩,⟨(207905/4096),(106435/2048)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitJ (23/160) outerPositive5N1147 outerPositive5N1152

private theorem outerPositive5N1144 : Covered ⟨⟨(11/2),(23/4)⟩,⟨(207905/4096),(106435/2048)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitA (45/8) outerPositive5N1145 outerPositive5N1146

private theorem outerPositive5N1157 : Covered ⟨⟨(23/4),6⟩,⟨(207905/4096),(420775/8192)⟩,⟨(187/3200),(153/2560)⟩,⟨(23/200),(207/1600)⟩⟩ :=
  splitW (836585/16384) outerPositive5N1158 outerPositive5N1159

private theorem outerPositive5N1164 : Covered ⟨⟨(93/16),(47/8)⟩,⟨(207905/4096),(836585/16384)⟩,⟨(187/3200),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (1513/25600) outerPositive5N1165 outerPositive5N1166

private theorem outerPositive5N1162 : Covered ⟨⟨(23/4),(47/8)⟩,⟨(207905/4096),(836585/16384)⟩,⟨(187/3200),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (93/16) outerPositive5N1163 outerPositive5N1164

private theorem outerPositive5N1169 : Covered ⟨⟨(47/8),6⟩,⟨(207905/4096),(1668205/32768)⟩,⟨(187/3200),(1513/25600)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (3009/51200) outerPositive5N1170 outerPositive5N1171

private theorem outerPositive5N1168 : Covered ⟨⟨(47/8),6⟩,⟨(207905/4096),(836585/16384)⟩,⟨(187/3200),(1513/25600)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitW (1668205/32768) outerPositive5N1169 outerPositive5N1172

private theorem outerPositive5N1176 : Covered ⟨⟨(47/8),6⟩,⟨(207905/4096),(1668205/32768)⟩,⟨(3043/51200),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (95/16) outerPositive5N1177 outerPositive5N1178

private theorem outerPositive5N1174 : Covered ⟨⟨(47/8),6⟩,⟨(207905/4096),(1668205/32768)⟩,⟨(1513/25600),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (3043/51200) outerPositive5N1175 outerPositive5N1176

private theorem outerPositive5N1179 : Covered ⟨⟨(47/8),6⟩,⟨(1668205/32768),(836585/16384)⟩,⟨(1513/25600),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (3043/51200) outerPositive5N1180 outerPositive5N1181

private theorem outerPositive5N1173 : Covered ⟨⟨(47/8),6⟩,⟨(207905/4096),(836585/16384)⟩,⟨(1513/25600),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitW (1668205/32768) outerPositive5N1174 outerPositive5N1179

private theorem outerPositive5N1167 : Covered ⟨⟨(47/8),6⟩,⟨(207905/4096),(836585/16384)⟩,⟨(187/3200),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (1513/25600) outerPositive5N1168 outerPositive5N1173

private theorem outerPositive5N1161 : Covered ⟨⟨(23/4),6⟩,⟨(207905/4096),(836585/16384)⟩,⟨(187/3200),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (47/8) outerPositive5N1162 outerPositive5N1167

private theorem outerPositive5N1184 : Covered ⟨⟨(23/4),(47/8)⟩,⟨(836585/16384),(420775/8192)⟩,⟨(187/3200),(1513/25600)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (93/16) outerPositive5N1185 outerPositive5N1186

private theorem outerPositive5N1183 : Covered ⟨⟨(23/4),(47/8)⟩,⟨(836585/16384),(420775/8192)⟩,⟨(187/3200),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (1513/25600) outerPositive5N1184 outerPositive5N1187

private theorem outerPositive5N1189 : Covered ⟨⟨(47/8),6⟩,⟨(836585/16384),(420775/8192)⟩,⟨(187/3200),(1513/25600)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitW (1678135/32768) outerPositive5N1190 outerPositive5N1191

private theorem outerPositive5N1193 : Covered ⟨⟨(47/8),6⟩,⟨(836585/16384),(1678135/32768)⟩,⟨(1513/25600),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (3043/51200) outerPositive5N1194 outerPositive5N1195

private theorem outerPositive5N1192 : Covered ⟨⟨(47/8),6⟩,⟨(836585/16384),(420775/8192)⟩,⟨(1513/25600),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitW (1678135/32768) outerPositive5N1193 outerPositive5N1196

private theorem outerPositive5N1188 : Covered ⟨⟨(47/8),6⟩,⟨(836585/16384),(420775/8192)⟩,⟨(187/3200),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (1513/25600) outerPositive5N1189 outerPositive5N1192

private theorem outerPositive5N1182 : Covered ⟨⟨(23/4),6⟩,⟨(836585/16384),(420775/8192)⟩,⟨(187/3200),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (47/8) outerPositive5N1183 outerPositive5N1188

private theorem outerPositive5N1160 : Covered ⟨⟨(23/4),6⟩,⟨(207905/4096),(420775/8192)⟩,⟨(187/3200),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitW (836585/16384) outerPositive5N1161 outerPositive5N1182

private theorem outerPositive5N1156 : Covered ⟨⟨(23/4),6⟩,⟨(207905/4096),(420775/8192)⟩,⟨(187/3200),(153/2560)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitJ (207/1600) outerPositive5N1157 outerPositive5N1160

private theorem outerPositive5N1198 : Covered ⟨⟨(23/4),(47/8)⟩,⟨(207905/4096),(420775/8192)⟩,⟨(153/2560),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (836585/16384) outerPositive5N1199 outerPositive5N1200

private theorem outerPositive5N1208 : Covered ⟨⟨(95/16),6⟩,⟨(207905/4096),(836585/16384)⟩,⟨(153/2560),(3077/51200)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitW (1668205/32768) outerPositive5N1209 outerPositive5N1210

private theorem outerPositive5N1211 : Covered ⟨⟨(95/16),6⟩,⟨(207905/4096),(836585/16384)⟩,⟨(3077/51200),(1547/25600)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitW (1668205/32768) outerPositive5N1212 outerPositive5N1213

private theorem outerPositive5N1207 : Covered ⟨⟨(95/16),6⟩,⟨(207905/4096),(836585/16384)⟩,⟨(153/2560),(1547/25600)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (3077/51200) outerPositive5N1208 outerPositive5N1211

private theorem outerPositive5N1205 : Covered ⟨⟨(47/8),6⟩,⟨(207905/4096),(836585/16384)⟩,⟨(153/2560),(1547/25600)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (95/16) outerPositive5N1206 outerPositive5N1207

private theorem outerPositive5N1214 : Covered ⟨⟨(47/8),6⟩,⟨(207905/4096),(836585/16384)⟩,⟨(1547/25600),(391/6400)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (95/16) outerPositive5N1215 outerPositive5N1216

private theorem outerPositive5N1204 : Covered ⟨⟨(47/8),6⟩,⟨(207905/4096),(836585/16384)⟩,⟨(153/2560),(391/6400)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (1547/25600) outerPositive5N1205 outerPositive5N1214

private theorem outerPositive5N1220 : Covered ⟨⟨(95/16),6⟩,⟨(836585/16384),(420775/8192)⟩,⟨(153/2560),(1547/25600)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (3077/51200) outerPositive5N1221 outerPositive5N1222

private theorem outerPositive5N1218 : Covered ⟨⟨(47/8),6⟩,⟨(836585/16384),(420775/8192)⟩,⟨(153/2560),(1547/25600)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (95/16) outerPositive5N1219 outerPositive5N1220

private theorem outerPositive5N1217 : Covered ⟨⟨(47/8),6⟩,⟨(836585/16384),(420775/8192)⟩,⟨(153/2560),(391/6400)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (1547/25600) outerPositive5N1218 outerPositive5N1223

private theorem outerPositive5N1203 : Covered ⟨⟨(47/8),6⟩,⟨(207905/4096),(420775/8192)⟩,⟨(153/2560),(391/6400)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitW (836585/16384) outerPositive5N1204 outerPositive5N1217

private theorem outerPositive5N1201 : Covered ⟨⟨(47/8),6⟩,⟨(207905/4096),(420775/8192)⟩,⟨(153/2560),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitJ (207/1600) outerPositive5N1202 outerPositive5N1203

private theorem outerPositive5N1197 : Covered ⟨⟨(23/4),6⟩,⟨(207905/4096),(420775/8192)⟩,⟨(153/2560),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (47/8) outerPositive5N1198 outerPositive5N1201

private theorem outerPositive5N1155 : Covered ⟨⟨(23/4),6⟩,⟨(207905/4096),(420775/8192)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (153/2560) outerPositive5N1156 outerPositive5N1197

private theorem outerPositive5N1229 : Covered ⟨⟨(23/4),6⟩,⟨(420775/8192),(846515/16384)⟩,⟨(187/3200),(1513/25600)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (47/8) outerPositive5N1230 outerPositive5N1231

private theorem outerPositive5N1234 : Covered ⟨⟨(47/8),6⟩,⟨(420775/8192),(846515/16384)⟩,⟨(1513/25600),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitW (1688065/32768) outerPositive5N1235 outerPositive5N1236

private theorem outerPositive5N1232 : Covered ⟨⟨(23/4),6⟩,⟨(420775/8192),(846515/16384)⟩,⟨(1513/25600),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (47/8) outerPositive5N1233 outerPositive5N1234

private theorem outerPositive5N1228 : Covered ⟨⟨(23/4),6⟩,⟨(420775/8192),(846515/16384)⟩,⟨(187/3200),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (1513/25600) outerPositive5N1229 outerPositive5N1232

private theorem outerPositive5N1238 : Covered ⟨⟨(23/4),6⟩,⟨(846515/16384),(106435/2048)⟩,⟨(187/3200),(1513/25600)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (47/8) outerPositive5N1239 outerPositive5N1240

private theorem outerPositive5N1241 : Covered ⟨⟨(23/4),6⟩,⟨(846515/16384),(106435/2048)⟩,⟨(1513/25600),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (47/8) outerPositive5N1242 outerPositive5N1243

private theorem outerPositive5N1237 : Covered ⟨⟨(23/4),6⟩,⟨(846515/16384),(106435/2048)⟩,⟨(187/3200),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (1513/25600) outerPositive5N1238 outerPositive5N1241

private theorem outerPositive5N1227 : Covered ⟨⟨(23/4),6⟩,⟨(420775/8192),(106435/2048)⟩,⟨(187/3200),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitW (846515/16384) outerPositive5N1228 outerPositive5N1237

private theorem outerPositive5N1225 : Covered ⟨⟨(23/4),6⟩,⟨(420775/8192),(106435/2048)⟩,⟨(187/3200),(153/2560)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitJ (207/1600) outerPositive5N1226 outerPositive5N1227

private theorem outerPositive5N1252 : Covered ⟨⟨(95/16),6⟩,⟨(420775/8192),(846515/16384)⟩,⟨(153/2560),(1547/25600)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (3077/51200) outerPositive5N1253 outerPositive5N1254

private theorem outerPositive5N1250 : Covered ⟨⟨(47/8),6⟩,⟨(420775/8192),(846515/16384)⟩,⟨(153/2560),(1547/25600)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (95/16) outerPositive5N1251 outerPositive5N1252

private theorem outerPositive5N1249 : Covered ⟨⟨(47/8),6⟩,⟨(420775/8192),(846515/16384)⟩,⟨(153/2560),(391/6400)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (1547/25600) outerPositive5N1250 outerPositive5N1255

private theorem outerPositive5N1257 : Covered ⟨⟨(47/8),6⟩,⟨(846515/16384),(106435/2048)⟩,⟨(153/2560),(1547/25600)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (95/16) outerPositive5N1258 outerPositive5N1259

private theorem outerPositive5N1256 : Covered ⟨⟨(47/8),6⟩,⟨(846515/16384),(106435/2048)⟩,⟨(153/2560),(391/6400)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (1547/25600) outerPositive5N1257 outerPositive5N1260

private theorem outerPositive5N1248 : Covered ⟨⟨(47/8),6⟩,⟨(420775/8192),(106435/2048)⟩,⟨(153/2560),(391/6400)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitW (846515/16384) outerPositive5N1249 outerPositive5N1256

private theorem outerPositive5N1246 : Covered ⟨⟨(47/8),6⟩,⟨(420775/8192),(106435/2048)⟩,⟨(153/2560),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitJ (207/1600) outerPositive5N1247 outerPositive5N1248

private theorem outerPositive5N1244 : Covered ⟨⟨(23/4),6⟩,⟨(420775/8192),(106435/2048)⟩,⟨(153/2560),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (47/8) outerPositive5N1245 outerPositive5N1246

private theorem outerPositive5N1224 : Covered ⟨⟨(23/4),6⟩,⟨(420775/8192),(106435/2048)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (153/2560) outerPositive5N1225 outerPositive5N1244

private theorem outerPositive5N1154 : Covered ⟨⟨(23/4),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (420775/8192) outerPositive5N1155 outerPositive5N1224

private theorem outerPositive5N1153 : Covered ⟨⟨(23/4),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitJ (23/160) outerPositive5N1154 outerPositive5N1261

private theorem outerPositive5N1143 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitA (23/4) outerPositive5N1144 outerPositive5N1153

private theorem outerPositive5N1269 : Covered ⟨⟨(47/8),6⟩,⟨(207905/4096),(420775/8192)⟩,⟨(391/6400),(799/12800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (836585/16384) outerPositive5N1270 outerPositive5N1271

private theorem outerPositive5N1268 : Covered ⟨⟨(47/8),6⟩,⟨(207905/4096),(420775/8192)⟩,⟨(391/6400),(799/12800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitJ (23/160) outerPositive5N1269 outerPositive5N1272

private theorem outerPositive5N1266 : Covered ⟨⟨(23/4),6⟩,⟨(207905/4096),(420775/8192)⟩,⟨(391/6400),(799/12800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitA (47/8) outerPositive5N1267 outerPositive5N1268

private theorem outerPositive5N1265 : Covered ⟨⟨(23/4),6⟩,⟨(207905/4096),(420775/8192)⟩,⟨(391/6400),(51/800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitR (799/12800) outerPositive5N1266 outerPositive5N1273

private theorem outerPositive5N1278 : Covered ⟨⟨(47/8),6⟩,⟨(420775/8192),(106435/2048)⟩,⟨(391/6400),(799/12800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (846515/16384) outerPositive5N1279 outerPositive5N1280

private theorem outerPositive5N1277 : Covered ⟨⟨(47/8),6⟩,⟨(420775/8192),(106435/2048)⟩,⟨(391/6400),(799/12800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitJ (23/160) outerPositive5N1278 outerPositive5N1281

private theorem outerPositive5N1275 : Covered ⟨⟨(23/4),6⟩,⟨(420775/8192),(106435/2048)⟩,⟨(391/6400),(799/12800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitA (47/8) outerPositive5N1276 outerPositive5N1277

private theorem outerPositive5N1274 : Covered ⟨⟨(23/4),6⟩,⟨(420775/8192),(106435/2048)⟩,⟨(391/6400),(51/800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitR (799/12800) outerPositive5N1275 outerPositive5N1282

private theorem outerPositive5N1264 : Covered ⟨⟨(23/4),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(391/6400),(51/800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitW (420775/8192) outerPositive5N1265 outerPositive5N1274

private theorem outerPositive5N1262 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(391/6400),(51/800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitA (23/4) outerPositive5N1263 outerPositive5N1264

private theorem outerPositive5N1142 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(187/3200),(51/800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitR (391/6400) outerPositive5N1143 outerPositive5N1262

private theorem outerPositive5N860 : Covered ⟨⟨(11/2),6⟩,⟨(50735/1024),(106435/2048)⟩,⟨(187/3200),(51/800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitW (207905/4096) outerPositive5N861 outerPositive5N1142

private theorem outerPositive5N859 : Covered ⟨⟨(11/2),6⟩,⟨(50735/1024),(106435/2048)⟩,⟨(187/3200),(51/800)⟩,⟨(23/200),(23/100)⟩⟩ :=
  splitJ (69/400) outerPositive5N860 outerPositive5N1283

private theorem outerPositive5N819 : Covered ⟨⟨(11/2),6⟩,⟨(50735/1024),(106435/2048)⟩,⟨(187/3200),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N820 outerPositive5N859

private theorem outerPositive5N563 : Covered ⟨⟨(11/2),6⟩,⟨(50735/1024),(106435/2048)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (187/3200) outerPositive5N564 outerPositive5N819

private theorem outerPositive5N553 : Covered ⟨⟨5,6⟩,⟨(50735/1024),(106435/2048)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (11/2) outerPositive5N554 outerPositive5N563

private theorem outerPositive5N1292 : Covered ⟨⟨(21/4),(11/2)⟩,⟨(106435/2048),(217835/4096)⟩,⟨(17/320),(187/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitA (43/8) outerPositive5N1293 outerPositive5N1294

private theorem outerPositive5N1290 : Covered ⟨⟨5,(11/2)⟩,⟨(106435/2048),(217835/4096)⟩,⟨(17/320),(187/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitA (21/4) outerPositive5N1291 outerPositive5N1292

private theorem outerPositive5N1298 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(217835/4096)⟩,⟨(17/320),(357/6400)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitW (430705/8192) outerPositive5N1299 outerPositive5N1300

private theorem outerPositive5N1296 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(217835/4096)⟩,⟨(17/320),(357/6400)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitJ (69/800) outerPositive5N1297 outerPositive5N1298

private theorem outerPositive5N1303 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(217835/4096)⟩,⟨(357/6400),(187/3200)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitW (430705/8192) outerPositive5N1304 outerPositive5N1305

private theorem outerPositive5N1301 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(217835/4096)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitJ (69/800) outerPositive5N1302 outerPositive5N1303

private theorem outerPositive5N1295 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(217835/4096)⟩,⟨(17/320),(187/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitR (357/6400) outerPositive5N1296 outerPositive5N1301

private theorem outerPositive5N1289 : Covered ⟨⟨5,6⟩,⟨(106435/2048),(217835/4096)⟩,⟨(17/320),(187/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitA (11/2) outerPositive5N1290 outerPositive5N1295

private theorem outerPositive5N1309 : Covered ⟨⟨(21/4),(11/2)⟩,⟨(217835/4096),(13925/256)⟩,⟨(17/320),(187/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitR (357/6400) outerPositive5N1310 outerPositive5N1311

private theorem outerPositive5N1307 : Covered ⟨⟨5,(11/2)⟩,⟨(217835/4096),(13925/256)⟩,⟨(17/320),(187/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitA (21/4) outerPositive5N1308 outerPositive5N1309

private theorem outerPositive5N1312 : Covered ⟨⟨(11/2),6⟩,⟨(217835/4096),(13925/256)⟩,⟨(17/320),(187/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitR (357/6400) outerPositive5N1313 outerPositive5N1314

private theorem outerPositive5N1306 : Covered ⟨⟨5,6⟩,⟨(217835/4096),(13925/256)⟩,⟨(17/320),(187/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitA (11/2) outerPositive5N1307 outerPositive5N1312

private theorem outerPositive5N1288 : Covered ⟨⟨5,6⟩,⟨(106435/2048),(13925/256)⟩,⟨(17/320),(187/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitW (217835/4096) outerPositive5N1289 outerPositive5N1306

private theorem outerPositive5N1286 : Covered ⟨⟨5,6⟩,⟨(106435/2048),(13925/256)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N1287 outerPositive5N1288

private theorem outerPositive5N1319 : Covered ⟨⟨5,(11/2)⟩,⟨(106435/2048),(217835/4096)⟩,⟨(17/320),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (21/4) outerPositive5N1320 outerPositive5N1321

private theorem outerPositive5N1326 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(430705/8192)⟩,⟨(17/320),(697/12800)⟩,⟨(23/200),(207/1600)⟩⟩ :=
  splitA (23/4) outerPositive5N1327 outerPositive5N1328

private theorem outerPositive5N1325 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(430705/8192)⟩,⟨(17/320),(697/12800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitJ (207/1600) outerPositive5N1326 outerPositive5N1329

private theorem outerPositive5N1330 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(430705/8192)⟩,⟨(697/12800),(357/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (23/4) outerPositive5N1331 outerPositive5N1332

private theorem outerPositive5N1324 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(430705/8192)⟩,⟨(17/320),(357/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (697/12800) outerPositive5N1325 outerPositive5N1330

private theorem outerPositive5N1335 : Covered ⟨⟨(11/2),6⟩,⟨(430705/8192),(217835/4096)⟩,⟨(697/12800),(357/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (23/4) outerPositive5N1336 outerPositive5N1337

private theorem outerPositive5N1333 : Covered ⟨⟨(11/2),6⟩,⟨(430705/8192),(217835/4096)⟩,⟨(17/320),(357/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (697/12800) outerPositive5N1334 outerPositive5N1335

private theorem outerPositive5N1323 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(217835/4096)⟩,⟨(17/320),(357/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (430705/8192) outerPositive5N1324 outerPositive5N1333

private theorem outerPositive5N1341 : Covered ⟨⟨(11/2),(23/4)⟩,⟨(106435/2048),(430705/8192)⟩,⟨(357/6400),(731/12800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (45/8) outerPositive5N1342 outerPositive5N1343

private theorem outerPositive5N1344 : Covered ⟨⟨(23/4),6⟩,⟨(106435/2048),(430705/8192)⟩,⟨(357/6400),(731/12800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (856445/16384) outerPositive5N1345 outerPositive5N1346

private theorem outerPositive5N1340 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(430705/8192)⟩,⟨(357/6400),(731/12800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (23/4) outerPositive5N1341 outerPositive5N1344

private theorem outerPositive5N1350 : Covered ⟨⟨(45/8),(23/4)⟩,⟨(106435/2048),(430705/8192)⟩,⟨(731/12800),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (91/16) outerPositive5N1351 outerPositive5N1352

private theorem outerPositive5N1348 : Covered ⟨⟨(11/2),(23/4)⟩,⟨(106435/2048),(430705/8192)⟩,⟨(731/12800),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (45/8) outerPositive5N1349 outerPositive5N1350

private theorem outerPositive5N1354 : Covered ⟨⟨(23/4),6⟩,⟨(106435/2048),(856445/16384)⟩,⟨(731/12800),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitJ (207/1600) outerPositive5N1355 outerPositive5N1356

private theorem outerPositive5N1353 : Covered ⟨⟨(23/4),6⟩,⟨(106435/2048),(430705/8192)⟩,⟨(731/12800),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (856445/16384) outerPositive5N1354 outerPositive5N1357

private theorem outerPositive5N1347 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(430705/8192)⟩,⟨(731/12800),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (23/4) outerPositive5N1348 outerPositive5N1353

private theorem outerPositive5N1339 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(430705/8192)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (731/12800) outerPositive5N1340 outerPositive5N1347

private theorem outerPositive5N1359 : Covered ⟨⟨(11/2),6⟩,⟨(430705/8192),(217835/4096)⟩,⟨(357/6400),(731/12800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (23/4) outerPositive5N1360 outerPositive5N1361

private theorem outerPositive5N1363 : Covered ⟨⟨(11/2),(23/4)⟩,⟨(430705/8192),(217835/4096)⟩,⟨(731/12800),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (45/8) outerPositive5N1364 outerPositive5N1365

private theorem outerPositive5N1366 : Covered ⟨⟨(23/4),6⟩,⟨(430705/8192),(217835/4096)⟩,⟨(731/12800),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (866375/16384) outerPositive5N1367 outerPositive5N1368

private theorem outerPositive5N1362 : Covered ⟨⟨(11/2),6⟩,⟨(430705/8192),(217835/4096)⟩,⟨(731/12800),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (23/4) outerPositive5N1363 outerPositive5N1366

private theorem outerPositive5N1358 : Covered ⟨⟨(11/2),6⟩,⟨(430705/8192),(217835/4096)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (731/12800) outerPositive5N1359 outerPositive5N1362

private theorem outerPositive5N1338 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(217835/4096)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (430705/8192) outerPositive5N1339 outerPositive5N1358

private theorem outerPositive5N1322 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(217835/4096)⟩,⟨(17/320),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (357/6400) outerPositive5N1323 outerPositive5N1338

private theorem outerPositive5N1318 : Covered ⟨⟨5,6⟩,⟨(106435/2048),(217835/4096)⟩,⟨(17/320),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (11/2) outerPositive5N1319 outerPositive5N1322

private theorem outerPositive5N1376 : Covered ⟨⟨(43/8),(11/2)⟩,⟨(217835/4096),(13925/256)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (731/12800) outerPositive5N1377 outerPositive5N1378

private theorem outerPositive5N1374 : Covered ⟨⟨(43/8),(11/2)⟩,⟨(217835/4096),(13925/256)⟩,⟨(17/320),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (357/6400) outerPositive5N1375 outerPositive5N1376

private theorem outerPositive5N1372 : Covered ⟨⟨(21/4),(11/2)⟩,⟨(217835/4096),(13925/256)⟩,⟨(17/320),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (43/8) outerPositive5N1373 outerPositive5N1374

private theorem outerPositive5N1370 : Covered ⟨⟨5,(11/2)⟩,⟨(217835/4096),(13925/256)⟩,⟨(17/320),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (21/4) outerPositive5N1371 outerPositive5N1372

private theorem outerPositive5N1381 : Covered ⟨⟨(11/2),6⟩,⟨(217835/4096),(440635/8192)⟩,⟨(17/320),(357/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (697/12800) outerPositive5N1382 outerPositive5N1383

private theorem outerPositive5N1384 : Covered ⟨⟨(11/2),6⟩,⟨(440635/8192),(13925/256)⟩,⟨(17/320),(357/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (697/12800) outerPositive5N1385 outerPositive5N1386

private theorem outerPositive5N1380 : Covered ⟨⟨(11/2),6⟩,⟨(217835/4096),(13925/256)⟩,⟨(17/320),(357/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (440635/8192) outerPositive5N1381 outerPositive5N1384

private theorem outerPositive5N1389 : Covered ⟨⟨(11/2),6⟩,⟨(217835/4096),(440635/8192)⟩,⟨(357/6400),(731/12800)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (23/4) outerPositive5N1390 outerPositive5N1391

private theorem outerPositive5N1392 : Covered ⟨⟨(11/2),6⟩,⟨(217835/4096),(440635/8192)⟩,⟨(731/12800),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (23/4) outerPositive5N1393 outerPositive5N1394

private theorem outerPositive5N1388 : Covered ⟨⟨(11/2),6⟩,⟨(217835/4096),(440635/8192)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (731/12800) outerPositive5N1389 outerPositive5N1392

private theorem outerPositive5N1397 : Covered ⟨⟨(11/2),6⟩,⟨(440635/8192),(13925/256)⟩,⟨(731/12800),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (23/4) outerPositive5N1398 outerPositive5N1399

private theorem outerPositive5N1395 : Covered ⟨⟨(11/2),6⟩,⟨(440635/8192),(13925/256)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (731/12800) outerPositive5N1396 outerPositive5N1397

private theorem outerPositive5N1387 : Covered ⟨⟨(11/2),6⟩,⟨(217835/4096),(13925/256)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (440635/8192) outerPositive5N1388 outerPositive5N1395

private theorem outerPositive5N1379 : Covered ⟨⟨(11/2),6⟩,⟨(217835/4096),(13925/256)⟩,⟨(17/320),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (357/6400) outerPositive5N1380 outerPositive5N1387

private theorem outerPositive5N1369 : Covered ⟨⟨5,6⟩,⟨(217835/4096),(13925/256)⟩,⟨(17/320),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (11/2) outerPositive5N1370 outerPositive5N1379

private theorem outerPositive5N1317 : Covered ⟨⟨5,6⟩,⟨(106435/2048),(13925/256)⟩,⟨(17/320),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (217835/4096) outerPositive5N1318 outerPositive5N1369

private theorem outerPositive5N1316 : Covered ⟨⟨5,6⟩,⟨(106435/2048),(13925/256)⟩,⟨(17/320),(187/3200)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitJ (23/160) outerPositive5N1317 outerPositive5N1400

private theorem outerPositive5N1315 : Covered ⟨⟨5,6⟩,⟨(106435/2048),(13925/256)⟩,⟨(17/320),(187/3200)⟩,⟨(23/200),(23/100)⟩⟩ :=
  splitJ (69/400) outerPositive5N1316 outerPositive5N1401

private theorem outerPositive5N1285 : Covered ⟨⟨5,6⟩,⟨(106435/2048),(13925/256)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N1286 outerPositive5N1315

private theorem outerPositive5N1405 : Covered ⟨⟨5,(11/2)⟩,⟨(106435/2048),(217835/4096)⟩,⟨(187/3200),(51/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (391/6400) outerPositive5N1406 outerPositive5N1407

private theorem outerPositive5N1404 : Covered ⟨⟨5,(11/2)⟩,⟨(106435/2048),(217835/4096)⟩,⟨(187/3200),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N1405 outerPositive5N1408

private theorem outerPositive5N1410 : Covered ⟨⟨5,(11/2)⟩,⟨(217835/4096),(13925/256)⟩,⟨(187/3200),(51/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (391/6400) outerPositive5N1411 outerPositive5N1412

private theorem outerPositive5N1409 : Covered ⟨⟨5,(11/2)⟩,⟨(217835/4096),(13925/256)⟩,⟨(187/3200),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N1410 outerPositive5N1413

private theorem outerPositive5N1403 : Covered ⟨⟨5,(11/2)⟩,⟨(106435/2048),(13925/256)⟩,⟨(187/3200),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (217835/4096) outerPositive5N1404 outerPositive5N1409

private theorem outerPositive5N1421 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(217835/4096)⟩,⟨(187/3200),(391/6400)⟩,⟨(69/800),(23/200)⟩⟩ :=
  splitW (430705/8192) outerPositive5N1422 outerPositive5N1423

private theorem outerPositive5N1419 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(217835/4096)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitJ (69/800) outerPositive5N1420 outerPositive5N1421

private theorem outerPositive5N1424 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(217835/4096)⟩,⟨(391/6400),(51/800)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitA (23/4) outerPositive5N1425 outerPositive5N1426

private theorem outerPositive5N1418 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(217835/4096)⟩,⟨(187/3200),(51/800)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitR (391/6400) outerPositive5N1419 outerPositive5N1424

private theorem outerPositive5N1427 : Covered ⟨⟨(11/2),6⟩,⟨(217835/4096),(13925/256)⟩,⟨(187/3200),(51/800)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitR (391/6400) outerPositive5N1428 outerPositive5N1429

private theorem outerPositive5N1417 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(13925/256)⟩,⟨(187/3200),(51/800)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitW (217835/4096) outerPositive5N1418 outerPositive5N1427

private theorem outerPositive5N1415 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(13925/256)⟩,⟨(187/3200),(51/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N1416 outerPositive5N1417

private theorem outerPositive5N1436 : Covered ⟨⟨(11/2),(23/4)⟩,⟨(106435/2048),(430705/8192)⟩,⟨(187/3200),(153/2560)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitA (45/8) outerPositive5N1437 outerPositive5N1438

private theorem outerPositive5N1435 : Covered ⟨⟨(11/2),(23/4)⟩,⟨(106435/2048),(430705/8192)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitR (153/2560) outerPositive5N1436 outerPositive5N1439

private theorem outerPositive5N1447 : Covered ⟨⟨(23/4),6⟩,⟨(106435/2048),(856445/16384)⟩,⟨(1513/25600),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitA (47/8) outerPositive5N1448 outerPositive5N1449

private theorem outerPositive5N1445 : Covered ⟨⟨(23/4),6⟩,⟨(106435/2048),(856445/16384)⟩,⟨(187/3200),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (1513/25600) outerPositive5N1446 outerPositive5N1447

private theorem outerPositive5N1450 : Covered ⟨⟨(23/4),6⟩,⟨(856445/16384),(430705/8192)⟩,⟨(187/3200),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (1513/25600) outerPositive5N1451 outerPositive5N1452

private theorem outerPositive5N1444 : Covered ⟨⟨(23/4),6⟩,⟨(106435/2048),(430705/8192)⟩,⟨(187/3200),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitW (856445/16384) outerPositive5N1445 outerPositive5N1450

private theorem outerPositive5N1442 : Covered ⟨⟨(23/4),6⟩,⟨(106435/2048),(430705/8192)⟩,⟨(187/3200),(153/2560)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitJ (207/1600) outerPositive5N1443 outerPositive5N1444

private theorem outerPositive5N1458 : Covered ⟨⟨(47/8),6⟩,⟨(106435/2048),(856445/16384)⟩,⟨(153/2560),(391/6400)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (1547/25600) outerPositive5N1459 outerPositive5N1460

private theorem outerPositive5N1461 : Covered ⟨⟨(47/8),6⟩,⟨(856445/16384),(430705/8192)⟩,⟨(153/2560),(391/6400)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitR (1547/25600) outerPositive5N1462 outerPositive5N1463

private theorem outerPositive5N1457 : Covered ⟨⟨(47/8),6⟩,⟨(106435/2048),(430705/8192)⟩,⟨(153/2560),(391/6400)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitW (856445/16384) outerPositive5N1458 outerPositive5N1461

private theorem outerPositive5N1455 : Covered ⟨⟨(47/8),6⟩,⟨(106435/2048),(430705/8192)⟩,⟨(153/2560),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitJ (207/1600) outerPositive5N1456 outerPositive5N1457

private theorem outerPositive5N1453 : Covered ⟨⟨(23/4),6⟩,⟨(106435/2048),(430705/8192)⟩,⟨(153/2560),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (47/8) outerPositive5N1454 outerPositive5N1455

private theorem outerPositive5N1441 : Covered ⟨⟨(23/4),6⟩,⟨(106435/2048),(430705/8192)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (153/2560) outerPositive5N1442 outerPositive5N1453

private theorem outerPositive5N1440 : Covered ⟨⟨(23/4),6⟩,⟨(106435/2048),(430705/8192)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitJ (23/160) outerPositive5N1441 outerPositive5N1464

private theorem outerPositive5N1434 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(430705/8192)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitA (23/4) outerPositive5N1435 outerPositive5N1440

private theorem outerPositive5N1466 : Covered ⟨⟨(11/2),(23/4)⟩,⟨(430705/8192),(217835/4096)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitR (153/2560) outerPositive5N1467 outerPositive5N1468

private theorem outerPositive5N1473 : Covered ⟨⟨(23/4),6⟩,⟨(430705/8192),(217835/4096)⟩,⟨(187/3200),(153/2560)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitW (866375/16384) outerPositive5N1474 outerPositive5N1475

private theorem outerPositive5N1471 : Covered ⟨⟨(23/4),6⟩,⟨(430705/8192),(217835/4096)⟩,⟨(187/3200),(153/2560)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitJ (207/1600) outerPositive5N1472 outerPositive5N1473

private theorem outerPositive5N1480 : Covered ⟨⟨(47/8),6⟩,⟨(430705/8192),(217835/4096)⟩,⟨(153/2560),(391/6400)⟩,⟨(207/1600),(23/160)⟩⟩ :=
  splitW (866375/16384) outerPositive5N1481 outerPositive5N1482

private theorem outerPositive5N1478 : Covered ⟨⟨(47/8),6⟩,⟨(430705/8192),(217835/4096)⟩,⟨(153/2560),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitJ (207/1600) outerPositive5N1479 outerPositive5N1480

private theorem outerPositive5N1476 : Covered ⟨⟨(23/4),6⟩,⟨(430705/8192),(217835/4096)⟩,⟨(153/2560),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (47/8) outerPositive5N1477 outerPositive5N1478

private theorem outerPositive5N1470 : Covered ⟨⟨(23/4),6⟩,⟨(430705/8192),(217835/4096)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (153/2560) outerPositive5N1471 outerPositive5N1476

private theorem outerPositive5N1469 : Covered ⟨⟨(23/4),6⟩,⟨(430705/8192),(217835/4096)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitJ (23/160) outerPositive5N1470 outerPositive5N1483

private theorem outerPositive5N1465 : Covered ⟨⟨(11/2),6⟩,⟨(430705/8192),(217835/4096)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitA (23/4) outerPositive5N1466 outerPositive5N1469

private theorem outerPositive5N1433 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(217835/4096)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitW (430705/8192) outerPositive5N1434 outerPositive5N1465

private theorem outerPositive5N1488 : Covered ⟨⟨(23/4),6⟩,⟨(106435/2048),(430705/8192)⟩,⟨(391/6400),(799/12800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitA (47/8) outerPositive5N1489 outerPositive5N1490

private theorem outerPositive5N1487 : Covered ⟨⟨(23/4),6⟩,⟨(106435/2048),(430705/8192)⟩,⟨(391/6400),(51/800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitR (799/12800) outerPositive5N1488 outerPositive5N1491

private theorem outerPositive5N1492 : Covered ⟨⟨(23/4),6⟩,⟨(430705/8192),(217835/4096)⟩,⟨(391/6400),(51/800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitR (799/12800) outerPositive5N1493 outerPositive5N1494

private theorem outerPositive5N1486 : Covered ⟨⟨(23/4),6⟩,⟨(106435/2048),(217835/4096)⟩,⟨(391/6400),(51/800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitW (430705/8192) outerPositive5N1487 outerPositive5N1492

private theorem outerPositive5N1484 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(217835/4096)⟩,⟨(391/6400),(51/800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitA (23/4) outerPositive5N1485 outerPositive5N1486

private theorem outerPositive5N1432 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(217835/4096)⟩,⟨(187/3200),(51/800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitR (391/6400) outerPositive5N1433 outerPositive5N1484

private theorem outerPositive5N1498 : Covered ⟨⟨(11/2),(23/4)⟩,⟨(217835/4096),(440635/8192)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitR (153/2560) outerPositive5N1499 outerPositive5N1500

private theorem outerPositive5N1503 : Covered ⟨⟨(23/4),6⟩,⟨(217835/4096),(440635/8192)⟩,⟨(187/3200),(153/2560)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitJ (207/1600) outerPositive5N1504 outerPositive5N1505

private theorem outerPositive5N1508 : Covered ⟨⟨(47/8),6⟩,⟨(217835/4096),(440635/8192)⟩,⟨(153/2560),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitJ (207/1600) outerPositive5N1509 outerPositive5N1510

private theorem outerPositive5N1506 : Covered ⟨⟨(23/4),6⟩,⟨(217835/4096),(440635/8192)⟩,⟨(153/2560),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (47/8) outerPositive5N1507 outerPositive5N1508

private theorem outerPositive5N1502 : Covered ⟨⟨(23/4),6⟩,⟨(217835/4096),(440635/8192)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (153/2560) outerPositive5N1503 outerPositive5N1506

private theorem outerPositive5N1501 : Covered ⟨⟨(23/4),6⟩,⟨(217835/4096),(440635/8192)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitJ (23/160) outerPositive5N1502 outerPositive5N1511

private theorem outerPositive5N1497 : Covered ⟨⟨(11/2),6⟩,⟨(217835/4096),(440635/8192)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitA (23/4) outerPositive5N1498 outerPositive5N1501

private theorem outerPositive5N1517 : Covered ⟨⟨(23/4),6⟩,⟨(440635/8192),(13925/256)⟩,⟨(153/2560),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (47/8) outerPositive5N1518 outerPositive5N1519

private theorem outerPositive5N1515 : Covered ⟨⟨(23/4),6⟩,⟨(440635/8192),(13925/256)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (153/2560) outerPositive5N1516 outerPositive5N1517

private theorem outerPositive5N1514 : Covered ⟨⟨(23/4),6⟩,⟨(440635/8192),(13925/256)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitJ (23/160) outerPositive5N1515 outerPositive5N1520

private theorem outerPositive5N1512 : Covered ⟨⟨(11/2),6⟩,⟨(440635/8192),(13925/256)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitA (23/4) outerPositive5N1513 outerPositive5N1514

private theorem outerPositive5N1496 : Covered ⟨⟨(11/2),6⟩,⟨(217835/4096),(13925/256)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitW (440635/8192) outerPositive5N1497 outerPositive5N1512

private theorem outerPositive5N1524 : Covered ⟨⟨(23/4),6⟩,⟨(217835/4096),(440635/8192)⟩,⟨(391/6400),(51/800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitR (799/12800) outerPositive5N1525 outerPositive5N1526

private theorem outerPositive5N1527 : Covered ⟨⟨(23/4),6⟩,⟨(440635/8192),(13925/256)⟩,⟨(391/6400),(51/800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitR (799/12800) outerPositive5N1528 outerPositive5N1529

private theorem outerPositive5N1523 : Covered ⟨⟨(23/4),6⟩,⟨(217835/4096),(13925/256)⟩,⟨(391/6400),(51/800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitW (440635/8192) outerPositive5N1524 outerPositive5N1527

private theorem outerPositive5N1521 : Covered ⟨⟨(11/2),6⟩,⟨(217835/4096),(13925/256)⟩,⟨(391/6400),(51/800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitA (23/4) outerPositive5N1522 outerPositive5N1523

private theorem outerPositive5N1495 : Covered ⟨⟨(11/2),6⟩,⟨(217835/4096),(13925/256)⟩,⟨(187/3200),(51/800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitR (391/6400) outerPositive5N1496 outerPositive5N1521

private theorem outerPositive5N1431 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(13925/256)⟩,⟨(187/3200),(51/800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitW (217835/4096) outerPositive5N1432 outerPositive5N1495

private theorem outerPositive5N1430 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(13925/256)⟩,⟨(187/3200),(51/800)⟩,⟨(23/200),(23/100)⟩⟩ :=
  splitJ (69/400) outerPositive5N1431 outerPositive5N1530

private theorem outerPositive5N1414 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(13925/256)⟩,⟨(187/3200),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N1415 outerPositive5N1430

private theorem outerPositive5N1402 : Covered ⟨⟨5,6⟩,⟨(106435/2048),(13925/256)⟩,⟨(187/3200),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (11/2) outerPositive5N1403 outerPositive5N1414

private theorem outerPositive5N1284 : Covered ⟨⟨5,6⟩,⟨(106435/2048),(13925/256)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (187/3200) outerPositive5N1285 outerPositive5N1402

private theorem outerPositive5N552 : Covered ⟨⟨5,6⟩,⟨(50735/1024),(13925/256)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (106435/2048) outerPositive5N553 outerPositive5N1284

private theorem outerPositive5N358 : Covered ⟨⟨5,6⟩,⟨(50735/1024),(13925/256)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/320) outerPositive5N359 outerPositive5N552

private theorem outerPositive5N102 : Covered ⟨⟨5,6⟩,⟨(22885/512),(13925/256)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (50735/1024) outerPositive5N103 outerPositive5N358

private theorem outerPositive5N1539 : Covered ⟨⟨(11/2),6⟩,⟨(22885/512),(188045/4096)⟩,⟨(51/800),(221/3200)⟩,⟨0,(23/200)⟩⟩ :=
  splitA (23/4) outerPositive5N1540 outerPositive5N1541

private theorem outerPositive5N1545 : Covered ⟨⟨(23/4),6⟩,⟨(188045/4096),(96505/2048)⟩,⟨(51/800),(17/256)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (381055/8192) outerPositive5N1546 outerPositive5N1547

private theorem outerPositive5N1544 : Covered ⟨⟨(23/4),6⟩,⟨(188045/4096),(96505/2048)⟩,⟨(51/800),(221/3200)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (17/256) outerPositive5N1545 outerPositive5N1548

private theorem outerPositive5N1542 : Covered ⟨⟨(11/2),6⟩,⟨(188045/4096),(96505/2048)⟩,⟨(51/800),(221/3200)⟩,⟨0,(23/200)⟩⟩ :=
  splitA (23/4) outerPositive5N1543 outerPositive5N1544

private theorem outerPositive5N1538 : Covered ⟨⟨(11/2),6⟩,⟨(22885/512),(96505/2048)⟩,⟨(51/800),(221/3200)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (188045/4096) outerPositive5N1539 outerPositive5N1542

private theorem outerPositive5N1552 : Covered ⟨⟨(23/4),6⟩,⟨(22885/512),(96505/2048)⟩,⟨(221/3200),(119/1600)⟩,⟨0,(23/400)⟩⟩ :=
  splitW (188045/4096) outerPositive5N1553 outerPositive5N1554

private theorem outerPositive5N1551 : Covered ⟨⟨(23/4),6⟩,⟨(22885/512),(96505/2048)⟩,⟨(221/3200),(119/1600)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N1552 outerPositive5N1555

private theorem outerPositive5N1549 : Covered ⟨⟨(11/2),6⟩,⟨(22885/512),(96505/2048)⟩,⟨(221/3200),(119/1600)⟩,⟨0,(23/200)⟩⟩ :=
  splitA (23/4) outerPositive5N1550 outerPositive5N1551

private theorem outerPositive5N1537 : Covered ⟨⟨(11/2),6⟩,⟨(22885/512),(96505/2048)⟩,⟨(51/800),(119/1600)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (221/3200) outerPositive5N1538 outerPositive5N1549

private theorem outerPositive5N1536 : Covered ⟨⟨(11/2),6⟩,⟨(22885/512),(96505/2048)⟩,⟨(51/800),(119/1600)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N1537 outerPositive5N1556

private theorem outerPositive5N1534 : Covered ⟨⟨5,6⟩,⟨(22885/512),(96505/2048)⟩,⟨(51/800),(119/1600)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (11/2) outerPositive5N1535 outerPositive5N1536

private theorem outerPositive5N1566 : Covered ⟨⟨(23/4),6⟩,⟨(96505/2048),(390985/8192)⟩,⟨(51/800),(17/256)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (833/12800) outerPositive5N1567 outerPositive5N1568

private theorem outerPositive5N1565 : Covered ⟨⟨(23/4),6⟩,⟨(96505/2048),(197975/4096)⟩,⟨(51/800),(17/256)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (390985/8192) outerPositive5N1566 outerPositive5N1569

private theorem outerPositive5N1563 : Covered ⟨⟨(11/2),6⟩,⟨(96505/2048),(197975/4096)⟩,⟨(51/800),(17/256)⟩,⟨0,(23/200)⟩⟩ :=
  splitA (23/4) outerPositive5N1564 outerPositive5N1565

private theorem outerPositive5N1562 : Covered ⟨⟨(11/2),6⟩,⟨(96505/2048),(197975/4096)⟩,⟨(51/800),(17/256)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N1563 outerPositive5N1570

private theorem outerPositive5N1561 : Covered ⟨⟨(11/2),6⟩,⟨(96505/2048),(197975/4096)⟩,⟨(51/800),(221/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/256) outerPositive5N1562 outerPositive5N1571

private theorem outerPositive5N1576 : Covered ⟨⟨(23/4),6⟩,⟨(197975/4096),(50735/1024)⟩,⟨(51/800),(17/256)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (400915/8192) outerPositive5N1577 outerPositive5N1578

private theorem outerPositive5N1574 : Covered ⟨⟨(11/2),6⟩,⟨(197975/4096),(50735/1024)⟩,⟨(51/800),(17/256)⟩,⟨0,(23/200)⟩⟩ :=
  splitA (23/4) outerPositive5N1575 outerPositive5N1576

private theorem outerPositive5N1573 : Covered ⟨⟨(11/2),6⟩,⟨(197975/4096),(50735/1024)⟩,⟨(51/800),(17/256)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N1574 outerPositive5N1579

private theorem outerPositive5N1572 : Covered ⟨⟨(11/2),6⟩,⟨(197975/4096),(50735/1024)⟩,⟨(51/800),(221/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/256) outerPositive5N1573 outerPositive5N1580

private theorem outerPositive5N1560 : Covered ⟨⟨(11/2),6⟩,⟨(96505/2048),(50735/1024)⟩,⟨(51/800),(221/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (197975/4096) outerPositive5N1561 outerPositive5N1572

private theorem outerPositive5N1558 : Covered ⟨⟨5,6⟩,⟨(96505/2048),(50735/1024)⟩,⟨(51/800),(221/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (11/2) outerPositive5N1559 outerPositive5N1560

private theorem outerPositive5N1581 : Covered ⟨⟨5,6⟩,⟨(96505/2048),(50735/1024)⟩,⟨(221/3200),(119/1600)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (11/2) outerPositive5N1582 outerPositive5N1583

private theorem outerPositive5N1557 : Covered ⟨⟨5,6⟩,⟨(96505/2048),(50735/1024)⟩,⟨(51/800),(119/1600)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (221/3200) outerPositive5N1558 outerPositive5N1581

private theorem outerPositive5N1533 : Covered ⟨⟨5,6⟩,⟨(22885/512),(50735/1024)⟩,⟨(51/800),(119/1600)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (96505/2048) outerPositive5N1534 outerPositive5N1557

private theorem outerPositive5N1584 : Covered ⟨⟨5,6⟩,⟨(22885/512),(50735/1024)⟩,⟨(119/1600),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (96505/2048) outerPositive5N1585 outerPositive5N1586

private theorem outerPositive5N1532 : Covered ⟨⟨5,6⟩,⟨(22885/512),(50735/1024)⟩,⟨(51/800),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (119/1600) outerPositive5N1533 outerPositive5N1584

private theorem outerPositive5N1591 : Covered ⟨⟨5,(11/2)⟩,⟨(50735/1024),(13925/256)⟩,⟨(51/800),(221/3200)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (106435/2048) outerPositive5N1592 outerPositive5N1593

private theorem outerPositive5N1590 : Covered ⟨⟨5,(11/2)⟩,⟨(50735/1024),(13925/256)⟩,⟨(51/800),(221/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N1591 outerPositive5N1594

private theorem outerPositive5N1601 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(51/800),(17/256)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (410845/8192) outerPositive5N1602 outerPositive5N1603

private theorem outerPositive5N1599 : Covered ⟨⟨(11/2),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(51/800),(17/256)⟩,⟨0,(23/200)⟩⟩ :=
  splitA (23/4) outerPositive5N1600 outerPositive5N1601

private theorem outerPositive5N1598 : Covered ⟨⟨(11/2),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(51/800),(17/256)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N1599 outerPositive5N1604

private theorem outerPositive5N1597 : Covered ⟨⟨(11/2),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(51/800),(221/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/256) outerPositive5N1598 outerPositive5N1605

private theorem outerPositive5N1608 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(51/800),(17/256)⟩,⟨0,(23/200)⟩⟩ :=
  splitA (23/4) outerPositive5N1609 outerPositive5N1610

private theorem outerPositive5N1607 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(51/800),(17/256)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N1608 outerPositive5N1611

private theorem outerPositive5N1606 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(51/800),(221/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/256) outerPositive5N1607 outerPositive5N1612

private theorem outerPositive5N1596 : Covered ⟨⟨(11/2),6⟩,⟨(50735/1024),(106435/2048)⟩,⟨(51/800),(221/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (207905/4096) outerPositive5N1597 outerPositive5N1606

private theorem outerPositive5N1616 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(217835/4096)⟩,⟨(51/800),(17/256)⟩,⟨0,(23/200)⟩⟩ :=
  splitA (23/4) outerPositive5N1617 outerPositive5N1618

private theorem outerPositive5N1615 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(217835/4096)⟩,⟨(51/800),(17/256)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N1616 outerPositive5N1619

private theorem outerPositive5N1614 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(217835/4096)⟩,⟨(51/800),(221/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/256) outerPositive5N1615 outerPositive5N1620

private theorem outerPositive5N1621 : Covered ⟨⟨(11/2),6⟩,⟨(217835/4096),(13925/256)⟩,⟨(51/800),(221/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/256) outerPositive5N1622 outerPositive5N1623

private theorem outerPositive5N1613 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(13925/256)⟩,⟨(51/800),(221/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (217835/4096) outerPositive5N1614 outerPositive5N1621

private theorem outerPositive5N1595 : Covered ⟨⟨(11/2),6⟩,⟨(50735/1024),(13925/256)⟩,⟨(51/800),(221/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (106435/2048) outerPositive5N1596 outerPositive5N1613

private theorem outerPositive5N1589 : Covered ⟨⟨5,6⟩,⟨(50735/1024),(13925/256)⟩,⟨(51/800),(221/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (11/2) outerPositive5N1590 outerPositive5N1595

private theorem outerPositive5N1626 : Covered ⟨⟨(11/2),6⟩,⟨(50735/1024),(13925/256)⟩,⟨(221/3200),(119/1600)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (106435/2048) outerPositive5N1627 outerPositive5N1628

private theorem outerPositive5N1624 : Covered ⟨⟨5,6⟩,⟨(50735/1024),(13925/256)⟩,⟨(221/3200),(119/1600)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (11/2) outerPositive5N1625 outerPositive5N1626

private theorem outerPositive5N1588 : Covered ⟨⟨5,6⟩,⟨(50735/1024),(13925/256)⟩,⟨(51/800),(119/1600)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (221/3200) outerPositive5N1589 outerPositive5N1624

private theorem outerPositive5N1629 : Covered ⟨⟨5,6⟩,⟨(50735/1024),(13925/256)⟩,⟨(119/1600),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (106435/2048) outerPositive5N1630 outerPositive5N1631

private theorem outerPositive5N1587 : Covered ⟨⟨5,6⟩,⟨(50735/1024),(13925/256)⟩,⟨(51/800),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (119/1600) outerPositive5N1588 outerPositive5N1629

private theorem outerPositive5N1531 : Covered ⟨⟨5,6⟩,⟨(22885/512),(13925/256)⟩,⟨(51/800),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (50735/1024) outerPositive5N1532 outerPositive5N1587

private theorem outerPositive5N101 : Covered ⟨⟨5,6⟩,⟨(22885/512),(13925/256)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (51/800) outerPositive5N102 outerPositive5N1531

private theorem outerPositive5N79 : Covered ⟨⟨5,6⟩,⟨35,(13925/256)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (22885/512) outerPositive5N80 outerPositive5N101

private theorem outerPositive5N9 : Covered ⟨⟨5,6⟩,⟨35,(13925/256)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/400) outerPositive5N10 outerPositive5N79

private theorem outerPositive5N1639 : Covered ⟨⟨5,6⟩,⟨(13925/256),(32815/512)⟩,⟨(17/1600),(17/800)⟩,⟨0,(23/400)⟩⟩ :=
  splitW (60665/1024) outerPositive5N1640 outerPositive5N1641

private theorem outerPositive5N1638 : Covered ⟨⟨5,6⟩,⟨(13925/256),(9445/128)⟩,⟨(17/1600),(17/800)⟩,⟨0,(23/400)⟩⟩ :=
  splitW (32815/512) outerPositive5N1639 outerPositive5N1642

private theorem outerPositive5N1637 : Covered ⟨⟨5,6⟩,⟨(13925/256),(9445/128)⟩,⟨(17/1600),(17/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N1638 outerPositive5N1643

private theorem outerPositive5N1635 : Covered ⟨⟨5,6⟩,⟨(13925/256),(9445/128)⟩,⟨0,(17/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (17/1600) outerPositive5N1636 outerPositive5N1637

private theorem outerPositive5N1647 : Covered ⟨⟨5,6⟩,⟨(13925/256),(60665/1024)⟩,⟨(17/800),(51/1600)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (17/640) outerPositive5N1648 outerPositive5N1649

private theorem outerPositive5N1646 : Covered ⟨⟨5,6⟩,⟨(13925/256),(32815/512)⟩,⟨(17/800),(51/1600)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (60665/1024) outerPositive5N1647 outerPositive5N1650

private theorem outerPositive5N1653 : Covered ⟨⟨5,6⟩,⟨(13925/256),(60665/1024)⟩,⟨(51/1600),(119/3200)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (116365/2048) outerPositive5N1654 outerPositive5N1655

private theorem outerPositive5N1659 : Covered ⟨⟨5,6⟩,⟨(13925/256),(116365/2048)⟩,⟨(119/3200),(17/400)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitR (51/1280) outerPositive5N1660 outerPositive5N1661

private theorem outerPositive5N1657 : Covered ⟨⟨5,6⟩,⟨(13925/256),(116365/2048)⟩,⟨(119/3200),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N1658 outerPositive5N1659

private theorem outerPositive5N1662 : Covered ⟨⟨5,6⟩,⟨(116365/2048),(60665/1024)⟩,⟨(119/3200),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N1663 outerPositive5N1664

private theorem outerPositive5N1656 : Covered ⟨⟨5,6⟩,⟨(13925/256),(60665/1024)⟩,⟨(119/3200),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (116365/2048) outerPositive5N1657 outerPositive5N1662

private theorem outerPositive5N1652 : Covered ⟨⟨5,6⟩,⟨(13925/256),(60665/1024)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (119/3200) outerPositive5N1653 outerPositive5N1656

private theorem outerPositive5N1667 : Covered ⟨⟨5,6⟩,⟨(60665/1024),(32815/512)⟩,⟨(119/3200),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (126295/2048) outerPositive5N1668 outerPositive5N1669

private theorem outerPositive5N1665 : Covered ⟨⟨5,6⟩,⟨(60665/1024),(32815/512)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (119/3200) outerPositive5N1666 outerPositive5N1667

private theorem outerPositive5N1651 : Covered ⟨⟨5,6⟩,⟨(13925/256),(32815/512)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (60665/1024) outerPositive5N1652 outerPositive5N1665

private theorem outerPositive5N1645 : Covered ⟨⟨5,6⟩,⟨(13925/256),(32815/512)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (51/1600) outerPositive5N1646 outerPositive5N1651

private theorem outerPositive5N1671 : Covered ⟨⟨5,6⟩,⟨(32815/512),(9445/128)⟩,⟨(17/800),(51/1600)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (70595/1024) outerPositive5N1672 outerPositive5N1673

private theorem outerPositive5N1675 : Covered ⟨⟨5,6⟩,⟨(32815/512),(70595/1024)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (119/3200) outerPositive5N1676 outerPositive5N1677

private theorem outerPositive5N1674 : Covered ⟨⟨5,6⟩,⟨(32815/512),(9445/128)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (70595/1024) outerPositive5N1675 outerPositive5N1678

private theorem outerPositive5N1670 : Covered ⟨⟨5,6⟩,⟨(32815/512),(9445/128)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (51/1600) outerPositive5N1671 outerPositive5N1674

private theorem outerPositive5N1644 : Covered ⟨⟨5,6⟩,⟨(13925/256),(9445/128)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (32815/512) outerPositive5N1645 outerPositive5N1670

private theorem outerPositive5N1634 : Covered ⟨⟨5,6⟩,⟨(13925/256),(9445/128)⟩,⟨0,(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (17/800) outerPositive5N1635 outerPositive5N1644

private theorem outerPositive5N1633 : Covered ⟨⟨5,6⟩,⟨(13925/256),(9445/128)⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N1634 outerPositive5N1679

private theorem outerPositive5N1690 : Covered ⟨⟨5,6⟩,⟨(13925/256),(116365/2048)⟩,⟨(17/400),(289/6400)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitW (227765/4096) outerPositive5N1691 outerPositive5N1692

private theorem outerPositive5N1694 : Covered ⟨⟨5,6⟩,⟨(13925/256),(227765/4096)⟩,⟨(289/6400),(153/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitA (11/2) outerPositive5N1695 outerPositive5N1696

private theorem outerPositive5N1693 : Covered ⟨⟨5,6⟩,⟨(13925/256),(116365/2048)⟩,⟨(289/6400),(153/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitW (227765/4096) outerPositive5N1694 outerPositive5N1697

private theorem outerPositive5N1689 : Covered ⟨⟨5,6⟩,⟨(13925/256),(116365/2048)⟩,⟨(17/400),(153/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitR (289/6400) outerPositive5N1690 outerPositive5N1693

private theorem outerPositive5N1687 : Covered ⟨⟨5,6⟩,⟨(13925/256),(116365/2048)⟩,⟨(17/400),(153/3200)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N1688 outerPositive5N1689

private theorem outerPositive5N1702 : Covered ⟨⟨5,6⟩,⟨(116365/2048),(60665/1024)⟩,⟨(289/6400),(153/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitA (11/2) outerPositive5N1703 outerPositive5N1704

private theorem outerPositive5N1700 : Covered ⟨⟨5,6⟩,⟨(116365/2048),(60665/1024)⟩,⟨(17/400),(153/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitR (289/6400) outerPositive5N1701 outerPositive5N1702

private theorem outerPositive5N1698 : Covered ⟨⟨5,6⟩,⟨(116365/2048),(60665/1024)⟩,⟨(17/400),(153/3200)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N1699 outerPositive5N1700

private theorem outerPositive5N1686 : Covered ⟨⟨5,6⟩,⟨(13925/256),(60665/1024)⟩,⟨(17/400),(153/3200)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (116365/2048) outerPositive5N1687 outerPositive5N1698

private theorem outerPositive5N1685 : Covered ⟨⟨5,6⟩,⟨(13925/256),(60665/1024)⟩,⟨(17/400),(153/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N1686 outerPositive5N1705

private theorem outerPositive5N1710 : Covered ⟨⟨5,(11/2)⟩,⟨(13925/256),(227765/4096)⟩,⟨(153/3200),(323/6400)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (21/4) outerPositive5N1711 outerPositive5N1712

private theorem outerPositive5N1709 : Covered ⟨⟨5,6⟩,⟨(13925/256),(227765/4096)⟩,⟨(153/3200),(323/6400)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (11/2) outerPositive5N1710 outerPositive5N1713

private theorem outerPositive5N1714 : Covered ⟨⟨5,6⟩,⟨(227765/4096),(116365/2048)⟩,⟨(153/3200),(323/6400)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (11/2) outerPositive5N1715 outerPositive5N1716

private theorem outerPositive5N1708 : Covered ⟨⟨5,6⟩,⟨(13925/256),(116365/2048)⟩,⟨(153/3200),(323/6400)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (227765/4096) outerPositive5N1709 outerPositive5N1714

private theorem outerPositive5N1721 : Covered ⟨⟨(21/4),(11/2)⟩,⟨(13925/256),(227765/4096)⟩,⟨(323/6400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N1722 outerPositive5N1723

private theorem outerPositive5N1719 : Covered ⟨⟨5,(11/2)⟩,⟨(13925/256),(227765/4096)⟩,⟨(323/6400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (21/4) outerPositive5N1720 outerPositive5N1721

private theorem outerPositive5N1724 : Covered ⟨⟨(11/2),6⟩,⟨(13925/256),(227765/4096)⟩,⟨(323/6400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N1725 outerPositive5N1726

private theorem outerPositive5N1718 : Covered ⟨⟨5,6⟩,⟨(13925/256),(227765/4096)⟩,⟨(323/6400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (11/2) outerPositive5N1719 outerPositive5N1724

private theorem outerPositive5N1728 : Covered ⟨⟨5,(11/2)⟩,⟨(227765/4096),(116365/2048)⟩,⟨(323/6400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N1729 outerPositive5N1730

private theorem outerPositive5N1731 : Covered ⟨⟨(11/2),6⟩,⟨(227765/4096),(116365/2048)⟩,⟨(323/6400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N1732 outerPositive5N1733

private theorem outerPositive5N1727 : Covered ⟨⟨5,6⟩,⟨(227765/4096),(116365/2048)⟩,⟨(323/6400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (11/2) outerPositive5N1728 outerPositive5N1731

private theorem outerPositive5N1717 : Covered ⟨⟨5,6⟩,⟨(13925/256),(116365/2048)⟩,⟨(323/6400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (227765/4096) outerPositive5N1718 outerPositive5N1727

private theorem outerPositive5N1707 : Covered ⟨⟨5,6⟩,⟨(13925/256),(116365/2048)⟩,⟨(153/3200),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (323/6400) outerPositive5N1708 outerPositive5N1717

private theorem outerPositive5N1736 : Covered ⟨⟨5,6⟩,⟨(116365/2048),(237695/4096)⟩,⟨(153/3200),(323/6400)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (11/2) outerPositive5N1737 outerPositive5N1738

private theorem outerPositive5N1735 : Covered ⟨⟨5,6⟩,⟨(116365/2048),(60665/1024)⟩,⟨(153/3200),(323/6400)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (237695/4096) outerPositive5N1736 outerPositive5N1739

private theorem outerPositive5N1741 : Covered ⟨⟨5,6⟩,⟨(116365/2048),(237695/4096)⟩,⟨(323/6400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (11/2) outerPositive5N1742 outerPositive5N1743

private theorem outerPositive5N1744 : Covered ⟨⟨5,6⟩,⟨(237695/4096),(60665/1024)⟩,⟨(323/6400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (11/2) outerPositive5N1745 outerPositive5N1746

private theorem outerPositive5N1740 : Covered ⟨⟨5,6⟩,⟨(116365/2048),(60665/1024)⟩,⟨(323/6400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (237695/4096) outerPositive5N1741 outerPositive5N1744

private theorem outerPositive5N1734 : Covered ⟨⟨5,6⟩,⟨(116365/2048),(60665/1024)⟩,⟨(153/3200),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (323/6400) outerPositive5N1735 outerPositive5N1740

private theorem outerPositive5N1706 : Covered ⟨⟨5,6⟩,⟨(13925/256),(60665/1024)⟩,⟨(153/3200),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (116365/2048) outerPositive5N1707 outerPositive5N1734

private theorem outerPositive5N1684 : Covered ⟨⟨5,6⟩,⟨(13925/256),(60665/1024)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (153/3200) outerPositive5N1685 outerPositive5N1706

private theorem outerPositive5N1752 : Covered ⟨⟨5,6⟩,⟨(60665/1024),(126295/2048)⟩,⟨(17/400),(153/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitR (289/6400) outerPositive5N1753 outerPositive5N1754

private theorem outerPositive5N1750 : Covered ⟨⟨5,6⟩,⟨(60665/1024),(126295/2048)⟩,⟨(17/400),(153/3200)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N1751 outerPositive5N1752

private theorem outerPositive5N1749 : Covered ⟨⟨5,6⟩,⟨(60665/1024),(32815/512)⟩,⟨(17/400),(153/3200)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (126295/2048) outerPositive5N1750 outerPositive5N1755

private theorem outerPositive5N1748 : Covered ⟨⟨5,6⟩,⟨(60665/1024),(32815/512)⟩,⟨(17/400),(153/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N1749 outerPositive5N1756

private theorem outerPositive5N1759 : Covered ⟨⟨5,6⟩,⟨(60665/1024),(126295/2048)⟩,⟨(153/3200),(323/6400)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (11/2) outerPositive5N1760 outerPositive5N1761

private theorem outerPositive5N1762 : Covered ⟨⟨5,6⟩,⟨(60665/1024),(126295/2048)⟩,⟨(323/6400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (11/2) outerPositive5N1763 outerPositive5N1764

private theorem outerPositive5N1758 : Covered ⟨⟨5,6⟩,⟨(60665/1024),(126295/2048)⟩,⟨(153/3200),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (323/6400) outerPositive5N1759 outerPositive5N1762

private theorem outerPositive5N1765 : Covered ⟨⟨5,6⟩,⟨(126295/2048),(32815/512)⟩,⟨(153/3200),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (323/6400) outerPositive5N1766 outerPositive5N1767

private theorem outerPositive5N1757 : Covered ⟨⟨5,6⟩,⟨(60665/1024),(32815/512)⟩,⟨(153/3200),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (126295/2048) outerPositive5N1758 outerPositive5N1765

private theorem outerPositive5N1747 : Covered ⟨⟨5,6⟩,⟨(60665/1024),(32815/512)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (153/3200) outerPositive5N1748 outerPositive5N1757

private theorem outerPositive5N1683 : Covered ⟨⟨5,6⟩,⟨(13925/256),(32815/512)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (60665/1024) outerPositive5N1684 outerPositive5N1747

private theorem outerPositive5N1776 : Covered ⟨⟨5,(11/2)⟩,⟨(13925/256),(227765/4096)⟩,⟨(17/320),(187/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitR (357/6400) outerPositive5N1777 outerPositive5N1778

private theorem outerPositive5N1779 : Covered ⟨⟨(11/2),6⟩,⟨(13925/256),(227765/4096)⟩,⟨(17/320),(187/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitR (357/6400) outerPositive5N1780 outerPositive5N1781

private theorem outerPositive5N1775 : Covered ⟨⟨5,6⟩,⟨(13925/256),(227765/4096)⟩,⟨(17/320),(187/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitA (11/2) outerPositive5N1776 outerPositive5N1779

private theorem outerPositive5N1782 : Covered ⟨⟨5,6⟩,⟨(227765/4096),(116365/2048)⟩,⟨(17/320),(187/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitA (11/2) outerPositive5N1783 outerPositive5N1784

private theorem outerPositive5N1774 : Covered ⟨⟨5,6⟩,⟨(13925/256),(116365/2048)⟩,⟨(17/320),(187/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitW (227765/4096) outerPositive5N1775 outerPositive5N1782

private theorem outerPositive5N1772 : Covered ⟨⟨5,6⟩,⟨(13925/256),(116365/2048)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N1773 outerPositive5N1774

private theorem outerPositive5N1790 : Covered ⟨⟨5,(11/2)⟩,⟨(13925/256),(227765/4096)⟩,⟨(17/320),(357/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (21/4) outerPositive5N1791 outerPositive5N1792

private theorem outerPositive5N1793 : Covered ⟨⟨5,(11/2)⟩,⟨(227765/4096),(116365/2048)⟩,⟨(17/320),(357/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (21/4) outerPositive5N1794 outerPositive5N1795

private theorem outerPositive5N1789 : Covered ⟨⟨5,(11/2)⟩,⟨(13925/256),(116365/2048)⟩,⟨(17/320),(357/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (227765/4096) outerPositive5N1790 outerPositive5N1793

private theorem outerPositive5N1801 : Covered ⟨⟨(43/8),(11/2)⟩,⟨(13925/256),(227765/4096)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (731/12800) outerPositive5N1802 outerPositive5N1803

private theorem outerPositive5N1799 : Covered ⟨⟨(21/4),(11/2)⟩,⟨(13925/256),(227765/4096)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (43/8) outerPositive5N1800 outerPositive5N1801

private theorem outerPositive5N1798 : Covered ⟨⟨(21/4),(11/2)⟩,⟨(13925/256),(116365/2048)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (227765/4096) outerPositive5N1799 outerPositive5N1804

private theorem outerPositive5N1796 : Covered ⟨⟨5,(11/2)⟩,⟨(13925/256),(116365/2048)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (21/4) outerPositive5N1797 outerPositive5N1798

private theorem outerPositive5N1788 : Covered ⟨⟨5,(11/2)⟩,⟨(13925/256),(116365/2048)⟩,⟨(17/320),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (357/6400) outerPositive5N1789 outerPositive5N1796

private theorem outerPositive5N1807 : Covered ⟨⟨(11/2),6⟩,⟨(13925/256),(227765/4096)⟩,⟨(17/320),(357/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (450565/8192) outerPositive5N1808 outerPositive5N1809

private theorem outerPositive5N1806 : Covered ⟨⟨(11/2),6⟩,⟨(13925/256),(116365/2048)⟩,⟨(17/320),(357/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (227765/4096) outerPositive5N1807 outerPositive5N1810

private theorem outerPositive5N1813 : Covered ⟨⟨(11/2),6⟩,⟨(13925/256),(450565/8192)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (731/12800) outerPositive5N1814 outerPositive5N1815

private theorem outerPositive5N1816 : Covered ⟨⟨(11/2),6⟩,⟨(450565/8192),(227765/4096)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (731/12800) outerPositive5N1817 outerPositive5N1818

private theorem outerPositive5N1812 : Covered ⟨⟨(11/2),6⟩,⟨(13925/256),(227765/4096)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (450565/8192) outerPositive5N1813 outerPositive5N1816

private theorem outerPositive5N1819 : Covered ⟨⟨(11/2),6⟩,⟨(227765/4096),(116365/2048)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (731/12800) outerPositive5N1820 outerPositive5N1821

private theorem outerPositive5N1811 : Covered ⟨⟨(11/2),6⟩,⟨(13925/256),(116365/2048)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (227765/4096) outerPositive5N1812 outerPositive5N1819

private theorem outerPositive5N1805 : Covered ⟨⟨(11/2),6⟩,⟨(13925/256),(116365/2048)⟩,⟨(17/320),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (357/6400) outerPositive5N1806 outerPositive5N1811

private theorem outerPositive5N1787 : Covered ⟨⟨5,6⟩,⟨(13925/256),(116365/2048)⟩,⟨(17/320),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (11/2) outerPositive5N1788 outerPositive5N1805

private theorem outerPositive5N1786 : Covered ⟨⟨5,6⟩,⟨(13925/256),(116365/2048)⟩,⟨(17/320),(187/3200)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitJ (23/160) outerPositive5N1787 outerPositive5N1822

private theorem outerPositive5N1785 : Covered ⟨⟨5,6⟩,⟨(13925/256),(116365/2048)⟩,⟨(17/320),(187/3200)⟩,⟨(23/200),(23/100)⟩⟩ :=
  splitJ (69/400) outerPositive5N1786 outerPositive5N1823

private theorem outerPositive5N1771 : Covered ⟨⟨5,6⟩,⟨(13925/256),(116365/2048)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N1772 outerPositive5N1785

private theorem outerPositive5N1828 : Covered ⟨⟨5,6⟩,⟨(116365/2048),(237695/4096)⟩,⟨(17/320),(187/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitA (11/2) outerPositive5N1829 outerPositive5N1830

private theorem outerPositive5N1827 : Covered ⟨⟨5,6⟩,⟨(116365/2048),(60665/1024)⟩,⟨(17/320),(187/3200)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitW (237695/4096) outerPositive5N1828 outerPositive5N1831

private theorem outerPositive5N1825 : Covered ⟨⟨5,6⟩,⟨(116365/2048),(60665/1024)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N1826 outerPositive5N1827

private theorem outerPositive5N1836 : Covered ⟨⟨5,(11/2)⟩,⟨(116365/2048),(60665/1024)⟩,⟨(17/320),(357/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (237695/4096) outerPositive5N1837 outerPositive5N1838

private theorem outerPositive5N1839 : Covered ⟨⟨(11/2),6⟩,⟨(116365/2048),(60665/1024)⟩,⟨(17/320),(357/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (237695/4096) outerPositive5N1840 outerPositive5N1841

private theorem outerPositive5N1835 : Covered ⟨⟨5,6⟩,⟨(116365/2048),(60665/1024)⟩,⟨(17/320),(357/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (11/2) outerPositive5N1836 outerPositive5N1839

private theorem outerPositive5N1845 : Covered ⟨⟨(21/4),(11/2)⟩,⟨(116365/2048),(60665/1024)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (237695/4096) outerPositive5N1846 outerPositive5N1847

private theorem outerPositive5N1843 : Covered ⟨⟨5,(11/2)⟩,⟨(116365/2048),(60665/1024)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (21/4) outerPositive5N1844 outerPositive5N1845

private theorem outerPositive5N1848 : Covered ⟨⟨(11/2),6⟩,⟨(116365/2048),(60665/1024)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (237695/4096) outerPositive5N1849 outerPositive5N1850

private theorem outerPositive5N1842 : Covered ⟨⟨5,6⟩,⟨(116365/2048),(60665/1024)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (11/2) outerPositive5N1843 outerPositive5N1848

private theorem outerPositive5N1834 : Covered ⟨⟨5,6⟩,⟨(116365/2048),(60665/1024)⟩,⟨(17/320),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (357/6400) outerPositive5N1835 outerPositive5N1842

private theorem outerPositive5N1833 : Covered ⟨⟨5,6⟩,⟨(116365/2048),(60665/1024)⟩,⟨(17/320),(187/3200)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitJ (23/160) outerPositive5N1834 outerPositive5N1851

private theorem outerPositive5N1832 : Covered ⟨⟨5,6⟩,⟨(116365/2048),(60665/1024)⟩,⟨(17/320),(187/3200)⟩,⟨(23/200),(23/100)⟩⟩ :=
  splitJ (69/400) outerPositive5N1833 outerPositive5N1852

private theorem outerPositive5N1824 : Covered ⟨⟨5,6⟩,⟨(116365/2048),(60665/1024)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N1825 outerPositive5N1832

private theorem outerPositive5N1770 : Covered ⟨⟨5,6⟩,⟨(13925/256),(60665/1024)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (116365/2048) outerPositive5N1771 outerPositive5N1824

private theorem outerPositive5N1855 : Covered ⟨⟨5,(11/2)⟩,⟨(13925/256),(116365/2048)⟩,⟨(187/3200),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (227765/4096) outerPositive5N1856 outerPositive5N1857

private theorem outerPositive5N1862 : Covered ⟨⟨(11/2),6⟩,⟨(13925/256),(227765/4096)⟩,⟨(187/3200),(51/800)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitR (391/6400) outerPositive5N1863 outerPositive5N1864

private theorem outerPositive5N1861 : Covered ⟨⟨(11/2),6⟩,⟨(13925/256),(116365/2048)⟩,⟨(187/3200),(51/800)⟩,⟨(23/400),(23/200)⟩⟩ :=
  splitW (227765/4096) outerPositive5N1862 outerPositive5N1865

private theorem outerPositive5N1859 : Covered ⟨⟨(11/2),6⟩,⟨(13925/256),(116365/2048)⟩,⟨(187/3200),(51/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N1860 outerPositive5N1861

private theorem outerPositive5N1873 : Covered ⟨⟨(23/4),6⟩,⟨(13925/256),(450565/8192)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (153/2560) outerPositive5N1874 outerPositive5N1875

private theorem outerPositive5N1872 : Covered ⟨⟨(23/4),6⟩,⟨(13925/256),(450565/8192)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitJ (23/160) outerPositive5N1873 outerPositive5N1876

private theorem outerPositive5N1870 : Covered ⟨⟨(11/2),6⟩,⟨(13925/256),(450565/8192)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitA (23/4) outerPositive5N1871 outerPositive5N1872

private theorem outerPositive5N1880 : Covered ⟨⟨(23/4),6⟩,⟨(450565/8192),(227765/4096)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (153/2560) outerPositive5N1881 outerPositive5N1882

private theorem outerPositive5N1879 : Covered ⟨⟨(23/4),6⟩,⟨(450565/8192),(227765/4096)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitJ (23/160) outerPositive5N1880 outerPositive5N1883

private theorem outerPositive5N1877 : Covered ⟨⟨(11/2),6⟩,⟨(450565/8192),(227765/4096)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitA (23/4) outerPositive5N1878 outerPositive5N1879

private theorem outerPositive5N1869 : Covered ⟨⟨(11/2),6⟩,⟨(13925/256),(227765/4096)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitW (450565/8192) outerPositive5N1870 outerPositive5N1877

private theorem outerPositive5N1886 : Covered ⟨⟨(23/4),6⟩,⟨(13925/256),(227765/4096)⟩,⟨(391/6400),(51/800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitW (450565/8192) outerPositive5N1887 outerPositive5N1888

private theorem outerPositive5N1884 : Covered ⟨⟨(11/2),6⟩,⟨(13925/256),(227765/4096)⟩,⟨(391/6400),(51/800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitA (23/4) outerPositive5N1885 outerPositive5N1886

private theorem outerPositive5N1868 : Covered ⟨⟨(11/2),6⟩,⟨(13925/256),(227765/4096)⟩,⟨(187/3200),(51/800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitR (391/6400) outerPositive5N1869 outerPositive5N1884

private theorem outerPositive5N1892 : Covered ⟨⟨(11/2),6⟩,⟨(227765/4096),(116365/2048)⟩,⟨(187/3200),(153/2560)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitW (460495/8192) outerPositive5N1893 outerPositive5N1894

private theorem outerPositive5N1891 : Covered ⟨⟨(11/2),6⟩,⟨(227765/4096),(116365/2048)⟩,⟨(187/3200),(153/2560)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitJ (23/160) outerPositive5N1892 outerPositive5N1895

private theorem outerPositive5N1896 : Covered ⟨⟨(11/2),6⟩,⟨(227765/4096),(116365/2048)⟩,⟨(153/2560),(391/6400)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitA (23/4) outerPositive5N1897 outerPositive5N1898

private theorem outerPositive5N1890 : Covered ⟨⟨(11/2),6⟩,⟨(227765/4096),(116365/2048)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitR (153/2560) outerPositive5N1891 outerPositive5N1896

private theorem outerPositive5N1901 : Covered ⟨⟨(23/4),6⟩,⟨(227765/4096),(116365/2048)⟩,⟨(391/6400),(51/800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitW (460495/8192) outerPositive5N1902 outerPositive5N1903

private theorem outerPositive5N1899 : Covered ⟨⟨(11/2),6⟩,⟨(227765/4096),(116365/2048)⟩,⟨(391/6400),(51/800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitA (23/4) outerPositive5N1900 outerPositive5N1901

private theorem outerPositive5N1889 : Covered ⟨⟨(11/2),6⟩,⟨(227765/4096),(116365/2048)⟩,⟨(187/3200),(51/800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitR (391/6400) outerPositive5N1890 outerPositive5N1899

private theorem outerPositive5N1867 : Covered ⟨⟨(11/2),6⟩,⟨(13925/256),(116365/2048)⟩,⟨(187/3200),(51/800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitW (227765/4096) outerPositive5N1868 outerPositive5N1889

private theorem outerPositive5N1866 : Covered ⟨⟨(11/2),6⟩,⟨(13925/256),(116365/2048)⟩,⟨(187/3200),(51/800)⟩,⟨(23/200),(23/100)⟩⟩ :=
  splitJ (69/400) outerPositive5N1867 outerPositive5N1904

private theorem outerPositive5N1858 : Covered ⟨⟨(11/2),6⟩,⟨(13925/256),(116365/2048)⟩,⟨(187/3200),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N1859 outerPositive5N1866

private theorem outerPositive5N1854 : Covered ⟨⟨5,6⟩,⟨(13925/256),(116365/2048)⟩,⟨(187/3200),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (11/2) outerPositive5N1855 outerPositive5N1858

private theorem outerPositive5N1906 : Covered ⟨⟨5,(11/2)⟩,⟨(116365/2048),(60665/1024)⟩,⟨(187/3200),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (237695/4096) outerPositive5N1907 outerPositive5N1908

private theorem outerPositive5N1910 : Covered ⟨⟨(11/2),6⟩,⟨(116365/2048),(60665/1024)⟩,⟨(187/3200),(51/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N1911 outerPositive5N1912

private theorem outerPositive5N1916 : Covered ⟨⟨(11/2),6⟩,⟨(116365/2048),(237695/4096)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitR (153/2560) outerPositive5N1917 outerPositive5N1918

private theorem outerPositive5N1915 : Covered ⟨⟨(11/2),6⟩,⟨(116365/2048),(60665/1024)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitW (237695/4096) outerPositive5N1916 outerPositive5N1919

private theorem outerPositive5N1923 : Covered ⟨⟨(23/4),6⟩,⟨(116365/2048),(237695/4096)⟩,⟨(391/6400),(51/800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitW (470425/8192) outerPositive5N1924 outerPositive5N1925

private theorem outerPositive5N1922 : Covered ⟨⟨(23/4),6⟩,⟨(116365/2048),(60665/1024)⟩,⟨(391/6400),(51/800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitW (237695/4096) outerPositive5N1923 outerPositive5N1926

private theorem outerPositive5N1920 : Covered ⟨⟨(11/2),6⟩,⟨(116365/2048),(60665/1024)⟩,⟨(391/6400),(51/800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitA (23/4) outerPositive5N1921 outerPositive5N1922

private theorem outerPositive5N1914 : Covered ⟨⟨(11/2),6⟩,⟨(116365/2048),(60665/1024)⟩,⟨(187/3200),(51/800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitR (391/6400) outerPositive5N1915 outerPositive5N1920

private theorem outerPositive5N1913 : Covered ⟨⟨(11/2),6⟩,⟨(116365/2048),(60665/1024)⟩,⟨(187/3200),(51/800)⟩,⟨(23/200),(23/100)⟩⟩ :=
  splitJ (69/400) outerPositive5N1914 outerPositive5N1927

private theorem outerPositive5N1909 : Covered ⟨⟨(11/2),6⟩,⟨(116365/2048),(60665/1024)⟩,⟨(187/3200),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N1910 outerPositive5N1913

private theorem outerPositive5N1905 : Covered ⟨⟨5,6⟩,⟨(116365/2048),(60665/1024)⟩,⟨(187/3200),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (11/2) outerPositive5N1906 outerPositive5N1909

private theorem outerPositive5N1853 : Covered ⟨⟨5,6⟩,⟨(13925/256),(60665/1024)⟩,⟨(187/3200),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (116365/2048) outerPositive5N1854 outerPositive5N1905

private theorem outerPositive5N1769 : Covered ⟨⟨5,6⟩,⟨(13925/256),(60665/1024)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (187/3200) outerPositive5N1770 outerPositive5N1853

private theorem outerPositive5N1931 : Covered ⟨⟨5,6⟩,⟨(60665/1024),(126295/2048)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N1932 outerPositive5N1933

private theorem outerPositive5N1937 : Covered ⟨⟨5,6⟩,⟨(60665/1024),(126295/2048)⟩,⟨(17/320),(357/6400)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (11/2) outerPositive5N1938 outerPositive5N1939

private theorem outerPositive5N1940 : Covered ⟨⟨5,6⟩,⟨(60665/1024),(126295/2048)⟩,⟨(357/6400),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitA (11/2) outerPositive5N1941 outerPositive5N1942

private theorem outerPositive5N1936 : Covered ⟨⟨5,6⟩,⟨(60665/1024),(126295/2048)⟩,⟨(17/320),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (357/6400) outerPositive5N1937 outerPositive5N1940

private theorem outerPositive5N1935 : Covered ⟨⟨5,6⟩,⟨(60665/1024),(126295/2048)⟩,⟨(17/320),(187/3200)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitJ (23/160) outerPositive5N1936 outerPositive5N1943

private theorem outerPositive5N1934 : Covered ⟨⟨5,6⟩,⟨(60665/1024),(126295/2048)⟩,⟨(17/320),(187/3200)⟩,⟨(23/200),(23/100)⟩⟩ :=
  splitJ (69/400) outerPositive5N1935 outerPositive5N1944

private theorem outerPositive5N1930 : Covered ⟨⟨5,6⟩,⟨(60665/1024),(126295/2048)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N1931 outerPositive5N1934

private theorem outerPositive5N1949 : Covered ⟨⟨5,6⟩,⟨(126295/2048),(32815/512)⟩,⟨(17/320),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (357/6400) outerPositive5N1950 outerPositive5N1951

private theorem outerPositive5N1948 : Covered ⟨⟨5,6⟩,⟨(126295/2048),(32815/512)⟩,⟨(17/320),(187/3200)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitJ (23/160) outerPositive5N1949 outerPositive5N1952

private theorem outerPositive5N1947 : Covered ⟨⟨5,6⟩,⟨(126295/2048),(32815/512)⟩,⟨(17/320),(187/3200)⟩,⟨(23/200),(23/100)⟩⟩ :=
  splitJ (69/400) outerPositive5N1948 outerPositive5N1953

private theorem outerPositive5N1945 : Covered ⟨⟨5,6⟩,⟨(126295/2048),(32815/512)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N1946 outerPositive5N1947

private theorem outerPositive5N1929 : Covered ⟨⟨5,6⟩,⟨(60665/1024),(32815/512)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (126295/2048) outerPositive5N1930 outerPositive5N1945

private theorem outerPositive5N1956 : Covered ⟨⟨5,(11/2)⟩,⟨(60665/1024),(126295/2048)⟩,⟨(187/3200),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (247625/4096) outerPositive5N1957 outerPositive5N1958

private theorem outerPositive5N1963 : Covered ⟨⟨(11/2),6⟩,⟨(60665/1024),(126295/2048)⟩,⟨(187/3200),(391/6400)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitW (247625/4096) outerPositive5N1964 outerPositive5N1965

private theorem outerPositive5N1968 : Covered ⟨⟨(23/4),6⟩,⟨(60665/1024),(126295/2048)⟩,⟨(391/6400),(51/800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitW (247625/4096) outerPositive5N1969 outerPositive5N1970

private theorem outerPositive5N1966 : Covered ⟨⟨(11/2),6⟩,⟨(60665/1024),(126295/2048)⟩,⟨(391/6400),(51/800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitA (23/4) outerPositive5N1967 outerPositive5N1968

private theorem outerPositive5N1962 : Covered ⟨⟨(11/2),6⟩,⟨(60665/1024),(126295/2048)⟩,⟨(187/3200),(51/800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitR (391/6400) outerPositive5N1963 outerPositive5N1966

private theorem outerPositive5N1961 : Covered ⟨⟨(11/2),6⟩,⟨(60665/1024),(126295/2048)⟩,⟨(187/3200),(51/800)⟩,⟨(23/200),(23/100)⟩⟩ :=
  splitJ (69/400) outerPositive5N1962 outerPositive5N1971

private theorem outerPositive5N1959 : Covered ⟨⟨(11/2),6⟩,⟨(60665/1024),(126295/2048)⟩,⟨(187/3200),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N1960 outerPositive5N1961

private theorem outerPositive5N1955 : Covered ⟨⟨5,6⟩,⟨(60665/1024),(126295/2048)⟩,⟨(187/3200),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (11/2) outerPositive5N1956 outerPositive5N1959

private theorem outerPositive5N1977 : Covered ⟨⟨(11/2),6⟩,⟨(126295/2048),(32815/512)⟩,⟨(187/3200),(51/800)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitR (391/6400) outerPositive5N1978 outerPositive5N1979

private theorem outerPositive5N1976 : Covered ⟨⟨(11/2),6⟩,⟨(126295/2048),(32815/512)⟩,⟨(187/3200),(51/800)⟩,⟨(23/200),(23/100)⟩⟩ :=
  splitJ (69/400) outerPositive5N1977 outerPositive5N1980

private theorem outerPositive5N1974 : Covered ⟨⟨(11/2),6⟩,⟨(126295/2048),(32815/512)⟩,⟨(187/3200),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N1975 outerPositive5N1976

private theorem outerPositive5N1972 : Covered ⟨⟨5,6⟩,⟨(126295/2048),(32815/512)⟩,⟨(187/3200),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (11/2) outerPositive5N1973 outerPositive5N1974

private theorem outerPositive5N1954 : Covered ⟨⟨5,6⟩,⟨(60665/1024),(32815/512)⟩,⟨(187/3200),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (126295/2048) outerPositive5N1955 outerPositive5N1972

private theorem outerPositive5N1928 : Covered ⟨⟨5,6⟩,⟨(60665/1024),(32815/512)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (187/3200) outerPositive5N1929 outerPositive5N1954

private theorem outerPositive5N1768 : Covered ⟨⟨5,6⟩,⟨(13925/256),(32815/512)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (60665/1024) outerPositive5N1769 outerPositive5N1928

private theorem outerPositive5N1682 : Covered ⟨⟨5,6⟩,⟨(13925/256),(32815/512)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/320) outerPositive5N1683 outerPositive5N1768

private theorem outerPositive5N1985 : Covered ⟨⟨5,6⟩,⟨(32815/512),(70595/1024)⟩,⟨(17/400),(153/3200)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (136225/2048) outerPositive5N1986 outerPositive5N1987

private theorem outerPositive5N1984 : Covered ⟨⟨5,6⟩,⟨(32815/512),(70595/1024)⟩,⟨(17/400),(153/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N1985 outerPositive5N1988

private theorem outerPositive5N1989 : Covered ⟨⟨5,6⟩,⟨(32815/512),(70595/1024)⟩,⟨(153/3200),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (136225/2048) outerPositive5N1990 outerPositive5N1991

private theorem outerPositive5N1983 : Covered ⟨⟨5,6⟩,⟨(32815/512),(70595/1024)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (153/3200) outerPositive5N1984 outerPositive5N1989

private theorem outerPositive5N1992 : Covered ⟨⟨5,6⟩,⟨(70595/1024),(9445/128)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (153/3200) outerPositive5N1993 outerPositive5N1994

private theorem outerPositive5N1982 : Covered ⟨⟨5,6⟩,⟨(32815/512),(9445/128)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (70595/1024) outerPositive5N1983 outerPositive5N1992

private theorem outerPositive5N2002 : Covered ⟨⟨5,6⟩,⟨(32815/512),(136225/2048)⟩,⟨(17/320),(187/3200)⟩,⟨(23/200),(23/160)⟩⟩ :=
  splitR (357/6400) outerPositive5N2003 outerPositive5N2004

private theorem outerPositive5N2001 : Covered ⟨⟨5,6⟩,⟨(32815/512),(136225/2048)⟩,⟨(17/320),(187/3200)⟩,⟨(23/200),(69/400)⟩⟩ :=
  splitJ (23/160) outerPositive5N2002 outerPositive5N2005

private theorem outerPositive5N2000 : Covered ⟨⟨5,6⟩,⟨(32815/512),(136225/2048)⟩,⟨(17/320),(187/3200)⟩,⟨(23/200),(23/100)⟩⟩ :=
  splitJ (69/400) outerPositive5N2001 outerPositive5N2006

private theorem outerPositive5N1998 : Covered ⟨⟨5,6⟩,⟨(32815/512),(136225/2048)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N1999 outerPositive5N2000

private theorem outerPositive5N1997 : Covered ⟨⟨5,6⟩,⟨(32815/512),(70595/1024)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (136225/2048) outerPositive5N1998 outerPositive5N2007

private theorem outerPositive5N2011 : Covered ⟨⟨(11/2),6⟩,⟨(32815/512),(136225/2048)⟩,⟨(187/3200),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N2012 outerPositive5N2013

private theorem outerPositive5N2009 : Covered ⟨⟨5,6⟩,⟨(32815/512),(136225/2048)⟩,⟨(187/3200),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (11/2) outerPositive5N2010 outerPositive5N2011

private theorem outerPositive5N2014 : Covered ⟨⟨5,6⟩,⟨(136225/2048),(70595/1024)⟩,⟨(187/3200),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (11/2) outerPositive5N2015 outerPositive5N2016

private theorem outerPositive5N2008 : Covered ⟨⟨5,6⟩,⟨(32815/512),(70595/1024)⟩,⟨(187/3200),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (136225/2048) outerPositive5N2009 outerPositive5N2014

private theorem outerPositive5N1996 : Covered ⟨⟨5,6⟩,⟨(32815/512),(70595/1024)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (187/3200) outerPositive5N1997 outerPositive5N2008

private theorem outerPositive5N2018 : Covered ⟨⟨5,6⟩,⟨(70595/1024),(9445/128)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (146155/2048) outerPositive5N2019 outerPositive5N2020

private theorem outerPositive5N2021 : Covered ⟨⟨5,6⟩,⟨(70595/1024),(9445/128)⟩,⟨(187/3200),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (146155/2048) outerPositive5N2022 outerPositive5N2023

private theorem outerPositive5N2017 : Covered ⟨⟨5,6⟩,⟨(70595/1024),(9445/128)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (187/3200) outerPositive5N2018 outerPositive5N2021

private theorem outerPositive5N1995 : Covered ⟨⟨5,6⟩,⟨(32815/512),(9445/128)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (70595/1024) outerPositive5N1996 outerPositive5N2017

private theorem outerPositive5N1981 : Covered ⟨⟨5,6⟩,⟨(32815/512),(9445/128)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/320) outerPositive5N1982 outerPositive5N1995

private theorem outerPositive5N1681 : Covered ⟨⟨5,6⟩,⟨(13925/256),(9445/128)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (32815/512) outerPositive5N1682 outerPositive5N1981

private theorem outerPositive5N2030 : Covered ⟨⟨5,(11/2)⟩,⟨(13925/256),(60665/1024)⟩,⟨(51/800),(221/3200)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (116365/2048) outerPositive5N2031 outerPositive5N2032

private theorem outerPositive5N2029 : Covered ⟨⟨5,(11/2)⟩,⟨(13925/256),(60665/1024)⟩,⟨(51/800),(221/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N2030 outerPositive5N2033

private theorem outerPositive5N2036 : Covered ⟨⟨(11/2),6⟩,⟨(13925/256),(227765/4096)⟩,⟨(51/800),(221/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/256) outerPositive5N2037 outerPositive5N2038

private theorem outerPositive5N2035 : Covered ⟨⟨(11/2),6⟩,⟨(13925/256),(116365/2048)⟩,⟨(51/800),(221/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (227765/4096) outerPositive5N2036 outerPositive5N2039

private theorem outerPositive5N2040 : Covered ⟨⟨(11/2),6⟩,⟨(116365/2048),(60665/1024)⟩,⟨(51/800),(221/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (237695/4096) outerPositive5N2041 outerPositive5N2042

private theorem outerPositive5N2034 : Covered ⟨⟨(11/2),6⟩,⟨(13925/256),(60665/1024)⟩,⟨(51/800),(221/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (116365/2048) outerPositive5N2035 outerPositive5N2040

private theorem outerPositive5N2028 : Covered ⟨⟨5,6⟩,⟨(13925/256),(60665/1024)⟩,⟨(51/800),(221/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (11/2) outerPositive5N2029 outerPositive5N2034

private theorem outerPositive5N2046 : Covered ⟨⟨(11/2),6⟩,⟨(13925/256),(60665/1024)⟩,⟨(221/3200),(119/1600)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (116365/2048) outerPositive5N2047 outerPositive5N2048

private theorem outerPositive5N2045 : Covered ⟨⟨(11/2),6⟩,⟨(13925/256),(60665/1024)⟩,⟨(221/3200),(119/1600)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N2046 outerPositive5N2049

private theorem outerPositive5N2043 : Covered ⟨⟨5,6⟩,⟨(13925/256),(60665/1024)⟩,⟨(221/3200),(119/1600)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (11/2) outerPositive5N2044 outerPositive5N2045

private theorem outerPositive5N2027 : Covered ⟨⟨5,6⟩,⟨(13925/256),(60665/1024)⟩,⟨(51/800),(119/1600)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (221/3200) outerPositive5N2028 outerPositive5N2043

private theorem outerPositive5N2054 : Covered ⟨⟨(11/2),6⟩,⟨(60665/1024),(126295/2048)⟩,⟨(51/800),(221/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (247625/4096) outerPositive5N2055 outerPositive5N2056

private theorem outerPositive5N2057 : Covered ⟨⟨(11/2),6⟩,⟨(126295/2048),(32815/512)⟩,⟨(51/800),(221/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (257555/4096) outerPositive5N2058 outerPositive5N2059

private theorem outerPositive5N2053 : Covered ⟨⟨(11/2),6⟩,⟨(60665/1024),(32815/512)⟩,⟨(51/800),(221/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (126295/2048) outerPositive5N2054 outerPositive5N2057

private theorem outerPositive5N2051 : Covered ⟨⟨5,6⟩,⟨(60665/1024),(32815/512)⟩,⟨(51/800),(221/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (11/2) outerPositive5N2052 outerPositive5N2053

private theorem outerPositive5N2060 : Covered ⟨⟨5,6⟩,⟨(60665/1024),(32815/512)⟩,⟨(221/3200),(119/1600)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (11/2) outerPositive5N2061 outerPositive5N2062

private theorem outerPositive5N2050 : Covered ⟨⟨5,6⟩,⟨(60665/1024),(32815/512)⟩,⟨(51/800),(119/1600)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (221/3200) outerPositive5N2051 outerPositive5N2060

private theorem outerPositive5N2026 : Covered ⟨⟨5,6⟩,⟨(13925/256),(32815/512)⟩,⟨(51/800),(119/1600)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (60665/1024) outerPositive5N2027 outerPositive5N2050

private theorem outerPositive5N2063 : Covered ⟨⟨5,6⟩,⟨(13925/256),(32815/512)⟩,⟨(119/1600),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (60665/1024) outerPositive5N2064 outerPositive5N2065

private theorem outerPositive5N2025 : Covered ⟨⟨5,6⟩,⟨(13925/256),(32815/512)⟩,⟨(51/800),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (119/1600) outerPositive5N2026 outerPositive5N2063

private theorem outerPositive5N2071 : Covered ⟨⟨(11/2),6⟩,⟨(32815/512),(70595/1024)⟩,⟨(51/800),(221/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (136225/2048) outerPositive5N2072 outerPositive5N2073

private theorem outerPositive5N2069 : Covered ⟨⟨5,6⟩,⟨(32815/512),(70595/1024)⟩,⟨(51/800),(221/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (11/2) outerPositive5N2070 outerPositive5N2071

private theorem outerPositive5N2068 : Covered ⟨⟨5,6⟩,⟨(32815/512),(70595/1024)⟩,⟨(51/800),(119/1600)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (221/3200) outerPositive5N2069 outerPositive5N2074

private theorem outerPositive5N2078 : Covered ⟨⟨(11/2),6⟩,⟨(70595/1024),(9445/128)⟩,⟨(51/800),(221/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (146155/2048) outerPositive5N2079 outerPositive5N2080

private theorem outerPositive5N2076 : Covered ⟨⟨5,6⟩,⟨(70595/1024),(9445/128)⟩,⟨(51/800),(221/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (11/2) outerPositive5N2077 outerPositive5N2078

private theorem outerPositive5N2075 : Covered ⟨⟨5,6⟩,⟨(70595/1024),(9445/128)⟩,⟨(51/800),(119/1600)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (221/3200) outerPositive5N2076 outerPositive5N2081

private theorem outerPositive5N2067 : Covered ⟨⟨5,6⟩,⟨(32815/512),(9445/128)⟩,⟨(51/800),(119/1600)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (70595/1024) outerPositive5N2068 outerPositive5N2075

private theorem outerPositive5N2082 : Covered ⟨⟨5,6⟩,⟨(32815/512),(9445/128)⟩,⟨(119/1600),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (70595/1024) outerPositive5N2083 outerPositive5N2084

private theorem outerPositive5N2066 : Covered ⟨⟨5,6⟩,⟨(32815/512),(9445/128)⟩,⟨(51/800),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (119/1600) outerPositive5N2067 outerPositive5N2082

private theorem outerPositive5N2024 : Covered ⟨⟨5,6⟩,⟨(13925/256),(9445/128)⟩,⟨(51/800),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (32815/512) outerPositive5N2025 outerPositive5N2066

private theorem outerPositive5N1680 : Covered ⟨⟨5,6⟩,⟨(13925/256),(9445/128)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (51/800) outerPositive5N1681 outerPositive5N2024

private theorem outerPositive5N1632 : Covered ⟨⟨5,6⟩,⟨(13925/256),(9445/128)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/400) outerPositive5N1633 outerPositive5N1680

private theorem outerPositive5N8 : Covered ⟨⟨5,6⟩,⟨35,(9445/128)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (13925/256) outerPositive5N9 outerPositive5N1632

private theorem outerPositive5N2090 : Covered ⟨⟨5,6⟩,⟨(9445/128),(23855/256)⟩,⟨0,(17/800)⟩,⟨0,(23/400)⟩⟩ :=
  splitR (17/1600) outerPositive5N2091 outerPositive5N2092

private theorem outerPositive5N2089 : Covered ⟨⟨5,6⟩,⟨(9445/128),(7205/64)⟩,⟨0,(17/800)⟩,⟨0,(23/400)⟩⟩ :=
  splitW (23855/256) outerPositive5N2090 outerPositive5N2093

private theorem outerPositive5N2088 : Covered ⟨⟨5,6⟩,⟨(9445/128),(7205/64)⟩,⟨0,(17/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N2089 outerPositive5N2094

private theorem outerPositive5N2087 : Covered ⟨⟨5,6⟩,⟨(9445/128),(7205/64)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N2088 outerPositive5N2095

private theorem outerPositive5N2101 : Covered ⟨⟨5,6⟩,⟨(9445/128),(42745/512)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (80525/1024) outerPositive5N2102 outerPositive5N2103

private theorem outerPositive5N2099 : Covered ⟨⟨5,6⟩,⟨(9445/128),(42745/512)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (51/1600) outerPositive5N2100 outerPositive5N2101

private theorem outerPositive5N2104 : Covered ⟨⟨5,6⟩,⟨(42745/512),(23855/256)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (51/1600) outerPositive5N2105 outerPositive5N2106

private theorem outerPositive5N2098 : Covered ⟨⟨5,6⟩,⟨(9445/128),(23855/256)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (42745/512) outerPositive5N2099 outerPositive5N2104

private theorem outerPositive5N2097 : Covered ⟨⟨5,6⟩,⟨(9445/128),(23855/256)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N2098 outerPositive5N2107

private theorem outerPositive5N2109 : Covered ⟨⟨5,6⟩,⟨(23855/256),(7205/64)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (51/1600) outerPositive5N2110 outerPositive5N2111

private theorem outerPositive5N2108 : Covered ⟨⟨5,6⟩,⟨(23855/256),(7205/64)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N2109 outerPositive5N2112

private theorem outerPositive5N2096 : Covered ⟨⟨5,6⟩,⟨(9445/128),(7205/64)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (23855/256) outerPositive5N2097 outerPositive5N2108

private theorem outerPositive5N2086 : Covered ⟨⟨5,6⟩,⟨(9445/128),(7205/64)⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/800) outerPositive5N2087 outerPositive5N2096

private theorem outerPositive5N2118 : Covered ⟨⟨5,6⟩,⟨(9445/128),(80525/1024)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (153/3200) outerPositive5N2119 outerPositive5N2120

private theorem outerPositive5N2117 : Covered ⟨⟨5,6⟩,⟨(9445/128),(42745/512)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (80525/1024) outerPositive5N2118 outerPositive5N2121

private theorem outerPositive5N2123 : Covered ⟨⟨5,6⟩,⟨(9445/128),(80525/1024)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (187/3200) outerPositive5N2124 outerPositive5N2125

private theorem outerPositive5N2126 : Covered ⟨⟨5,6⟩,⟨(80525/1024),(42745/512)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (187/3200) outerPositive5N2127 outerPositive5N2128

private theorem outerPositive5N2122 : Covered ⟨⟨5,6⟩,⟨(9445/128),(42745/512)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (80525/1024) outerPositive5N2123 outerPositive5N2126

private theorem outerPositive5N2116 : Covered ⟨⟨5,6⟩,⟨(9445/128),(42745/512)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/320) outerPositive5N2117 outerPositive5N2122

private theorem outerPositive5N2131 : Covered ⟨⟨5,6⟩,⟨(42745/512),(23855/256)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (90455/1024) outerPositive5N2132 outerPositive5N2133

private theorem outerPositive5N2129 : Covered ⟨⟨5,6⟩,⟨(42745/512),(23855/256)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/320) outerPositive5N2130 outerPositive5N2131

private theorem outerPositive5N2115 : Covered ⟨⟨5,6⟩,⟨(9445/128),(23855/256)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (42745/512) outerPositive5N2116 outerPositive5N2129

private theorem outerPositive5N2135 : Covered ⟨⟨5,6⟩,⟨(23855/256),(7205/64)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (52675/512) outerPositive5N2136 outerPositive5N2137

private theorem outerPositive5N2138 : Covered ⟨⟨5,6⟩,⟨(23855/256),(7205/64)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (52675/512) outerPositive5N2139 outerPositive5N2140

private theorem outerPositive5N2134 : Covered ⟨⟨5,6⟩,⟨(23855/256),(7205/64)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/320) outerPositive5N2135 outerPositive5N2138

private theorem outerPositive5N2114 : Covered ⟨⟨5,6⟩,⟨(9445/128),(7205/64)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (23855/256) outerPositive5N2115 outerPositive5N2134

private theorem outerPositive5N2146 : Covered ⟨⟨5,6⟩,⟨(9445/128),(80525/1024)⟩,⟨(51/800),(221/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (11/2) outerPositive5N2147 outerPositive5N2148

private theorem outerPositive5N2145 : Covered ⟨⟨5,6⟩,⟨(9445/128),(80525/1024)⟩,⟨(51/800),(119/1600)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (221/3200) outerPositive5N2146 outerPositive5N2149

private theorem outerPositive5N2150 : Covered ⟨⟨5,6⟩,⟨(80525/1024),(42745/512)⟩,⟨(51/800),(119/1600)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (221/3200) outerPositive5N2151 outerPositive5N2152

private theorem outerPositive5N2144 : Covered ⟨⟨5,6⟩,⟨(9445/128),(42745/512)⟩,⟨(51/800),(119/1600)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (80525/1024) outerPositive5N2145 outerPositive5N2150

private theorem outerPositive5N2143 : Covered ⟨⟨5,6⟩,⟨(9445/128),(42745/512)⟩,⟨(51/800),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (119/1600) outerPositive5N2144 outerPositive5N2153

private theorem outerPositive5N2155 : Covered ⟨⟨5,6⟩,⟨(42745/512),(23855/256)⟩,⟨(51/800),(119/1600)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (221/3200) outerPositive5N2156 outerPositive5N2157

private theorem outerPositive5N2154 : Covered ⟨⟨5,6⟩,⟨(42745/512),(23855/256)⟩,⟨(51/800),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (119/1600) outerPositive5N2155 outerPositive5N2158

private theorem outerPositive5N2142 : Covered ⟨⟨5,6⟩,⟨(9445/128),(23855/256)⟩,⟨(51/800),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (42745/512) outerPositive5N2143 outerPositive5N2154

private theorem outerPositive5N2160 : Covered ⟨⟨5,6⟩,⟨(23855/256),(7205/64)⟩,⟨(51/800),(119/1600)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (52675/512) outerPositive5N2161 outerPositive5N2162

private theorem outerPositive5N2163 : Covered ⟨⟨5,6⟩,⟨(23855/256),(7205/64)⟩,⟨(119/1600),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (52675/512) outerPositive5N2164 outerPositive5N2165

private theorem outerPositive5N2159 : Covered ⟨⟨5,6⟩,⟨(23855/256),(7205/64)⟩,⟨(51/800),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (119/1600) outerPositive5N2160 outerPositive5N2163

private theorem outerPositive5N2141 : Covered ⟨⟨5,6⟩,⟨(9445/128),(7205/64)⟩,⟨(51/800),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (23855/256) outerPositive5N2142 outerPositive5N2159

private theorem outerPositive5N2113 : Covered ⟨⟨5,6⟩,⟨(9445/128),(7205/64)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (51/800) outerPositive5N2114 outerPositive5N2141

private theorem outerPositive5N2085 : Covered ⟨⟨5,6⟩,⟨(9445/128),(7205/64)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/400) outerPositive5N2086 outerPositive5N2113

private theorem outerPositive5N7 : Covered ⟨⟨5,6⟩,⟨35,(7205/64)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (9445/128) outerPositive5N8 outerPositive5N2085

private theorem outerPositive5N2171 : Covered ⟨⟨5,6⟩,⟨(7205/64),(19375/128)⟩,⟨0,(17/800)⟩,⟨0,(23/400)⟩⟩ :=
  splitR (17/1600) outerPositive5N2172 outerPositive5N2173

private theorem outerPositive5N2170 : Covered ⟨⟨5,6⟩,⟨(7205/64),(19375/128)⟩,⟨0,(17/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive5N2171 outerPositive5N2174

private theorem outerPositive5N2169 : Covered ⟨⟨5,6⟩,⟨(7205/64),(19375/128)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N2170 outerPositive5N2175

private theorem outerPositive5N2168 : Covered ⟨⟨5,6⟩,⟨(7205/64),(6085/32)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (19375/128) outerPositive5N2169 outerPositive5N2176

private theorem outerPositive5N2180 : Covered ⟨⟨5,6⟩,⟨(7205/64),(33785/256)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (51/1600) outerPositive5N2181 outerPositive5N2182

private theorem outerPositive5N2179 : Covered ⟨⟨5,6⟩,⟨(7205/64),(19375/128)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (33785/256) outerPositive5N2180 outerPositive5N2183

private theorem outerPositive5N2178 : Covered ⟨⟨5,6⟩,⟨(7205/64),(19375/128)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N2179 outerPositive5N2184

private theorem outerPositive5N2177 : Covered ⟨⟨5,6⟩,⟨(7205/64),(6085/32)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (19375/128) outerPositive5N2178 outerPositive5N2185

private theorem outerPositive5N2167 : Covered ⟨⟨5,6⟩,⟨(7205/64),(6085/32)⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/800) outerPositive5N2168 outerPositive5N2177

private theorem outerPositive5N2189 : Covered ⟨⟨5,6⟩,⟨(7205/64),(33785/256)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/320) outerPositive5N2190 outerPositive5N2191

private theorem outerPositive5N2188 : Covered ⟨⟨5,6⟩,⟨(7205/64),(19375/128)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (33785/256) outerPositive5N2189 outerPositive5N2192

private theorem outerPositive5N2194 : Covered ⟨⟨5,6⟩,⟨(7205/64),(33785/256)⟩,⟨(51/800),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (119/1600) outerPositive5N2195 outerPositive5N2196

private theorem outerPositive5N2193 : Covered ⟨⟨5,6⟩,⟨(7205/64),(19375/128)⟩,⟨(51/800),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (33785/256) outerPositive5N2194 outerPositive5N2197

private theorem outerPositive5N2187 : Covered ⟨⟨5,6⟩,⟨(7205/64),(19375/128)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (51/800) outerPositive5N2188 outerPositive5N2193

private theorem outerPositive5N2198 : Covered ⟨⟨5,6⟩,⟨(19375/128),(6085/32)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (51/800) outerPositive5N2199 outerPositive5N2200

private theorem outerPositive5N2186 : Covered ⟨⟨5,6⟩,⟨(7205/64),(6085/32)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (19375/128) outerPositive5N2187 outerPositive5N2198

private theorem outerPositive5N2166 : Covered ⟨⟨5,6⟩,⟨(7205/64),(6085/32)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/400) outerPositive5N2167 outerPositive5N2186

private theorem outerPositive5N6 : Covered ⟨⟨5,6⟩,⟨35,(6085/32)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (7205/64) outerPositive5N7 outerPositive5N2166

private theorem outerPositive5N2204 : Covered ⟨⟨5,6⟩,⟨(6085/32),(17135/64)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/1600) outerPositive5N2205 outerPositive5N2206

private theorem outerPositive5N2203 : Covered ⟨⟨5,6⟩,⟨(6085/32),(5525/16)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (17135/64) outerPositive5N2204 outerPositive5N2207

private theorem outerPositive5N2210 : Covered ⟨⟨5,6⟩,⟨(6085/32),(17135/64)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (29305/128) outerPositive5N2211 outerPositive5N2212

private theorem outerPositive5N2209 : Covered ⟨⟨5,6⟩,⟨(6085/32),(17135/64)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive5N2210 outerPositive5N2213

private theorem outerPositive5N2208 : Covered ⟨⟨5,6⟩,⟨(6085/32),(5525/16)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (17135/64) outerPositive5N2209 outerPositive5N2214

private theorem outerPositive5N2202 : Covered ⟨⟨5,6⟩,⟨(6085/32),(5525/16)⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/800) outerPositive5N2203 outerPositive5N2208

private theorem outerPositive5N2216 : Covered ⟨⟨5,6⟩,⟨(6085/32),(17135/64)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (51/800) outerPositive5N2217 outerPositive5N2218

private theorem outerPositive5N2215 : Covered ⟨⟨5,6⟩,⟨(6085/32),(5525/16)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (17135/64) outerPositive5N2216 outerPositive5N2219

private theorem outerPositive5N2201 : Covered ⟨⟨5,6⟩,⟨(6085/32),(5525/16)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/400) outerPositive5N2202 outerPositive5N2215

private theorem outerPositive5N5 : Covered ⟨⟨5,6⟩,⟨35,(5525/16)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (6085/32) outerPositive5N6 outerPositive5N2201

private theorem outerPositive5N2222 : Covered ⟨⟨5,6⟩,⟨(5525/16),(5245/8)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (16015/32) outerPositive5N2223 outerPositive5N2224

private theorem outerPositive5N2225 : Covered ⟨⟨5,6⟩,⟨(5525/16),(5245/8)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (16015/32) outerPositive5N2226 outerPositive5N2227

private theorem outerPositive5N2221 : Covered ⟨⟨5,6⟩,⟨(5525/16),(5245/8)⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/800) outerPositive5N2222 outerPositive5N2225

private theorem outerPositive5N2228 : Covered ⟨⟨5,6⟩,⟨(5525/16),(5245/8)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (16015/32) outerPositive5N2229 outerPositive5N2230

private theorem outerPositive5N2220 : Covered ⟨⟨5,6⟩,⟨(5525/16),(5245/8)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/400) outerPositive5N2221 outerPositive5N2228

private theorem outerPositive5N4 : Covered ⟨⟨5,6⟩,⟨35,(5245/8)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (5525/16) outerPositive5N5 outerPositive5N2220

private theorem outerPositive5N2233 : Covered ⟨⟨5,6⟩,⟨(5245/8),(5105/4)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/1600) outerPositive5N2234 outerPositive5N2235

private theorem outerPositive5N2232 : Covered ⟨⟨5,6⟩,⟨(5245/8),(5105/4)⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/800) outerPositive5N2233 outerPositive5N2236

private theorem outerPositive5N2231 : Covered ⟨⟨5,6⟩,⟨(5245/8),(5105/4)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/400) outerPositive5N2232 outerPositive5N2237

private theorem outerPositive5N3 : Covered ⟨⟨5,6⟩,⟨35,(5105/4)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (5245/8) outerPositive5N4 outerPositive5N2231

private theorem outerPositive5N2239 : Covered ⟨⟨5,6⟩,⟨(5105/4),(5035/2)⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/800) outerPositive5N2240 outerPositive5N2241

private theorem outerPositive5N2238 : Covered ⟨⟨5,6⟩,⟨(5105/4),(5035/2)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/400) outerPositive5N2239 outerPositive5N2242

private theorem outerPositive5N2 : Covered ⟨⟨5,6⟩,⟨35,(5035/2)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (5105/4) outerPositive5N3 outerPositive5N2238

private theorem outerPositive5N2243 : Covered ⟨⟨5,6⟩,⟨(5035/2),5000⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/400) outerPositive5N2244 outerPositive5N2245

private theorem outerPositive5N1 : Covered ⟨⟨5,6⟩,⟨35,5000⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (5035/2) outerPositive5N2 outerPositive5N2243

theorem radius5Covered : Covered ⟨⟨5,6⟩,⟨35,5000⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ := outerPositive5N1

end Borcea.OuterPositive
