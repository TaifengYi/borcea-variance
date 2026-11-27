import Borcea.EndpointOuterPositiveBank4N1
import Borcea.EndpointOuterPositiveBank4N2
import Borcea.EndpointOuterPositiveBank4N3
import Borcea.EndpointOuterPositiveBank4N4
import Borcea.EndpointOuterPositiveBank4N5

namespace Borcea.OuterPositive

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private theorem outerPositive4N18 : Covered ⟨⟨4,5⟩,⟨(50735/1024),(13925/256)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (106435/2048) outerPositive4N19 outerPositive4N20

private theorem outerPositive4N16 : Covered ⟨⟨4,5⟩,⟨(50735/1024),(13925/256)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/320) outerPositive4N17 outerPositive4N18

private theorem outerPositive4N15 : Covered ⟨⟨4,5⟩,⟨(50735/1024),(13925/256)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (51/800) outerPositive4N16 outerPositive4N21

private theorem outerPositive4N13 : Covered ⟨⟨4,5⟩,⟨(22885/512),(13925/256)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (50735/1024) outerPositive4N14 outerPositive4N15

private theorem outerPositive4N11 : Covered ⟨⟨4,5⟩,⟨(22885/512),(13925/256)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/400) outerPositive4N12 outerPositive4N13

private theorem outerPositive4N9 : Covered ⟨⟨4,5⟩,⟨35,(13925/256)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (22885/512) outerPositive4N10 outerPositive4N11

private theorem outerPositive4N29 : Covered ⟨⟨4,5⟩,⟨(13925/256),(32815/512)⟩,⟨(17/1600),(17/800)⟩,⟨0,(23/400)⟩⟩ :=
  splitW (60665/1024) outerPositive4N30 outerPositive4N31

private theorem outerPositive4N28 : Covered ⟨⟨4,5⟩,⟨(13925/256),(9445/128)⟩,⟨(17/1600),(17/800)⟩,⟨0,(23/400)⟩⟩ :=
  splitW (32815/512) outerPositive4N29 outerPositive4N32

private theorem outerPositive4N27 : Covered ⟨⟨4,5⟩,⟨(13925/256),(9445/128)⟩,⟨(17/1600),(17/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive4N28 outerPositive4N33

private theorem outerPositive4N25 : Covered ⟨⟨4,5⟩,⟨(13925/256),(9445/128)⟩,⟨0,(17/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (17/1600) outerPositive4N26 outerPositive4N27

private theorem outerPositive4N39 : Covered ⟨⟨(9/2),5⟩,⟨(13925/256),(60665/1024)⟩,⟨(17/800),(51/1600)⟩,⟨0,(23/200)⟩⟩ :=
  splitA (19/4) outerPositive4N40 outerPositive4N41

private theorem outerPositive4N37 : Covered ⟨⟨4,5⟩,⟨(13925/256),(60665/1024)⟩,⟨(17/800),(51/1600)⟩,⟨0,(23/200)⟩⟩ :=
  splitA (9/2) outerPositive4N38 outerPositive4N39

private theorem outerPositive4N42 : Covered ⟨⟨4,5⟩,⟨(60665/1024),(32815/512)⟩,⟨(17/800),(51/1600)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (17/640) outerPositive4N43 outerPositive4N44

private theorem outerPositive4N36 : Covered ⟨⟨4,5⟩,⟨(13925/256),(32815/512)⟩,⟨(17/800),(51/1600)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (60665/1024) outerPositive4N37 outerPositive4N42

private theorem outerPositive4N50 : Covered ⟨⟨(9/2),5⟩,⟨(116365/2048),(60665/1024)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitA (19/4) outerPositive4N51 outerPositive4N52

private theorem outerPositive4N48 : Covered ⟨⟨(9/2),5⟩,⟨(13925/256),(60665/1024)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (116365/2048) outerPositive4N49 outerPositive4N50

private theorem outerPositive4N46 : Covered ⟨⟨4,5⟩,⟨(13925/256),(60665/1024)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitA (9/2) outerPositive4N47 outerPositive4N48

private theorem outerPositive4N57 : Covered ⟨⟨(9/2),5⟩,⟨(60665/1024),(32815/512)⟩,⟨(119/3200),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (126295/2048) outerPositive4N58 outerPositive4N59

private theorem outerPositive4N55 : Covered ⟨⟨(9/2),5⟩,⟨(60665/1024),(32815/512)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (119/3200) outerPositive4N56 outerPositive4N57

private theorem outerPositive4N53 : Covered ⟨⟨4,5⟩,⟨(60665/1024),(32815/512)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitA (9/2) outerPositive4N54 outerPositive4N55

private theorem outerPositive4N45 : Covered ⟨⟨4,5⟩,⟨(13925/256),(32815/512)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (60665/1024) outerPositive4N46 outerPositive4N53

private theorem outerPositive4N35 : Covered ⟨⟨4,5⟩,⟨(13925/256),(32815/512)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (51/1600) outerPositive4N36 outerPositive4N45

private theorem outerPositive4N61 : Covered ⟨⟨4,5⟩,⟨(32815/512),(9445/128)⟩,⟨(17/800),(51/1600)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (70595/1024) outerPositive4N62 outerPositive4N63

private theorem outerPositive4N67 : Covered ⟨⟨4,5⟩,⟨(32815/512),(70595/1024)⟩,⟨(119/3200),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (136225/2048) outerPositive4N68 outerPositive4N69

private theorem outerPositive4N65 : Covered ⟨⟨4,5⟩,⟨(32815/512),(70595/1024)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (119/3200) outerPositive4N66 outerPositive4N67

private theorem outerPositive4N70 : Covered ⟨⟨4,5⟩,⟨(70595/1024),(9445/128)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (119/3200) outerPositive4N71 outerPositive4N72

private theorem outerPositive4N64 : Covered ⟨⟨4,5⟩,⟨(32815/512),(9445/128)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (70595/1024) outerPositive4N65 outerPositive4N70

private theorem outerPositive4N60 : Covered ⟨⟨4,5⟩,⟨(32815/512),(9445/128)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (51/1600) outerPositive4N61 outerPositive4N64

private theorem outerPositive4N34 : Covered ⟨⟨4,5⟩,⟨(13925/256),(9445/128)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (32815/512) outerPositive4N35 outerPositive4N60

private theorem outerPositive4N24 : Covered ⟨⟨4,5⟩,⟨(13925/256),(9445/128)⟩,⟨0,(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (17/800) outerPositive4N25 outerPositive4N34

private theorem outerPositive4N23 : Covered ⟨⟨4,5⟩,⟨(13925/256),(9445/128)⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive4N24 outerPositive4N73

private theorem outerPositive4N87 : Covered ⟨⟨(19/4),5⟩,⟨(116365/2048),(60665/1024)⟩,⟨(153/3200),(17/320)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (237695/4096) outerPositive4N88 outerPositive4N89

private theorem outerPositive4N85 : Covered ⟨⟨(19/4),5⟩,⟨(116365/2048),(60665/1024)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (153/3200) outerPositive4N86 outerPositive4N87

private theorem outerPositive4N84 : Covered ⟨⟨(19/4),5⟩,⟨(116365/2048),(60665/1024)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive4N85 outerPositive4N90

private theorem outerPositive4N82 : Covered ⟨⟨(9/2),5⟩,⟨(116365/2048),(60665/1024)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (19/4) outerPositive4N83 outerPositive4N84

private theorem outerPositive4N80 : Covered ⟨⟨(9/2),5⟩,⟨(13925/256),(60665/1024)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (116365/2048) outerPositive4N81 outerPositive4N82

private theorem outerPositive4N78 : Covered ⟨⟨4,5⟩,⟨(13925/256),(60665/1024)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (9/2) outerPositive4N79 outerPositive4N80

private theorem outerPositive4N92 : Covered ⟨⟨4,(9/2)⟩,⟨(60665/1024),(32815/512)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (17/4) outerPositive4N93 outerPositive4N94

private theorem outerPositive4N97 : Covered ⟨⟨(9/2),5⟩,⟨(60665/1024),(126295/2048)⟩,⟨(17/400),(153/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (19/4) outerPositive4N98 outerPositive4N99

private theorem outerPositive4N96 : Covered ⟨⟨(9/2),5⟩,⟨(60665/1024),(32815/512)⟩,⟨(17/400),(153/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (126295/2048) outerPositive4N97 outerPositive4N100

private theorem outerPositive4N104 : Covered ⟨⟨(19/4),5⟩,⟨(60665/1024),(126295/2048)⟩,⟨(153/3200),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (323/6400) outerPositive4N105 outerPositive4N106

private theorem outerPositive4N102 : Covered ⟨⟨(9/2),5⟩,⟨(60665/1024),(126295/2048)⟩,⟨(153/3200),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (19/4) outerPositive4N103 outerPositive4N104

private theorem outerPositive4N107 : Covered ⟨⟨(9/2),5⟩,⟨(126295/2048),(32815/512)⟩,⟨(153/3200),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (323/6400) outerPositive4N108 outerPositive4N109

private theorem outerPositive4N101 : Covered ⟨⟨(9/2),5⟩,⟨(60665/1024),(32815/512)⟩,⟨(153/3200),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (126295/2048) outerPositive4N102 outerPositive4N107

private theorem outerPositive4N95 : Covered ⟨⟨(9/2),5⟩,⟨(60665/1024),(32815/512)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (153/3200) outerPositive4N96 outerPositive4N101

private theorem outerPositive4N91 : Covered ⟨⟨4,5⟩,⟨(60665/1024),(32815/512)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (9/2) outerPositive4N92 outerPositive4N95

private theorem outerPositive4N77 : Covered ⟨⟨4,5⟩,⟨(13925/256),(32815/512)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (60665/1024) outerPositive4N78 outerPositive4N91

private theorem outerPositive4N114 : Covered ⟨⟨(9/2),5⟩,⟨(13925/256),(116365/2048)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (187/3200) outerPositive4N115 outerPositive4N116

private theorem outerPositive4N118 : Covered ⟨⟨(9/2),5⟩,⟨(116365/2048),(60665/1024)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (237695/4096) outerPositive4N119 outerPositive4N120

private theorem outerPositive4N117 : Covered ⟨⟨(9/2),5⟩,⟨(116365/2048),(60665/1024)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (187/3200) outerPositive4N118 outerPositive4N121

private theorem outerPositive4N113 : Covered ⟨⟨(9/2),5⟩,⟨(13925/256),(60665/1024)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (116365/2048) outerPositive4N114 outerPositive4N117

private theorem outerPositive4N111 : Covered ⟨⟨4,5⟩,⟨(13925/256),(60665/1024)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (9/2) outerPositive4N112 outerPositive4N113

private theorem outerPositive4N126 : Covered ⟨⟨(9/2),5⟩,⟨(60665/1024),(126295/2048)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (247625/4096) outerPositive4N127 outerPositive4N128

private theorem outerPositive4N125 : Covered ⟨⟨(9/2),5⟩,⟨(60665/1024),(32815/512)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (126295/2048) outerPositive4N126 outerPositive4N129

private theorem outerPositive4N123 : Covered ⟨⟨4,5⟩,⟨(60665/1024),(32815/512)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (9/2) outerPositive4N124 outerPositive4N125

private theorem outerPositive4N122 : Covered ⟨⟨4,5⟩,⟨(60665/1024),(32815/512)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (187/3200) outerPositive4N123 outerPositive4N130

private theorem outerPositive4N110 : Covered ⟨⟨4,5⟩,⟨(13925/256),(32815/512)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (60665/1024) outerPositive4N111 outerPositive4N122

private theorem outerPositive4N76 : Covered ⟨⟨4,5⟩,⟨(13925/256),(32815/512)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/320) outerPositive4N77 outerPositive4N110

private theorem outerPositive4N134 : Covered ⟨⟨4,5⟩,⟨(32815/512),(70595/1024)⟩,⟨(17/400),(153/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (136225/2048) outerPositive4N135 outerPositive4N136

private theorem outerPositive4N138 : Covered ⟨⟨4,5⟩,⟨(32815/512),(136225/2048)⟩,⟨(153/3200),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (9/2) outerPositive4N139 outerPositive4N140

private theorem outerPositive4N141 : Covered ⟨⟨4,5⟩,⟨(136225/2048),(70595/1024)⟩,⟨(153/3200),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (9/2) outerPositive4N142 outerPositive4N143

private theorem outerPositive4N137 : Covered ⟨⟨4,5⟩,⟨(32815/512),(70595/1024)⟩,⟨(153/3200),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (136225/2048) outerPositive4N138 outerPositive4N141

private theorem outerPositive4N133 : Covered ⟨⟨4,5⟩,⟨(32815/512),(70595/1024)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (153/3200) outerPositive4N134 outerPositive4N137

private theorem outerPositive4N146 : Covered ⟨⟨4,5⟩,⟨(70595/1024),(9445/128)⟩,⟨(153/3200),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (146155/2048) outerPositive4N147 outerPositive4N148

private theorem outerPositive4N144 : Covered ⟨⟨4,5⟩,⟨(70595/1024),(9445/128)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (153/3200) outerPositive4N145 outerPositive4N146

private theorem outerPositive4N132 : Covered ⟨⟨4,5⟩,⟨(32815/512),(9445/128)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (70595/1024) outerPositive4N133 outerPositive4N144

private theorem outerPositive4N153 : Covered ⟨⟨(9/2),5⟩,⟨(32815/512),(70595/1024)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (136225/2048) outerPositive4N154 outerPositive4N155

private theorem outerPositive4N151 : Covered ⟨⟨4,5⟩,⟨(32815/512),(70595/1024)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (9/2) outerPositive4N152 outerPositive4N153

private theorem outerPositive4N150 : Covered ⟨⟨4,5⟩,⟨(32815/512),(70595/1024)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (187/3200) outerPositive4N151 outerPositive4N156

private theorem outerPositive4N160 : Covered ⟨⟨(9/2),5⟩,⟨(70595/1024),(9445/128)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (146155/2048) outerPositive4N161 outerPositive4N162

private theorem outerPositive4N158 : Covered ⟨⟨4,5⟩,⟨(70595/1024),(9445/128)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (9/2) outerPositive4N159 outerPositive4N160

private theorem outerPositive4N157 : Covered ⟨⟨4,5⟩,⟨(70595/1024),(9445/128)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (187/3200) outerPositive4N158 outerPositive4N163

private theorem outerPositive4N149 : Covered ⟨⟨4,5⟩,⟨(32815/512),(9445/128)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (70595/1024) outerPositive4N150 outerPositive4N157

private theorem outerPositive4N131 : Covered ⟨⟨4,5⟩,⟨(32815/512),(9445/128)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/320) outerPositive4N132 outerPositive4N149

private theorem outerPositive4N75 : Covered ⟨⟨4,5⟩,⟨(13925/256),(9445/128)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (32815/512) outerPositive4N76 outerPositive4N131

private theorem outerPositive4N165 : Covered ⟨⟨4,5⟩,⟨(13925/256),(32815/512)⟩,⟨(51/800),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (60665/1024) outerPositive4N166 outerPositive4N167

private theorem outerPositive4N168 : Covered ⟨⟨4,5⟩,⟨(32815/512),(9445/128)⟩,⟨(51/800),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (70595/1024) outerPositive4N169 outerPositive4N170

private theorem outerPositive4N164 : Covered ⟨⟨4,5⟩,⟨(13925/256),(9445/128)⟩,⟨(51/800),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (32815/512) outerPositive4N165 outerPositive4N168

private theorem outerPositive4N74 : Covered ⟨⟨4,5⟩,⟨(13925/256),(9445/128)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (51/800) outerPositive4N75 outerPositive4N164

private theorem outerPositive4N22 : Covered ⟨⟨4,5⟩,⟨(13925/256),(9445/128)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/400) outerPositive4N23 outerPositive4N74

private theorem outerPositive4N8 : Covered ⟨⟨4,5⟩,⟨35,(9445/128)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (13925/256) outerPositive4N9 outerPositive4N22

private theorem outerPositive4N178 : Covered ⟨⟨4,5⟩,⟨(9445/128),(23855/256)⟩,⟨(17/1600),(17/800)⟩,⟨0,(23/400)⟩⟩ :=
  splitW (42745/512) outerPositive4N179 outerPositive4N180

private theorem outerPositive4N176 : Covered ⟨⟨4,5⟩,⟨(9445/128),(23855/256)⟩,⟨0,(17/800)⟩,⟨0,(23/400)⟩⟩ :=
  splitR (17/1600) outerPositive4N177 outerPositive4N178

private theorem outerPositive4N181 : Covered ⟨⟨4,5⟩,⟨(23855/256),(7205/64)⟩,⟨0,(17/800)⟩,⟨0,(23/400)⟩⟩ :=
  splitR (17/1600) outerPositive4N182 outerPositive4N183

private theorem outerPositive4N175 : Covered ⟨⟨4,5⟩,⟨(9445/128),(7205/64)⟩,⟨0,(17/800)⟩,⟨0,(23/400)⟩⟩ :=
  splitW (23855/256) outerPositive4N176 outerPositive4N181

private theorem outerPositive4N174 : Covered ⟨⟨4,5⟩,⟨(9445/128),(7205/64)⟩,⟨0,(17/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive4N175 outerPositive4N184

private theorem outerPositive4N173 : Covered ⟨⟨4,5⟩,⟨(9445/128),(7205/64)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive4N174 outerPositive4N185

private theorem outerPositive4N191 : Covered ⟨⟨4,5⟩,⟨(9445/128),(42745/512)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (80525/1024) outerPositive4N192 outerPositive4N193

private theorem outerPositive4N189 : Covered ⟨⟨4,5⟩,⟨(9445/128),(42745/512)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (51/1600) outerPositive4N190 outerPositive4N191

private theorem outerPositive4N194 : Covered ⟨⟨4,5⟩,⟨(42745/512),(23855/256)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (51/1600) outerPositive4N195 outerPositive4N196

private theorem outerPositive4N188 : Covered ⟨⟨4,5⟩,⟨(9445/128),(23855/256)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (42745/512) outerPositive4N189 outerPositive4N194

private theorem outerPositive4N187 : Covered ⟨⟨4,5⟩,⟨(9445/128),(23855/256)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive4N188 outerPositive4N197

private theorem outerPositive4N201 : Covered ⟨⟨4,5⟩,⟨(23855/256),(7205/64)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (52675/512) outerPositive4N202 outerPositive4N203

private theorem outerPositive4N199 : Covered ⟨⟨4,5⟩,⟨(23855/256),(7205/64)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (51/1600) outerPositive4N200 outerPositive4N201

private theorem outerPositive4N198 : Covered ⟨⟨4,5⟩,⟨(23855/256),(7205/64)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive4N199 outerPositive4N204

private theorem outerPositive4N186 : Covered ⟨⟨4,5⟩,⟨(9445/128),(7205/64)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (23855/256) outerPositive4N187 outerPositive4N198

private theorem outerPositive4N172 : Covered ⟨⟨4,5⟩,⟨(9445/128),(7205/64)⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/800) outerPositive4N173 outerPositive4N186

private theorem outerPositive4N210 : Covered ⟨⟨4,5⟩,⟨(9445/128),(80525/1024)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (153/3200) outerPositive4N211 outerPositive4N212

private theorem outerPositive4N213 : Covered ⟨⟨4,5⟩,⟨(80525/1024),(42745/512)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (153/3200) outerPositive4N214 outerPositive4N215

private theorem outerPositive4N209 : Covered ⟨⟨4,5⟩,⟨(9445/128),(42745/512)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (80525/1024) outerPositive4N210 outerPositive4N213

private theorem outerPositive4N218 : Covered ⟨⟨4,5⟩,⟨(9445/128),(80525/1024)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitA (9/2) outerPositive4N219 outerPositive4N220

private theorem outerPositive4N217 : Covered ⟨⟨4,5⟩,⟨(9445/128),(42745/512)⟩,⟨(17/320),(187/3200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (80525/1024) outerPositive4N218 outerPositive4N221

private theorem outerPositive4N222 : Covered ⟨⟨4,5⟩,⟨(9445/128),(42745/512)⟩,⟨(187/3200),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (80525/1024) outerPositive4N223 outerPositive4N224

private theorem outerPositive4N216 : Covered ⟨⟨4,5⟩,⟨(9445/128),(42745/512)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (187/3200) outerPositive4N217 outerPositive4N222

private theorem outerPositive4N208 : Covered ⟨⟨4,5⟩,⟨(9445/128),(42745/512)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/320) outerPositive4N209 outerPositive4N216

private theorem outerPositive4N226 : Covered ⟨⟨4,5⟩,⟨(42745/512),(23855/256)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (90455/1024) outerPositive4N227 outerPositive4N228

private theorem outerPositive4N229 : Covered ⟨⟨4,5⟩,⟨(42745/512),(23855/256)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (187/3200) outerPositive4N230 outerPositive4N231

private theorem outerPositive4N225 : Covered ⟨⟨4,5⟩,⟨(42745/512),(23855/256)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/320) outerPositive4N226 outerPositive4N229

private theorem outerPositive4N207 : Covered ⟨⟨4,5⟩,⟨(9445/128),(23855/256)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (42745/512) outerPositive4N208 outerPositive4N225

private theorem outerPositive4N233 : Covered ⟨⟨4,5⟩,⟨(23855/256),(7205/64)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (52675/512) outerPositive4N234 outerPositive4N235

private theorem outerPositive4N236 : Covered ⟨⟨4,5⟩,⟨(23855/256),(7205/64)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (52675/512) outerPositive4N237 outerPositive4N238

private theorem outerPositive4N232 : Covered ⟨⟨4,5⟩,⟨(23855/256),(7205/64)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/320) outerPositive4N233 outerPositive4N236

private theorem outerPositive4N206 : Covered ⟨⟨4,5⟩,⟨(9445/128),(7205/64)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (23855/256) outerPositive4N207 outerPositive4N232

private theorem outerPositive4N240 : Covered ⟨⟨4,5⟩,⟨(9445/128),(23855/256)⟩,⟨(51/800),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (42745/512) outerPositive4N241 outerPositive4N242

private theorem outerPositive4N243 : Covered ⟨⟨4,5⟩,⟨(23855/256),(7205/64)⟩,⟨(51/800),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (52675/512) outerPositive4N244 outerPositive4N245

private theorem outerPositive4N239 : Covered ⟨⟨4,5⟩,⟨(9445/128),(7205/64)⟩,⟨(51/800),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (23855/256) outerPositive4N240 outerPositive4N243

private theorem outerPositive4N205 : Covered ⟨⟨4,5⟩,⟨(9445/128),(7205/64)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (51/800) outerPositive4N206 outerPositive4N239

private theorem outerPositive4N171 : Covered ⟨⟨4,5⟩,⟨(9445/128),(7205/64)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/400) outerPositive4N172 outerPositive4N205

private theorem outerPositive4N7 : Covered ⟨⟨4,5⟩,⟨35,(7205/64)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (9445/128) outerPositive4N8 outerPositive4N171

private theorem outerPositive4N251 : Covered ⟨⟨4,5⟩,⟨(7205/64),(19375/128)⟩,⟨0,(17/800)⟩,⟨0,(23/400)⟩⟩ :=
  splitR (17/1600) outerPositive4N252 outerPositive4N253

private theorem outerPositive4N250 : Covered ⟨⟨4,5⟩,⟨(7205/64),(19375/128)⟩,⟨0,(17/800)⟩,⟨0,(23/200)⟩⟩ :=
  splitJ (23/400) outerPositive4N251 outerPositive4N254

private theorem outerPositive4N249 : Covered ⟨⟨4,5⟩,⟨(7205/64),(19375/128)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive4N250 outerPositive4N255

private theorem outerPositive4N248 : Covered ⟨⟨4,5⟩,⟨(7205/64),(6085/32)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (19375/128) outerPositive4N249 outerPositive4N256

private theorem outerPositive4N260 : Covered ⟨⟨4,5⟩,⟨(7205/64),(33785/256)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (51/1600) outerPositive4N261 outerPositive4N262

private theorem outerPositive4N259 : Covered ⟨⟨4,5⟩,⟨(7205/64),(19375/128)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (33785/256) outerPositive4N260 outerPositive4N263

private theorem outerPositive4N258 : Covered ⟨⟨4,5⟩,⟨(7205/64),(19375/128)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive4N259 outerPositive4N264

private theorem outerPositive4N266 : Covered ⟨⟨4,5⟩,⟨(19375/128),(6085/32)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitR (51/1600) outerPositive4N267 outerPositive4N268

private theorem outerPositive4N265 : Covered ⟨⟨4,5⟩,⟨(19375/128),(6085/32)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive4N266 outerPositive4N269

private theorem outerPositive4N257 : Covered ⟨⟨4,5⟩,⟨(7205/64),(6085/32)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (19375/128) outerPositive4N258 outerPositive4N265

private theorem outerPositive4N247 : Covered ⟨⟨4,5⟩,⟨(7205/64),(6085/32)⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/800) outerPositive4N248 outerPositive4N257

private theorem outerPositive4N273 : Covered ⟨⟨4,5⟩,⟨(7205/64),(33785/256)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/320) outerPositive4N274 outerPositive4N275

private theorem outerPositive4N272 : Covered ⟨⟨4,5⟩,⟨(7205/64),(19375/128)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (33785/256) outerPositive4N273 outerPositive4N276

private theorem outerPositive4N277 : Covered ⟨⟨4,5⟩,⟨(7205/64),(19375/128)⟩,⟨(51/800),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (33785/256) outerPositive4N278 outerPositive4N279

private theorem outerPositive4N271 : Covered ⟨⟨4,5⟩,⟨(7205/64),(19375/128)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (51/800) outerPositive4N272 outerPositive4N277

private theorem outerPositive4N280 : Covered ⟨⟨4,5⟩,⟨(19375/128),(6085/32)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (51/800) outerPositive4N281 outerPositive4N282

private theorem outerPositive4N270 : Covered ⟨⟨4,5⟩,⟨(7205/64),(6085/32)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (19375/128) outerPositive4N271 outerPositive4N280

private theorem outerPositive4N246 : Covered ⟨⟨4,5⟩,⟨(7205/64),(6085/32)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/400) outerPositive4N247 outerPositive4N270

private theorem outerPositive4N6 : Covered ⟨⟨4,5⟩,⟨35,(6085/32)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (7205/64) outerPositive4N7 outerPositive4N246

private theorem outerPositive4N286 : Covered ⟨⟨4,5⟩,⟨(6085/32),(17135/64)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/1600) outerPositive4N287 outerPositive4N288

private theorem outerPositive4N285 : Covered ⟨⟨4,5⟩,⟨(6085/32),(5525/16)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (17135/64) outerPositive4N286 outerPositive4N289

private theorem outerPositive4N292 : Covered ⟨⟨4,5⟩,⟨(6085/32),(17135/64)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  splitW (29305/128) outerPositive4N293 outerPositive4N294

private theorem outerPositive4N291 : Covered ⟨⟨4,5⟩,⟨(6085/32),(17135/64)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitJ (23/200) outerPositive4N292 outerPositive4N295

private theorem outerPositive4N290 : Covered ⟨⟨4,5⟩,⟨(6085/32),(5525/16)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (17135/64) outerPositive4N291 outerPositive4N296

private theorem outerPositive4N284 : Covered ⟨⟨4,5⟩,⟨(6085/32),(5525/16)⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/800) outerPositive4N285 outerPositive4N290

private theorem outerPositive4N298 : Covered ⟨⟨4,5⟩,⟨(6085/32),(17135/64)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (51/800) outerPositive4N299 outerPositive4N300

private theorem outerPositive4N297 : Covered ⟨⟨4,5⟩,⟨(6085/32),(5525/16)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (17135/64) outerPositive4N298 outerPositive4N301

private theorem outerPositive4N283 : Covered ⟨⟨4,5⟩,⟨(6085/32),(5525/16)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/400) outerPositive4N284 outerPositive4N297

private theorem outerPositive4N5 : Covered ⟨⟨4,5⟩,⟨35,(5525/16)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (6085/32) outerPositive4N6 outerPositive4N283

private theorem outerPositive4N305 : Covered ⟨⟨4,5⟩,⟨(5525/16),(16015/32)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/1600) outerPositive4N306 outerPositive4N307

private theorem outerPositive4N304 : Covered ⟨⟨4,5⟩,⟨(5525/16),(5245/8)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (16015/32) outerPositive4N305 outerPositive4N308

private theorem outerPositive4N309 : Covered ⟨⟨4,5⟩,⟨(5525/16),(5245/8)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (16015/32) outerPositive4N310 outerPositive4N311

private theorem outerPositive4N303 : Covered ⟨⟨4,5⟩,⟨(5525/16),(5245/8)⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/800) outerPositive4N304 outerPositive4N309

private theorem outerPositive4N312 : Covered ⟨⟨4,5⟩,⟨(5525/16),(5245/8)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (16015/32) outerPositive4N313 outerPositive4N314

private theorem outerPositive4N302 : Covered ⟨⟨4,5⟩,⟨(5525/16),(5245/8)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/400) outerPositive4N303 outerPositive4N312

private theorem outerPositive4N4 : Covered ⟨⟨4,5⟩,⟨35,(5245/8)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (5525/16) outerPositive4N5 outerPositive4N302

private theorem outerPositive4N317 : Covered ⟨⟨4,5⟩,⟨(5245/8),(5105/4)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/1600) outerPositive4N318 outerPositive4N319

private theorem outerPositive4N316 : Covered ⟨⟨4,5⟩,⟨(5245/8),(5105/4)⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/800) outerPositive4N317 outerPositive4N320

private theorem outerPositive4N315 : Covered ⟨⟨4,5⟩,⟨(5245/8),(5105/4)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/400) outerPositive4N316 outerPositive4N321

private theorem outerPositive4N3 : Covered ⟨⟨4,5⟩,⟨35,(5105/4)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (5245/8) outerPositive4N4 outerPositive4N315

private theorem outerPositive4N323 : Covered ⟨⟨4,5⟩,⟨(5105/4),(5035/2)⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/800) outerPositive4N324 outerPositive4N325

private theorem outerPositive4N322 : Covered ⟨⟨4,5⟩,⟨(5105/4),(5035/2)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/400) outerPositive4N323 outerPositive4N326

private theorem outerPositive4N2 : Covered ⟨⟨4,5⟩,⟨35,(5035/2)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (5105/4) outerPositive4N3 outerPositive4N322

private theorem outerPositive4N328 : Covered ⟨⟨4,5⟩,⟨(5035/2),5000⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/800) outerPositive4N329 outerPositive4N330

private theorem outerPositive4N327 : Covered ⟨⟨4,5⟩,⟨(5035/2),5000⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitR (17/400) outerPositive4N328 outerPositive4N331

private theorem outerPositive4N1 : Covered ⟨⟨4,5⟩,⟨35,5000⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  splitW (5035/2) outerPositive4N2 outerPositive4N327

theorem radius4Covered : Covered ⟨⟨4,5⟩,⟨35,5000⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ := outerPositive4N1

end Borcea.OuterPositive
