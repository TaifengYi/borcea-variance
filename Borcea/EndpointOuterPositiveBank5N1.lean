import Borcea.EndpointOuterPositiveData

namespace Borcea.OuterPositive

set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem outerPositive5N11 : Covered ⟨⟨5,6⟩,⟨35,(22885/512)⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive5N15 : Covered ⟨⟨5,6⟩,⟨(22885/512),(13925/256)⟩,⟨0,(17/1600)⟩,⟨0,(23/200)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive5N17 : Covered ⟨⟨5,6⟩,⟨(22885/512),(13925/256)⟩,⟨(17/1600),(51/3200)⟩,⟨0,(23/200)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive5N20 : Covered ⟨⟨5,6⟩,⟨(22885/512),(50735/1024)⟩,⟨(51/3200),(17/800)⟩,⟨0,(23/400)⟩⟩ :=
  single _ ⟨(37/100),(70389/10000),(2281/200)⟩ (by decide +kernel)

theorem outerPositive5N21 : Covered ⟨⟨5,6⟩,⟨(50735/1024),(13925/256)⟩,⟨(51/3200),(17/800)⟩,⟨0,(23/400)⟩⟩ :=
  single _ ⟨(9/25),(73753/10000),(125211/10000)⟩ (by decide +kernel)

theorem outerPositive5N22 : Covered ⟨⟨5,6⟩,⟨(22885/512),(13925/256)⟩,⟨(51/3200),(17/800)⟩,⟨(23/400),(23/200)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive5N25 : Covered ⟨⟨5,(11/2)⟩,⟨(22885/512),(50735/1024)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive5N28 : Covered ⟨⟨(11/2),6⟩,⟨(22885/512),(96505/2048)⟩,⟨(17/800),(51/1600)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(39/100),(34323/5000),(63923/5000)⟩ (by decide +kernel)

theorem outerPositive5N30 : Covered ⟨⟨(11/2),6⟩,⟨(96505/2048),(50735/1024)⟩,⟨(17/800),(17/640)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(37/100),(70389/10000),(61073/5000)⟩ (by decide +kernel)

theorem outerPositive5N31 : Covered ⟨⟨(11/2),6⟩,⟨(96505/2048),(50735/1024)⟩,⟨(17/640),(51/1600)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(37/100),(70389/10000),(16803/1250)⟩ (by decide +kernel)

theorem outerPositive5N33 : Covered ⟨⟨(11/2),6⟩,⟨(22885/512),(96505/2048)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(2/5),(34323/5000),(9311/625)⟩ (by decide +kernel)

theorem outerPositive5N36 : Covered ⟨⟨(11/2),6⟩,⟨(96505/2048),(197975/4096)⟩,⟨(51/1600),(119/3200)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(19/50),(69523/10000),(35573/2500)⟩ (by decide +kernel)

theorem outerPositive5N37 : Covered ⟨⟨(11/2),6⟩,⟨(197975/4096),(50735/1024)⟩,⟨(51/1600),(119/3200)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(37/100),(70389/10000),(145861/10000)⟩ (by decide +kernel)

theorem outerPositive5N39 : Covered ⟨⟨(11/2),6⟩,⟨(96505/2048),(197975/4096)⟩,⟨(119/3200),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(39/100),(69523/10000),(152809/10000)⟩ (by decide +kernel)

theorem outerPositive5N41 : Covered ⟨⟨(11/2),(23/4)⟩,⟨(197975/4096),(50735/1024)⟩,⟨(119/3200),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(39/100),(70389/10000),(153321/10000)⟩ (by decide +kernel)

theorem outerPositive5N43 : Covered ⟨⟨(23/4),6⟩,⟨(197975/4096),(50735/1024)⟩,⟨(119/3200),(51/1280)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(19/50),(70389/10000),(73999/5000)⟩ (by decide +kernel)

theorem outerPositive5N44 : Covered ⟨⟨(23/4),6⟩,⟨(197975/4096),(50735/1024)⟩,⟨(51/1280),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(19/50),(70389/10000),(76599/5000)⟩ (by decide +kernel)

theorem outerPositive5N47 : Covered ⟨⟨5,6⟩,⟨(50735/1024),(13925/256)⟩,⟨(17/800),(17/640)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(9/25),(73753/10000),(35161/2500)⟩ (by decide +kernel)

theorem outerPositive5N49 : Covered ⟨⟨5,6⟩,⟨(50735/1024),(106435/2048)⟩,⟨(17/640),(51/1600)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(9/25),(72091/10000),(147883/10000)⟩ (by decide +kernel)

theorem outerPositive5N50 : Covered ⟨⟨5,6⟩,⟨(106435/2048),(13925/256)⟩,⟨(17/640),(51/1600)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(9/25),(73753/10000),(77391/5000)⟩ (by decide +kernel)

theorem outerPositive5N53 : Covered ⟨⟨5,(11/2)⟩,⟨(50735/1024),(106435/2048)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(39/100),(72091/10000),(164939/10000)⟩ (by decide +kernel)

theorem outerPositive5N56 : Covered ⟨⟨(11/2),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(51/1600),(119/3200)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(37/100),(14249/2000),(149429/10000)⟩ (by decide +kernel)

theorem outerPositive5N57 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(51/1600),(119/3200)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(37/100),(72091/10000),(76499/5000)⟩ (by decide +kernel)

theorem outerPositive5N59 : Covered ⟨⟨(11/2),6⟩,⟨(50735/1024),(106435/2048)⟩,⟨(119/3200),(17/400)⟩,⟨0,(23/400)⟩⟩ :=
  single _ ⟨(19/50),(72091/10000),(82153/5000)⟩ (by decide +kernel)

theorem outerPositive5N62 : Covered ⟨⟨(11/2),(23/4)⟩,⟨(50735/1024),(207905/4096)⟩,⟨(119/3200),(17/400)⟩,⟨(23/400),(23/200)⟩⟩ :=
  single _ ⟨(19/50),(14249/2000),(76879/5000)⟩ (by decide +kernel)

theorem outerPositive5N63 : Covered ⟨⟨(23/4),6⟩,⟨(50735/1024),(207905/4096)⟩,⟨(119/3200),(17/400)⟩,⟨(23/400),(23/200)⟩⟩ :=
  single _ ⟨(37/100),(14249/2000),(38399/2500)⟩ (by decide +kernel)

theorem outerPositive5N64 : Covered ⟨⟨(11/2),6⟩,⟨(207905/4096),(106435/2048)⟩,⟨(119/3200),(17/400)⟩,⟨(23/400),(23/200)⟩⟩ :=
  single _ ⟨(37/100),(72091/10000),(32197/2000)⟩ (by decide +kernel)

theorem outerPositive5N67 : Covered ⟨⟨5,6⟩,⟨(106435/2048),(13925/256)⟩,⟨(51/1600),(221/6400)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(9/25),(73753/10000),(10092/625)⟩ (by decide +kernel)

theorem outerPositive5N68 : Covered ⟨⟨5,6⟩,⟨(106435/2048),(13925/256)⟩,⟨(221/6400),(119/3200)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(37/100),(73753/10000),(167951/10000)⟩ (by decide +kernel)

theorem outerPositive5N70 : Covered ⟨⟨5,6⟩,⟨(106435/2048),(13925/256)⟩,⟨(119/3200),(17/400)⟩,⟨0,(23/400)⟩⟩ :=
  single _ ⟨(19/50),(73753/10000),(45091/2500)⟩ (by decide +kernel)

theorem outerPositive5N73 : Covered ⟨⟨5,(11/2)⟩,⟨(106435/2048),(217835/4096)⟩,⟨(119/3200),(17/400)⟩,⟨(23/400),(23/200)⟩⟩ :=
  single _ ⟨(19/50),(72927/10000),(82739/5000)⟩ (by decide +kernel)

theorem outerPositive5N74 : Covered ⟨⟨(11/2),6⟩,⟨(106435/2048),(217835/4096)⟩,⟨(119/3200),(17/400)⟩,⟨(23/400),(23/200)⟩⟩ :=
  single _ ⟨(37/100),(72927/10000),(8237/500)⟩ (by decide +kernel)

theorem outerPositive5N76 : Covered ⟨⟨5,6⟩,⟨(217835/4096),(13925/256)⟩,⟨(119/3200),(51/1280)⟩,⟨(23/400),(23/200)⟩⟩ :=
  single _ ⟨(37/100),(73753/10000),(171101/10000)⟩ (by decide +kernel)

theorem outerPositive5N77 : Covered ⟨⟨5,6⟩,⟨(217835/4096),(13925/256)⟩,⟨(51/1280),(17/400)⟩,⟨(23/400),(23/200)⟩⟩ :=
  single _ ⟨(37/100),(73753/10000),(22141/1250)⟩ (by decide +kernel)

theorem outerPositive5N78 : Covered ⟨⟨5,6⟩,⟨(22885/512),(13925/256)⟩,⟨0,(17/400)⟩,⟨(23/200),(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

end Borcea.OuterPositive
