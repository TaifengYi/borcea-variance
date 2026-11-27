import Borcea.EndpointOuterPositiveData

namespace Borcea.OuterPositive

set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem outerPositive4N10 : Covered ⟨⟨4,5⟩,⟨35,(22885/512)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive4N12 : Covered ⟨⟨4,5⟩,⟨(22885/512),(13925/256)⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive4N14 : Covered ⟨⟨4,5⟩,⟨(22885/512),(50735/1024)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive4N17 : Covered ⟨⟨4,5⟩,⟨(50735/1024),(13925/256)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive4N19 : Covered ⟨⟨4,5⟩,⟨(50735/1024),(106435/2048)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive4N20 : Covered ⟨⟨4,5⟩,⟨(106435/2048),(13925/256)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  single _ ⟨(21/50),(73753/10000),(114637/5000)⟩ (by decide +kernel)

theorem outerPositive4N21 : Covered ⟨⟨4,5⟩,⟨(50735/1024),(13925/256)⟩,⟨(51/800),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive4N26 : Covered ⟨⟨4,5⟩,⟨(13925/256),(9445/128)⟩,⟨0,(17/1600)⟩,⟨0,(23/200)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive4N30 : Covered ⟨⟨4,5⟩,⟨(13925/256),(60665/1024)⟩,⟨(17/1600),(17/800)⟩,⟨0,(23/400)⟩⟩ :=
  single _ ⟨(7/20),(7697/1000),(8696/625)⟩ (by decide +kernel)

theorem outerPositive4N31 : Covered ⟨⟨4,5⟩,⟨(60665/1024),(32815/512)⟩,⟨(17/1600),(17/800)⟩,⟨0,(23/400)⟩⟩ :=
  single _ ⟨(17/50),(40029/5000),(37631/2500)⟩ (by decide +kernel)

theorem outerPositive4N32 : Covered ⟨⟨4,5⟩,⟨(32815/512),(9445/128)⟩,⟨(17/1600),(17/800)⟩,⟨0,(23/400)⟩⟩ :=
  single _ ⟨(33/100),(85901/10000),(86649/5000)⟩ (by decide +kernel)

theorem outerPositive4N33 : Covered ⟨⟨4,5⟩,⟨(13925/256),(9445/128)⟩,⟨(17/1600),(17/800)⟩,⟨(23/400),(23/200)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive4N38 : Covered ⟨⟨4,(9/2)⟩,⟨(13925/256),(60665/1024)⟩,⟨(17/800),(51/1600)⟩,⟨0,(23/200)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive4N40 : Covered ⟨⟨(9/2),(19/4)⟩,⟨(13925/256),(60665/1024)⟩,⟨(17/800),(51/1600)⟩,⟨0,(23/200)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive4N41 : Covered ⟨⟨(19/4),5⟩,⟨(13925/256),(60665/1024)⟩,⟨(17/800),(51/1600)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(9/25),(7697/1000),(157809/10000)⟩ (by decide +kernel)

theorem outerPositive4N43 : Covered ⟨⟨4,5⟩,⟨(60665/1024),(32815/512)⟩,⟨(17/800),(17/640)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(17/50),(40029/5000),(21133/1250)⟩ (by decide +kernel)

theorem outerPositive4N44 : Covered ⟨⟨4,5⟩,⟨(60665/1024),(32815/512)⟩,⟨(17/640),(51/1600)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(7/20),(40029/5000),(186043/10000)⟩ (by decide +kernel)

theorem outerPositive4N47 : Covered ⟨⟨4,(9/2)⟩,⟨(13925/256),(60665/1024)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive4N49 : Covered ⟨⟨(9/2),5⟩,⟨(13925/256),(116365/2048)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(19/50),(75379/10000),(181171/10000)⟩ (by decide +kernel)

theorem outerPositive4N51 : Covered ⟨⟨(9/2),(19/4)⟩,⟨(116365/2048),(60665/1024)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(39/100),(7697/1000),(2301/125)⟩ (by decide +kernel)

theorem outerPositive4N52 : Covered ⟨⟨(19/4),5⟩,⟨(116365/2048),(60665/1024)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(9/25),(7697/1000),(183863/10000)⟩ (by decide +kernel)

theorem outerPositive4N54 : Covered ⟨⟨4,(9/2)⟩,⟨(60665/1024),(32815/512)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(37/100),(40029/5000),(25693/1250)⟩ (by decide +kernel)

theorem outerPositive4N56 : Covered ⟨⟨(9/2),5⟩,⟨(60665/1024),(32815/512)⟩,⟨(51/1600),(119/3200)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(7/20),(40029/5000),(23789/1250)⟩ (by decide +kernel)

theorem outerPositive4N58 : Covered ⟨⟨(9/2),5⟩,⟨(60665/1024),(126295/2048)⟩,⟨(119/3200),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(9/25),(78529/10000),(196631/10000)⟩ (by decide +kernel)

theorem outerPositive4N59 : Covered ⟨⟨(9/2),5⟩,⟨(126295/2048),(32815/512)⟩,⟨(119/3200),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(7/20),(40029/5000),(204361/10000)⟩ (by decide +kernel)

theorem outerPositive4N62 : Covered ⟨⟨4,5⟩,⟨(32815/512),(70595/1024)⟩,⟨(17/800),(51/1600)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(17/50),(83031/10000),(200117/10000)⟩ (by decide +kernel)

theorem outerPositive4N63 : Covered ⟨⟨4,5⟩,⟨(70595/1024),(9445/128)⟩,⟨(17/800),(51/1600)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(33/100),(85901/10000),(13387/625)⟩ (by decide +kernel)

theorem outerPositive4N66 : Covered ⟨⟨4,5⟩,⟨(32815/512),(70595/1024)⟩,⟨(51/1600),(119/3200)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(17/50),(83031/10000),(217127/10000)⟩ (by decide +kernel)

theorem outerPositive4N68 : Covered ⟨⟨4,5⟩,⟨(32815/512),(136225/2048)⟩,⟨(119/3200),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(7/20),(40779/5000),(224957/10000)⟩ (by decide +kernel)

theorem outerPositive4N69 : Covered ⟨⟨4,5⟩,⟨(136225/2048),(70595/1024)⟩,⟨(119/3200),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(7/20),(83031/10000),(58289/2500)⟩ (by decide +kernel)

theorem outerPositive4N71 : Covered ⟨⟨4,5⟩,⟨(70595/1024),(9445/128)⟩,⟨(51/1600),(119/3200)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(17/50),(85901/10000),(232397/10000)⟩ (by decide +kernel)

theorem outerPositive4N72 : Covered ⟨⟨4,5⟩,⟨(70595/1024),(9445/128)⟩,⟨(119/3200),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(17/50),(85901/10000),(124777/5000)⟩ (by decide +kernel)

theorem outerPositive4N73 : Covered ⟨⟨4,5⟩,⟨(13925/256),(9445/128)⟩,⟨0,(17/400)⟩,⟨(23/200),(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive4N79 : Covered ⟨⟨4,(9/2)⟩,⟨(13925/256),(60665/1024)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive4N81 : Covered ⟨⟨(9/2),5⟩,⟨(13925/256),(116365/2048)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  single _ ⟨(39/100),(75379/10000),(204347/10000)⟩ (by decide +kernel)

end Borcea.OuterPositive
