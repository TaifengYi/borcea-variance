import Borcea.SmallSeven.Tables
import Borcea.SmallSupportChecks
import Borcea.LowDegreeRule17
import Borcea.CriticalRayDegreeSeven
import Borcea.Degree7Ordinary.Table

namespace Borcea.LowDegreeCover.SmallSeven

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree73 : Tree := lowDegreeTree%
  "4194308 4194308 4194308 a r 4194308 s 4198404 4198404 4198404 a r 4198404 s m 4194308 a 4194308 4194308 a 406199075413033401085591694 r 4194308 s 4206596 4206596 a 406199075413033401085604110 r 4206596 s m 4194308 a 367513449185365267494994062 367513449194372466686820494 a r 4194308 s 4198404 4198404 a 406199259880474138223055118 4198404 a r 4198404 s 4210692 4210692 a 425541888526867468887539982 4210692 s 22517999495839751 425541888526867468992413838 r 4227076 s"
  "m 4210692 a r 4210692 s m 4198404 a 406199075413033401089790094 4198404 s 406199075413033401131745806 406199075413033401131745422 r 4210692 s m 367513449194372466695213326 406199075422040600378097934 4210692 s m a r 4198404 s m 4194308 a r"
theorem tile73 : SmallCovered 6 ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(7/8),1⟩,⟨0,(1/2)⟩⟩ :=
  SmallCovered.of_checks (by decide) (by decide) tables Degree7Ordinary.table CriticalRayCertificate.DegreeSeven.lookup (rule17 6) (rule17_sound (by decide)) tree73 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallSeven
