import Borcea.EndpointInnerLowBank.EarlySmallGroup00
import Borcea.EndpointInnerLowBank.EarlySmallGroup01
import Borcea.EndpointInnerLowBank.EarlySmallGroup02
import Borcea.EndpointInnerLowBank.EarlySmallGroup03

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


theorem EarlySmallC006 : MassCovered ⟨⟨0.14,0.16⟩,⟨475.5,650.5⟩,⟨(1/6),0.458333⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .det 0.515 EarlySmallC007 EarlySmallC008




theorem EarlySmallC005 : MassCovered ⟨⟨0.14,0.16⟩,⟨475.5,650.5⟩,⟨(1/6),0.75⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .ratio 0.458333 EarlySmallC006 EarlySmallC009




theorem EarlySmallC003 : MassCovered ⟨⟨0.14,0.16⟩,⟨300,650.5⟩,⟨(1/6),0.75⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .degree 475.5 EarlySmallC004 EarlySmallC005




theorem EarlySmallC013 : MassCovered ⟨⟨0.14,0.16⟩,⟨650.5,826⟩,⟨(1/6),0.3125⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .det 0.515 EarlySmallC014 EarlySmallC015




theorem EarlySmallC016 : MassCovered ⟨⟨0.14,0.16⟩,⟨826,1001⟩,⟨(1/6),0.3125⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .radius 0.15 EarlySmallC017 EarlySmallC018




theorem EarlySmallC012 : MassCovered ⟨⟨0.14,0.16⟩,⟨650.5,1001⟩,⟨(1/6),0.3125⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .degree 826 EarlySmallC013 EarlySmallC016




theorem EarlySmallC011 : MassCovered ⟨⟨0.14,0.16⟩,⟨650.5,1001⟩,⟨(1/6),0.458333⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .ratio 0.3125 EarlySmallC012 EarlySmallC019




theorem EarlySmallC010 : MassCovered ⟨⟨0.14,0.16⟩,⟨650.5,1001⟩,⟨(1/6),0.75⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .ratio 0.458333 EarlySmallC011 EarlySmallC020




theorem EarlySmallC002 : MassCovered ⟨⟨0.14,0.16⟩,⟨300,1001⟩,⟨(1/6),0.75⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .degree 650.5 EarlySmallC003 EarlySmallC010




theorem EarlySmallC000 : MassCovered ⟨⟨0.14,0.16⟩,⟨300,1001⟩,⟨(1/6),0.75⟩,⟨0,1⟩⟩ := MassCovered.split _ .det 0.03 EarlySmallC001 EarlySmallC002


end Borcea.InnerRadial
