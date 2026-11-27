import Borcea.EndpointInnerLowBank.FifthMassFlat00
import Borcea.EndpointInnerLowBank.FifthMassFlat01
import Borcea.EndpointInnerLowBank.FifthMassFlat02
import Borcea.EndpointInnerLowBank.FifthMassFlat03
import Borcea.EndpointInnerLowBank.FifthMassFlat04
import Borcea.EndpointInnerLowBank.FifthMassFlat05
import Borcea.EndpointInnerLowBank.FifthMassFlat06
import Borcea.EndpointInnerLowBank.FifthMassFlat07
import Borcea.EndpointInnerLowBank.FifthMassFlat08
import Borcea.EndpointInnerLowBank.FifthMassFlat09
import Borcea.EndpointInnerLowBank.FifthMassFlat10
import Borcea.EndpointInnerLowBank.FifthMassFlat11
import Borcea.EndpointInnerLowBank.FifthMassFlat12
import Borcea.EndpointInnerLowBank.FifthMassFlat13

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


theorem FifthMassRootC005 : MassCovered ⟨⟨0.16,0.2⟩,⟨300,1001⟩,⟨(1/6),0.3125⟩,⟨0.0009,0.03⟩⟩ := MassCovered.split _ .degree 650.5 FifthMassRootC006 FifthMassRootC007




theorem FifthMassRootC003 : MassCovered ⟨⟨0.16,0.2⟩,⟨300,1001⟩,⟨(1/6),0.3125⟩,⟨0,0.03⟩⟩ := MassCovered.split _ .det 0.0009 FifthMassRootC004 FifthMassRootC005




theorem FifthMassRootC002 : MassCovered ⟨⟨0.16,0.2⟩,⟨300,1001⟩,⟨(1/6),0.458333⟩,⟨0,0.03⟩⟩ := MassCovered.split _ .ratio 0.3125 FifthMassRootC003 FifthMassRootC008




theorem FifthMassRootC001 : MassCovered ⟨⟨0.16,0.2⟩,⟨300,1001⟩,⟨(1/6),0.75⟩,⟨0,0.03⟩⟩ := MassCovered.split _ .ratio 0.458333 FifthMassRootC002 FifthMassRootC009




theorem FifthMassRootC018 : MassCovered ⟨⟨0.18,0.2⟩,⟨388,475.5⟩,⟨(1/6),0.458333⟩,⟨0.03,0.515⟩⟩ := MassCovered.split _ .det 0.2725 FifthMassRootC019 FifthMassRootC020




theorem FifthMassRootC016 : MassCovered ⟨⟨0.16,0.2⟩,⟨388,475.5⟩,⟨(1/6),0.458333⟩,⟨0.03,0.515⟩⟩ := MassCovered.split _ .radius 0.18 FifthMassRootC017 FifthMassRootC018




theorem FifthMassRootC014 : MassCovered ⟨⟨0.16,0.2⟩,⟨300,475.5⟩,⟨(1/6),0.458333⟩,⟨0.03,0.515⟩⟩ := MassCovered.split _ .degree 388 FifthMassRootC015 FifthMassRootC016




theorem FifthMassRootC024 : MassCovered ⟨⟨0.18,0.2⟩,⟨475.5,650.5⟩,⟨(1/6),0.3125⟩,⟨0.03,0.515⟩⟩ := MassCovered.split _ .det 0.2725 FifthMassRootC025 FifthMassRootC026




theorem FifthMassRootC022 : MassCovered ⟨⟨0.16,0.2⟩,⟨475.5,650.5⟩,⟨(1/6),0.3125⟩,⟨0.03,0.515⟩⟩ := MassCovered.split _ .radius 0.18 FifthMassRootC023 FifthMassRootC024




theorem FifthMassRootC021 : MassCovered ⟨⟨0.16,0.2⟩,⟨475.5,650.5⟩,⟨(1/6),0.458333⟩,⟨0.03,0.515⟩⟩ := MassCovered.split _ .ratio 0.3125 FifthMassRootC022 FifthMassRootC027




theorem FifthMassRootC013 : MassCovered ⟨⟨0.16,0.2⟩,⟨300,650.5⟩,⟨(1/6),0.458333⟩,⟨0.03,0.515⟩⟩ := MassCovered.split _ .degree 475.5 FifthMassRootC014 FifthMassRootC021




theorem FifthMassRootC035 : MassCovered ⟨⟨0.18,0.2⟩,⟨344,388⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ := MassCovered.split _ .radius 0.19 FifthMassRootC036 FifthMassRootC037




theorem FifthMassRootC033 : MassCovered ⟨⟨0.18,0.2⟩,⟨300,388⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ := MassCovered.split _ .degree 344 FifthMassRootC034 FifthMassRootC035




theorem FifthMassRootC031 : MassCovered ⟨⟨0.16,0.2⟩,⟨300,388⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ := MassCovered.split _ .radius 0.18 FifthMassRootC032 FifthMassRootC033




theorem FifthMassRootC030 : MassCovered ⟨⟨0.16,0.2⟩,⟨300,388⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ := MassCovered.split _ .ratio 0.3125 FifthMassRootC031 FifthMassRootC038




theorem FifthMassRootC042 : MassCovered ⟨⟨0.18,0.2⟩,⟨388,475.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ := MassCovered.split _ .ratio 0.239583 FifthMassRootC043 FifthMassRootC044




theorem FifthMassRootC041 : MassCovered ⟨⟨0.18,0.2⟩,⟨388,475.5⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ := MassCovered.split _ .ratio 0.3125 FifthMassRootC042 FifthMassRootC045




theorem FifthMassRootC039 : MassCovered ⟨⟨0.16,0.2⟩,⟨388,475.5⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ := MassCovered.split _ .radius 0.18 FifthMassRootC040 FifthMassRootC041




theorem FifthMassRootC029 : MassCovered ⟨⟨0.16,0.2⟩,⟨300,475.5⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ := MassCovered.split _ .degree 388 FifthMassRootC030 FifthMassRootC039




theorem FifthMassRootC049 : MassCovered ⟨⟨0.16,0.18⟩,⟨475.5,563⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ := MassCovered.split _ .radius 0.17 FifthMassRootC050 FifthMassRootC051




theorem FifthMassRootC048 : MassCovered ⟨⟨0.16,0.18⟩,⟨475.5,650.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ := MassCovered.split _ .degree 563 FifthMassRootC049 FifthMassRootC052




theorem FifthMassRootC053 : MassCovered ⟨⟨0.18,0.2⟩,⟨475.5,650.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ := MassCovered.split _ .ratio 0.239583 FifthMassRootC054 FifthMassRootC055




theorem FifthMassRootC047 : MassCovered ⟨⟨0.16,0.2⟩,⟨475.5,650.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ := MassCovered.split _ .radius 0.18 FifthMassRootC048 FifthMassRootC053




theorem FifthMassRootC046 : MassCovered ⟨⟨0.16,0.2⟩,⟨475.5,650.5⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ := MassCovered.split _ .ratio 0.3125 FifthMassRootC047 FifthMassRootC056




theorem FifthMassRootC028 : MassCovered ⟨⟨0.16,0.2⟩,⟨300,650.5⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ := MassCovered.split _ .degree 475.5 FifthMassRootC029 FifthMassRootC046




theorem FifthMassRootC012 : MassCovered ⟨⟨0.16,0.2⟩,⟨300,650.5⟩,⟨(1/6),0.458333⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .det 0.515 FifthMassRootC013 FifthMassRootC028




theorem FifthMassRootC060 : MassCovered ⟨⟨0.16,0.18⟩,⟨650.5,826⟩,⟨(1/6),0.3125⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .det 0.515 FifthMassRootC061 FifthMassRootC062




theorem FifthMassRootC059 : MassCovered ⟨⟨0.16,0.18⟩,⟨650.5,1001⟩,⟨(1/6),0.3125⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .degree 826 FifthMassRootC060 FifthMassRootC063




theorem FifthMassRootC058 : MassCovered ⟨⟨0.16,0.2⟩,⟨650.5,1001⟩,⟨(1/6),0.3125⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .radius 0.18 FifthMassRootC059 FifthMassRootC064




theorem FifthMassRootC065 : MassCovered ⟨⟨0.16,0.2⟩,⟨650.5,1001⟩,⟨0.3125,0.458333⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .radius 0.18 FifthMassRootC066 FifthMassRootC067




theorem FifthMassRootC057 : MassCovered ⟨⟨0.16,0.2⟩,⟨650.5,1001⟩,⟨(1/6),0.458333⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .ratio 0.3125 FifthMassRootC058 FifthMassRootC065




theorem FifthMassRootC011 : MassCovered ⟨⟨0.16,0.2⟩,⟨300,1001⟩,⟨(1/6),0.458333⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .degree 650.5 FifthMassRootC012 FifthMassRootC057




theorem FifthMassRootC010 : MassCovered ⟨⟨0.16,0.2⟩,⟨300,1001⟩,⟨(1/6),0.75⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .ratio 0.458333 FifthMassRootC011 FifthMassRootC068




theorem FifthMassRootC000 : MassCovered ⟨⟨0.16,0.2⟩,⟨300,1001⟩,⟨(1/6),0.75⟩,⟨0,1⟩⟩ := MassCovered.split _ .det 0.03 FifthMassRootC001 FifthMassRootC010


end Borcea.InnerRadial
