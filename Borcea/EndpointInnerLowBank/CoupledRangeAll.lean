import Borcea.EndpointInnerLowBank.CoupledRange00
import Borcea.EndpointInnerLowBank.CoupledRange01
import Borcea.EndpointInnerLowBank.CoupledRange02
import Borcea.EndpointInnerLowBank.CoupledRange03
import Borcea.EndpointInnerLowBank.CoupledRange04
import Borcea.EndpointInnerLowBank.CoupledRange05
import Borcea.EndpointInnerLowBank.CoupledRange06
import Borcea.EndpointInnerLowBank.CoupledRange07
import Borcea.EndpointInnerLowBank.CoupledRange08
import Borcea.EndpointInnerLowBank.CoupledRange09
import Borcea.EndpointInnerLowBank.CoupledRange10
import Borcea.EndpointInnerLowBank.CoupledRange11
import Borcea.EndpointInnerLowBank.CoupledRange12
import Borcea.EndpointInnerLowBank.CoupledRange13
import Borcea.EndpointInnerLowBank.CoupledRange14
import Borcea.EndpointInnerLowBank.CoupledRange15
import Borcea.EndpointInnerLowBank.CoupledRange16
import Borcea.EndpointInnerLowBank.CoupledRange17
import Borcea.EndpointInnerLowBank.CoupledRange18
import Borcea.EndpointInnerLowBank.CoupledRange19
import Borcea.EndpointInnerLowBank.CoupledRange20
import Borcea.EndpointInnerLowBank.CoupledRange21
import Borcea.EndpointInnerLowBank.CoupledRange22

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


theorem CoupledTwentyC010 : MassCovered ⟨⟨0.2,0.245⟩,⟨300,475.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ := MassCovered.split _ .det 0.01545 CoupledTwentyC011 CoupledTwentyC012




theorem CoupledTwentyC009 : MassCovered ⟨⟨0.2,0.245⟩,⟨300,650.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ := MassCovered.split _ .degree 475.5 CoupledTwentyC010 CoupledTwentyC013




theorem CoupledTwentyC015 : MassCovered ⟨⟨0.245,0.29⟩,⟨300,475.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ := MassCovered.split _ .degree 388 CoupledTwentyC016 CoupledTwentyC017




theorem CoupledTwentyC014 : MassCovered ⟨⟨0.245,0.29⟩,⟨300,650.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ := MassCovered.split _ .degree 475.5 CoupledTwentyC015 CoupledTwentyC018




theorem CoupledTwentyC008 : MassCovered ⟨⟨0.2,0.29⟩,⟨300,650.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ := MassCovered.split _ .radius 0.245 CoupledTwentyC009 CoupledTwentyC014




theorem CoupledTwentyC006 : MassCovered ⟨⟨0.2,0.29⟩,⟨300,650.5⟩,⟨(1/6),0.258333⟩,⟨0,0.03⟩⟩ := MassCovered.split _ .det 0.0009 CoupledTwentyC007 CoupledTwentyC008




theorem CoupledTwentyC005 : MassCovered ⟨⟨0.2,0.29⟩,⟨300,1001⟩,⟨(1/6),0.258333⟩,⟨0,0.03⟩⟩ := MassCovered.split _ .degree 650.5 CoupledTwentyC006 CoupledTwentyC019




theorem CoupledTwentyC004 : MassCovered ⟨⟨0.2,0.29⟩,⟨300,1001⟩,⟨(1/6),0.35⟩,⟨0,0.03⟩⟩ := MassCovered.split _ .ratio 0.258333 CoupledTwentyC005 CoupledTwentyC020




theorem CoupledTwentyC024 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,475.5⟩,⟨(1/6),0.35⟩,⟨0,0.03⟩⟩ := MassCovered.split _ .ratio 0.258333 CoupledTwentyC025 CoupledTwentyC026




theorem CoupledTwentyC023 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,650.5⟩,⟨(1/6),0.35⟩,⟨0,0.03⟩⟩ := MassCovered.split _ .degree 475.5 CoupledTwentyC024 CoupledTwentyC027




theorem CoupledTwentyC022 : MassCovered ⟨⟨0.29,0.38⟩,⟨300,650.5⟩,⟨(1/6),0.35⟩,⟨0,0.03⟩⟩ := MassCovered.split _ .radius 0.335 CoupledTwentyC023 CoupledTwentyC028




theorem CoupledTwentyC021 : MassCovered ⟨⟨0.29,0.38⟩,⟨300,1001⟩,⟨(1/6),0.35⟩,⟨0,0.03⟩⟩ := MassCovered.split _ .degree 650.5 CoupledTwentyC022 CoupledTwentyC029




theorem CoupledTwentyC003 : MassCovered ⟨⟨0.2,0.38⟩,⟨300,1001⟩,⟨(1/6),0.35⟩,⟨0,0.03⟩⟩ := MassCovered.split _ .radius 0.29 CoupledTwentyC004 CoupledTwentyC021




theorem CoupledTwentyC039 : MassCovered ⟨⟨0.2225,0.245⟩,⟨300,388⟩,⟨(1/6),0.35⟩,⟨0.03,0.2725⟩⟩ := MassCovered.split _ .det 0.15125 CoupledTwentyC040 CoupledTwentyC041




theorem CoupledTwentyC037 : MassCovered ⟨⟨0.2,0.245⟩,⟨300,388⟩,⟨(1/6),0.35⟩,⟨0.03,0.2725⟩⟩ := MassCovered.split _ .radius 0.2225 CoupledTwentyC038 CoupledTwentyC039




theorem CoupledTwentyC042 : MassCovered ⟨⟨0.2,0.245⟩,⟨388,475.5⟩,⟨(1/6),0.35⟩,⟨0.03,0.2725⟩⟩ := MassCovered.split _ .radius 0.2225 CoupledTwentyC043 CoupledTwentyC044




theorem CoupledTwentyC036 : MassCovered ⟨⟨0.2,0.245⟩,⟨300,475.5⟩,⟨(1/6),0.35⟩,⟨0.03,0.2725⟩⟩ := MassCovered.split _ .degree 388 CoupledTwentyC037 CoupledTwentyC042




theorem CoupledTwentyC047 : MassCovered ⟨⟨0.2,0.2225⟩,⟨300,388⟩,⟨(1/6),0.35⟩,⟨0.2725,0.515⟩⟩ := MassCovered.split _ .degree 344 CoupledTwentyC048 CoupledTwentyC049




theorem CoupledTwentyC050 : MassCovered ⟨⟨0.2225,0.245⟩,⟨300,388⟩,⟨(1/6),0.35⟩,⟨0.2725,0.515⟩⟩ := MassCovered.split _ .ratio 0.258333 CoupledTwentyC051 CoupledTwentyC052




theorem CoupledTwentyC046 : MassCovered ⟨⟨0.2,0.245⟩,⟨300,388⟩,⟨(1/6),0.35⟩,⟨0.2725,0.515⟩⟩ := MassCovered.split _ .radius 0.2225 CoupledTwentyC047 CoupledTwentyC050




theorem CoupledTwentyC045 : MassCovered ⟨⟨0.2,0.245⟩,⟨300,475.5⟩,⟨(1/6),0.35⟩,⟨0.2725,0.515⟩⟩ := MassCovered.split _ .degree 388 CoupledTwentyC046 CoupledTwentyC053




theorem CoupledTwentyC035 : MassCovered ⟨⟨0.2,0.245⟩,⟨300,475.5⟩,⟨(1/6),0.35⟩,⟨0.03,0.515⟩⟩ := MassCovered.split _ .det 0.2725 CoupledTwentyC036 CoupledTwentyC045




theorem CoupledTwentyC058 : MassCovered ⟨⟨0.2,0.2225⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ := MassCovered.split _ .radius 0.21125 CoupledTwentyC059 CoupledTwentyC060




theorem CoupledTwentyC057 : MassCovered ⟨⟨0.2,0.2225⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ := MassCovered.split _ .degree 344 CoupledTwentyC058 CoupledTwentyC061




theorem CoupledTwentyC056 : MassCovered ⟨⟨0.2,0.2225⟩,⟨300,475.5⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ := MassCovered.split _ .degree 388 CoupledTwentyC057 CoupledTwentyC062




theorem CoupledTwentyC065 : MassCovered ⟨⟨0.2225,0.245⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ := MassCovered.split _ .radius 0.23375 CoupledTwentyC066 CoupledTwentyC067




theorem CoupledTwentyC064 : MassCovered ⟨⟨0.2225,0.245⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ := MassCovered.split _ .degree 344 CoupledTwentyC065 CoupledTwentyC068




theorem CoupledTwentyC063 : MassCovered ⟨⟨0.2225,0.245⟩,⟨300,475.5⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ := MassCovered.split _ .degree 388 CoupledTwentyC064 CoupledTwentyC069




theorem CoupledTwentyC055 : MassCovered ⟨⟨0.2,0.245⟩,⟨300,475.5⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ := MassCovered.split _ .radius 0.2225 CoupledTwentyC056 CoupledTwentyC063




theorem CoupledTwentyC072 : MassCovered ⟨⟨0.2,0.2225⟩,⟨300,388⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ := MassCovered.split _ .degree 344 CoupledTwentyC073 CoupledTwentyC074




theorem CoupledTwentyC071 : MassCovered ⟨⟨0.2,0.2225⟩,⟨300,475.5⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ := MassCovered.split _ .degree 388 CoupledTwentyC072 CoupledTwentyC075




theorem CoupledTwentyC077 : MassCovered ⟨⟨0.2225,0.245⟩,⟨300,388⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ := MassCovered.split _ .degree 344 CoupledTwentyC078 CoupledTwentyC079




theorem CoupledTwentyC076 : MassCovered ⟨⟨0.2225,0.245⟩,⟨300,475.5⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ := MassCovered.split _ .degree 388 CoupledTwentyC077 CoupledTwentyC080




theorem CoupledTwentyC070 : MassCovered ⟨⟨0.2,0.245⟩,⟨300,475.5⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ := MassCovered.split _ .radius 0.2225 CoupledTwentyC071 CoupledTwentyC076




theorem CoupledTwentyC054 : MassCovered ⟨⟨0.2,0.245⟩,⟨300,475.5⟩,⟨(1/6),0.35⟩,⟨0.515,1⟩⟩ := MassCovered.split _ .ratio 0.258333 CoupledTwentyC055 CoupledTwentyC070




theorem CoupledTwentyC034 : MassCovered ⟨⟨0.2,0.245⟩,⟨300,475.5⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .det 0.515 CoupledTwentyC035 CoupledTwentyC054




theorem CoupledTwentyC083 : MassCovered ⟨⟨0.2,0.2225⟩,⟨475.5,650.5⟩,⟨(1/6),0.258333⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .det 0.515 CoupledTwentyC084 CoupledTwentyC085




theorem CoupledTwentyC082 : MassCovered ⟨⟨0.2,0.245⟩,⟨475.5,650.5⟩,⟨(1/6),0.258333⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .radius 0.2225 CoupledTwentyC083 CoupledTwentyC086




theorem CoupledTwentyC087 : MassCovered ⟨⟨0.2,0.245⟩,⟨475.5,650.5⟩,⟨0.258333,0.35⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .radius 0.2225 CoupledTwentyC088 CoupledTwentyC089




theorem CoupledTwentyC081 : MassCovered ⟨⟨0.2,0.245⟩,⟨475.5,650.5⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .ratio 0.258333 CoupledTwentyC082 CoupledTwentyC087




theorem CoupledTwentyC033 : MassCovered ⟨⟨0.2,0.245⟩,⟨300,650.5⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .degree 475.5 CoupledTwentyC034 CoupledTwentyC081




theorem CoupledTwentyC095 : MassCovered ⟨⟨0.245,0.2675⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.03,0.515⟩⟩ := MassCovered.split _ .det 0.2725 CoupledTwentyC096 CoupledTwentyC097




theorem CoupledTwentyC094 : MassCovered ⟨⟨0.245,0.29⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.03,0.515⟩⟩ := MassCovered.split _ .radius 0.2675 CoupledTwentyC095 CoupledTwentyC098




theorem CoupledTwentyC093 : MassCovered ⟨⟨0.245,0.29⟩,⟨300,475.5⟩,⟨(1/6),0.258333⟩,⟨0.03,0.515⟩⟩ := MassCovered.split _ .degree 388 CoupledTwentyC094 CoupledTwentyC099




theorem CoupledTwentyC101 : MassCovered ⟨⟨0.245,0.29⟩,⟨300,388⟩,⟨0.258333,0.35⟩,⟨0.03,0.515⟩⟩ := MassCovered.split _ .det 0.2725 CoupledTwentyC102 CoupledTwentyC103




theorem CoupledTwentyC100 : MassCovered ⟨⟨0.245,0.29⟩,⟨300,475.5⟩,⟨0.258333,0.35⟩,⟨0.03,0.515⟩⟩ := MassCovered.split _ .degree 388 CoupledTwentyC101 CoupledTwentyC104




theorem CoupledTwentyC092 : MassCovered ⟨⟨0.245,0.29⟩,⟨300,475.5⟩,⟨(1/6),0.35⟩,⟨0.03,0.515⟩⟩ := MassCovered.split _ .ratio 0.258333 CoupledTwentyC093 CoupledTwentyC100




theorem CoupledTwentyC107 : MassCovered ⟨⟨0.245,0.29⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ := MassCovered.split _ .radius 0.2675 CoupledTwentyC108 CoupledTwentyC109




theorem CoupledTwentyC106 : MassCovered ⟨⟨0.245,0.29⟩,⟨300,475.5⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ := MassCovered.split _ .degree 388 CoupledTwentyC107 CoupledTwentyC110




theorem CoupledTwentyC105 : MassCovered ⟨⟨0.245,0.29⟩,⟨300,475.5⟩,⟨(1/6),0.35⟩,⟨0.515,1⟩⟩ := MassCovered.split _ .ratio 0.258333 CoupledTwentyC106 CoupledTwentyC111




theorem CoupledTwentyC091 : MassCovered ⟨⟨0.245,0.29⟩,⟨300,475.5⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .det 0.515 CoupledTwentyC092 CoupledTwentyC105




theorem CoupledTwentyC090 : MassCovered ⟨⟨0.245,0.29⟩,⟨300,650.5⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .degree 475.5 CoupledTwentyC091 CoupledTwentyC112




theorem CoupledTwentyC032 : MassCovered ⟨⟨0.2,0.29⟩,⟨300,650.5⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .radius 0.245 CoupledTwentyC033 CoupledTwentyC090




theorem CoupledTwentyC031 : MassCovered ⟨⟨0.2,0.29⟩,⟨300,1001⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .degree 650.5 CoupledTwentyC032 CoupledTwentyC113




theorem CoupledTwentyC117 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,475.5⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .ratio 0.258333 CoupledTwentyC118 CoupledTwentyC119




theorem CoupledTwentyC116 : MassCovered ⟨⟨0.29,0.38⟩,⟨300,475.5⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .radius 0.335 CoupledTwentyC117 CoupledTwentyC120




theorem CoupledTwentyC115 : MassCovered ⟨⟨0.29,0.38⟩,⟨300,650.5⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .degree 475.5 CoupledTwentyC116 CoupledTwentyC121




theorem CoupledTwentyC114 : MassCovered ⟨⟨0.29,0.38⟩,⟨300,1001⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .degree 650.5 CoupledTwentyC115 CoupledTwentyC122




theorem CoupledTwentyC030 : MassCovered ⟨⟨0.2,0.38⟩,⟨300,1001⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .radius 0.29 CoupledTwentyC031 CoupledTwentyC114




theorem CoupledTwentyC002 : MassCovered ⟨⟨0.2,0.38⟩,⟨300,1001⟩,⟨(1/6),0.35⟩,⟨0,1⟩⟩ := MassCovered.split _ .det 0.03 CoupledTwentyC003 CoupledTwentyC030




theorem CoupledTwentyC130 : MassCovered ⟨⟨0.2,0.29⟩,⟨300,650.5⟩,⟨0.35,0.533333⟩,⟨0.2725,0.515⟩⟩ := MassCovered.split _ .radius 0.245 CoupledTwentyC131 CoupledTwentyC132




theorem CoupledTwentyC128 : MassCovered ⟨⟨0.2,0.29⟩,⟨300,650.5⟩,⟨0.35,0.533333⟩,⟨0.03,0.515⟩⟩ := MassCovered.split _ .det 0.2725 CoupledTwentyC129 CoupledTwentyC130




theorem CoupledTwentyC137 : MassCovered ⟨⟨0.2,0.245⟩,⟨300,388⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ := MassCovered.split _ .radius 0.2225 CoupledTwentyC138 CoupledTwentyC139




theorem CoupledTwentyC136 : MassCovered ⟨⟨0.2,0.245⟩,⟨300,388⟩,⟨0.35,0.533333⟩,⟨0.515,1⟩⟩ := MassCovered.split _ .ratio 0.441666 CoupledTwentyC137 CoupledTwentyC140




theorem CoupledTwentyC135 : MassCovered ⟨⟨0.2,0.245⟩,⟨300,475.5⟩,⟨0.35,0.533333⟩,⟨0.515,1⟩⟩ := MassCovered.split _ .degree 388 CoupledTwentyC136 CoupledTwentyC141




theorem CoupledTwentyC134 : MassCovered ⟨⟨0.2,0.245⟩,⟨300,650.5⟩,⟨0.35,0.533333⟩,⟨0.515,1⟩⟩ := MassCovered.split _ .degree 475.5 CoupledTwentyC135 CoupledTwentyC142




theorem CoupledTwentyC145 : MassCovered ⟨⟨0.245,0.29⟩,⟨300,475.5⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ := MassCovered.split _ .radius 0.2675 CoupledTwentyC146 CoupledTwentyC147




theorem CoupledTwentyC144 : MassCovered ⟨⟨0.245,0.29⟩,⟨300,475.5⟩,⟨0.35,0.533333⟩,⟨0.515,1⟩⟩ := MassCovered.split _ .ratio 0.441666 CoupledTwentyC145 CoupledTwentyC148




theorem CoupledTwentyC143 : MassCovered ⟨⟨0.245,0.29⟩,⟨300,650.5⟩,⟨0.35,0.533333⟩,⟨0.515,1⟩⟩ := MassCovered.split _ .degree 475.5 CoupledTwentyC144 CoupledTwentyC149




theorem CoupledTwentyC133 : MassCovered ⟨⟨0.2,0.29⟩,⟨300,650.5⟩,⟨0.35,0.533333⟩,⟨0.515,1⟩⟩ := MassCovered.split _ .radius 0.245 CoupledTwentyC134 CoupledTwentyC143




theorem CoupledTwentyC127 : MassCovered ⟨⟨0.2,0.29⟩,⟨300,650.5⟩,⟨0.35,0.533333⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .det 0.515 CoupledTwentyC128 CoupledTwentyC133




theorem CoupledTwentyC126 : MassCovered ⟨⟨0.2,0.29⟩,⟨300,1001⟩,⟨0.35,0.533333⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .degree 650.5 CoupledTwentyC127 CoupledTwentyC150




theorem CoupledTwentyC155 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,650.5⟩,⟨0.35,0.533333⟩,⟨0.515,1⟩⟩ := MassCovered.split _ .ratio 0.441666 CoupledTwentyC156 CoupledTwentyC157




theorem CoupledTwentyC153 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,650.5⟩,⟨0.35,0.533333⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .det 0.515 CoupledTwentyC154 CoupledTwentyC155




theorem CoupledTwentyC158 : MassCovered ⟨⟨0.335,0.38⟩,⟨300,650.5⟩,⟨0.35,0.533333⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .ratio 0.441666 CoupledTwentyC159 CoupledTwentyC160




theorem CoupledTwentyC152 : MassCovered ⟨⟨0.29,0.38⟩,⟨300,650.5⟩,⟨0.35,0.533333⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .radius 0.335 CoupledTwentyC153 CoupledTwentyC158




theorem CoupledTwentyC151 : MassCovered ⟨⟨0.29,0.38⟩,⟨300,1001⟩,⟨0.35,0.533333⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .degree 650.5 CoupledTwentyC152 CoupledTwentyC161




theorem CoupledTwentyC125 : MassCovered ⟨⟨0.2,0.38⟩,⟨300,1001⟩,⟨0.35,0.533333⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .radius 0.29 CoupledTwentyC126 CoupledTwentyC151




theorem CoupledTwentyC123 : MassCovered ⟨⟨0.2,0.38⟩,⟨300,1001⟩,⟨0.35,0.533333⟩,⟨0,1⟩⟩ := MassCovered.split _ .det 0.03 CoupledTwentyC124 CoupledTwentyC125




theorem CoupledTwentyC001 : MassCovered ⟨⟨0.2,0.38⟩,⟨300,1001⟩,⟨(1/6),0.533333⟩,⟨0,1⟩⟩ := MassCovered.split _ .ratio 0.35 CoupledTwentyC002 CoupledTwentyC123




theorem CoupledTwentyC165 : MassCovered ⟨⟨0.2,0.29⟩,⟨300,1001⟩,⟨0.533333,0.9⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .degree 650.5 CoupledTwentyC166 CoupledTwentyC167




theorem CoupledTwentyC164 : MassCovered ⟨⟨0.2,0.38⟩,⟨300,1001⟩,⟨0.533333,0.9⟩,⟨0.03,1⟩⟩ := MassCovered.split _ .radius 0.29 CoupledTwentyC165 CoupledTwentyC168




theorem CoupledTwentyC162 : MassCovered ⟨⟨0.2,0.38⟩,⟨300,1001⟩,⟨0.533333,0.9⟩,⟨0,1⟩⟩ := MassCovered.split _ .det 0.03 CoupledTwentyC163 CoupledTwentyC164




theorem CoupledTwentyC000 : MassCovered ⟨⟨0.2,0.38⟩,⟨300,1001⟩,⟨(1/6),0.9⟩,⟨0,1⟩⟩ := MassCovered.split _ .ratio 0.533333 CoupledTwentyC001 CoupledTwentyC162


end Borcea.InnerRadial
