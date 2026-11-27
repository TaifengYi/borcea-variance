import Borcea.EndpointHighNinetyRows
import Borcea.EndpointHighNinetyBank.Prices02
import Borcea.EndpointHighNinetyBank.Part01

namespace Borcea.HighDrift.Ninety.Bank299

set_option maxRecDepth 100000

theorem r47 : Receipt ⟨⟨⟨(11/25),(47/100)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .degree 349 r48 r49

theorem r50 : Receipt ⟨⟨⟨(47/100),(1/2)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(47/100),(1/2)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,47,0,(491/500),(881/10000),0,1⟩ 37279880120621 Borcea.HighDrift.Light.Ninety299.n50 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r46 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .radius (47/100) r47 r50

theorem r51 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(3/4),(7/8)⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(11/25),(1/2)⟩,⟨(3/4),(7/8)⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,8,6,0,1,(103/1250),0,1⟩ 6564294037 Borcea.HighDrift.Light.Ninety299.n51 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r45 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(3/4)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .ratio (11/20) r46 r51

theorem r31 : Receipt ⟨⟨⟨(19/50),(1/2)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(3/4)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .radius (11/25) r32 r45

theorem r55 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(7/8),1⟩,⟨(7/20),(3/4)⟩,⟨299,398⟩,⟨0,(1/2)⟩⟩,1,2⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(11/25)⟩,⟨(7/8),1⟩,⟨(7/20),(3/4)⟩,⟨299,398⟩,⟨0,(1/2)⟩⟩,1,2⟩ ⟨.split,32,31,0,1,(883/10000),(3/20),(183/500)⟩ 1945719923430 Borcea.HighDrift.Light.Ninety299.n55 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r56 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(7/8),1⟩,⟨(7/20),(3/4)⟩,⟨299,398⟩,⟨0,(1/2)⟩⟩,2,0⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(11/25)⟩,⟨(7/8),1⟩,⟨(7/20),(3/4)⟩,⟨299,398⟩,⟨0,(1/2)⟩⟩,2,0⟩ ⟨.radial,128,123,0,1,(831/10000),0,1⟩ 412938979407487 Borcea.HighDrift.Light.Ninety299.n56 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r54 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(7/8),1⟩,⟨(7/20),(3/4)⟩,⟨299,398⟩,⟨0,(1/2)⟩⟩,1,0⟩ :=
  Receipt.splitD _ 2 r55 r56

theorem r58 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(7/8),1⟩,⟨(7/20),(3/4)⟩,⟨299,398⟩,⟨0,(1/2)⟩⟩,1,2⟩ :=
  counted_leaf ⟨⟨⟨(11/25),(1/2)⟩,⟨(7/8),1⟩,⟨(7/20),(3/4)⟩,⟨299,398⟩,⟨0,(1/2)⟩⟩,1,2⟩ ⟨.split,32,30,0,1,(1033/10000),(9/50),(419/1000)⟩ 992443504203 Borcea.HighDrift.Light.Ninety299.n58 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r59 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(7/8),1⟩,⟨(7/20),(3/4)⟩,⟨299,398⟩,⟨0,(1/2)⟩⟩,2,0⟩ :=
  counted_leaf ⟨⟨⟨(11/25),(1/2)⟩,⟨(7/8),1⟩,⟨(7/20),(3/4)⟩,⟨299,398⟩,⟨0,(1/2)⟩⟩,2,0⟩ ⟨.radial,32,31,0,1,(481/5000),0,1⟩ 1186467240227 Borcea.HighDrift.Light.Ninety299.n59 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r57 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(7/8),1⟩,⟨(7/20),(3/4)⟩,⟨299,398⟩,⟨0,(1/2)⟩⟩,1,0⟩ :=
  Receipt.splitD _ 2 r58 r59

theorem r53 : Receipt ⟨⟨⟨(19/50),(1/2)⟩,⟨(7/8),1⟩,⟨(7/20),(3/4)⟩,⟨299,398⟩,⟨0,(1/2)⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .radius (11/25) r54 r57

theorem r66 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(41/100)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,128,89,0,(919/1000),(831/10000),0,1⟩ 862910827258384 Borcea.HighDrift.Light.Ninety299.n66 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r67 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(41/100)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,32,22,0,(919/1000),(831/10000),0,1⟩ 2924928022736 Borcea.HighDrift.Light.Ninety299.n67 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r65 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .degree 349 r66 r67

theorem r69 : Receipt ⟨⟨⟨(41/100),(11/25)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(41/100),(11/25)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,64,45,0,(919/1000),(56/625),0,1⟩ 43603991845400 Borcea.HighDrift.Light.Ninety299.n69 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r70 : Receipt ⟨⟨⟨(41/100),(11/25)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(41/100),(11/25)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,32,22,0,(919/1000),(56/625),0,1⟩ 2160620398768 Borcea.HighDrift.Light.Ninety299.n70 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r68 : Receipt ⟨⟨⟨(41/100),(11/25)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .degree 349 r69 r70

theorem r64 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .radius (41/100) r65 r68

theorem r71 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(7/8),(15/16)⟩,⟨(9/20),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(11/25)⟩,⟨(7/8),(15/16)⟩,⟨(9/20),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,32,22,0,1,(831/10000),0,1⟩ 1900547157227 Borcea.HighDrift.Light.Ninety299.n71 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r63 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .ratio (9/20) r64 r71

theorem r74 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(11/25),(1/2)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,128,95,0,(919/1000),(481/5000),0,1⟩ 531530317609380 Borcea.HighDrift.Light.Ninety299.n74 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r75 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(11/25),(1/2)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,32,24,0,(919/1000),(481/5000),0,1⟩ 1830133993018 Borcea.HighDrift.Light.Ninety299.n75 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r73 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .degree 349 r74 r75

theorem r76 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(7/8),(15/16)⟩,⟨(9/20),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(11/25),(1/2)⟩,⟨(7/8),(15/16)⟩,⟨(9/20),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,16,12,0,1,(481/5000),0,1⟩ 93459649872 Borcea.HighDrift.Light.Ninety299.n76 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r72 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .ratio (9/20) r73 r76

theorem r62 : Receipt ⟨⟨⟨(19/50),(1/2)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .radius (11/25) r63 r72

theorem r85 : Receipt ⟨⟨⟨(19/50),(79/200)⟩,⟨(15/16),(95313/100000)⟩,⟨(7/20),(2/5)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(79/200)⟩,⟨(15/16),(95313/100000)⟩,⟨(7/20),(2/5)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,64,47,0,(437/500),(89/1000),0,1⟩ 53900294594039 Borcea.HighDrift.Light.Ninety299.n85 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r86 : Receipt ⟨⟨⟨(79/200),(41/100)⟩,⟨(15/16),(95313/100000)⟩,⟨(7/20),(2/5)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(79/200),(41/100)⟩,⟨(15/16),(95313/100000)⟩,⟨(7/20),(2/5)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,64,47,0,(437/500),(37/400),0,1⟩ 46220945973079 Borcea.HighDrift.Light.Ninety299.n86 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Borcea.HighDrift.Ninety.Bank299
