import Borcea.EndpointHighNinetyRows
import Borcea.EndpointHighNinetyBank.Prices01

namespace Borcea.HighDrift.Ninety.Bank299

set_option maxRecDepth 100000

theorem r3 : Receipt ⟨⟨⟨(19/50),(1/2)⟩,⟨0,(1/2)⟩,⟨(7/20),(3/4)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  Receipt.old (Check.void _ (63/80) (by decide +kernel) (by decide +kernel))

theorem r4 : Receipt ⟨⟨⟨(19/50),(1/2)⟩,⟨0,(1/2)⟩,⟨(3/4),4⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(1/2)⟩,⟨0,(1/2)⟩,⟨(3/4),4⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,8,4,0,1,(211/5000),0,1⟩ 8152640797 Borcea.HighDrift.Light.Ninety299.n4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r2 : Receipt ⟨⟨⟨(19/50),(1/2)⟩,⟨0,(1/2)⟩,⟨(7/20),4⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .ratio (3/4) r3 r4

theorem r9 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(1/2),(5/8)⟩,⟨(7/20),(3/4)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  Receipt.old (Check.void _ (67/80) (by decide +kernel) (by decide +kernel))

theorem r11 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(5/8),(11/16)⟩,⟨(7/20),(3/4)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  Receipt.old (Check.void _ (67/80) (by decide +kernel) (by decide +kernel))

theorem r14 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(11/16),(3/4)⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  Receipt.old (Check.void _ (7/8) (by decide +kernel) (by decide +kernel))

theorem r15 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(11/16),(3/4)⟩,⟨(9/20),(11/20)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(11/25)⟩,⟨(11/16),(3/4)⟩,⟨(9/20),(11/20)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,16,11,(69/80),(909/1000),(353/5000),0,1⟩ 206486115890 Borcea.HighDrift.Light.Ninety299.n15 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r13 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(11/16),(3/4)⟩,⟨(7/20),(11/20)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .ratio (9/20) r14 r15

theorem r16 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(11/16),(3/4)⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(11/25)⟩,⟨(11/16),(3/4)⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,16,11,(67/80),1,(333/5000),0,1⟩ 126202687280 Borcea.HighDrift.Light.Ninety299.n16 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r12 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(11/16),(3/4)⟩,⟨(7/20),(3/4)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .ratio (11/20) r13 r16

theorem r10 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(5/8),(3/4)⟩,⟨(7/20),(3/4)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .second (11/16) r11 r12

theorem r8 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(3/4)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .second (5/8) r9 r10

theorem r19 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(1/2),(5/8)⟩,⟨(7/20),(11/20)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  Receipt.old (Check.void _ (33/40) (by decide +kernel) (by decide +kernel))

theorem r22 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(5/8),(11/16)⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  Receipt.old (Check.void _ (17/20) (by decide +kernel) (by decide +kernel))

theorem r24 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(11/16),(23/32)⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  Receipt.old (Check.void _ (17/20) (by decide +kernel) (by decide +kernel))

theorem r26 : Receipt ⟨⟨⟨(11/25),(47/100)⟩,⟨(23/32),(3/4)⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(11/25),(47/100)⟩,⟨(23/32),(3/4)⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,45,(69/80),(411/500),(409/5000),0,1⟩ 46434734909937 Borcea.HighDrift.Light.Ninety299.n26 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r27 : Receipt ⟨⟨⟨(47/100),(1/2)⟩,⟨(23/32),(3/4)⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(47/100),(1/2)⟩,⟨(23/32),(3/4)⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,47,(17/20),(411/500),(53/625),0,1⟩ 40726564614096 Borcea.HighDrift.Light.Ninety299.n27 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r25 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(23/32),(3/4)⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .radius (47/100) r26 r27

theorem r23 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(11/16),(3/4)⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .second (23/32) r24 r25

theorem r21 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(5/8),(3/4)⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .second (11/16) r22 r23

theorem r28 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(5/8),(3/4)⟩,⟨(9/20),(11/20)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(11/25),(1/2)⟩,⟨(5/8),(3/4)⟩,⟨(9/20),(11/20)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,32,24,(33/40),(909/1000),(187/2500),0,1⟩ 2164408692486 Borcea.HighDrift.Light.Ninety299.n28 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r20 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(5/8),(3/4)⟩,⟨(7/20),(11/20)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .ratio (9/20) r21 r28

theorem r18 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(11/20)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .second (5/8) r19 r20

theorem r29 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(1/2),(3/4)⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(11/25),(1/2)⟩,⟨(1/2),(3/4)⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,8,6,(63/80),1,(341/5000),0,1⟩ 10068644557 Borcea.HighDrift.Light.Ninety299.n29 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r17 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(3/4)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .ratio (11/20) r18 r29

theorem r7 : Receipt ⟨⟨⟨(19/50),(1/2)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(3/4)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .radius (11/25) r8 r17

theorem r35 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨0,(1/2)⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(11/25)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨0,(1/2)⟩⟩,1,0⟩ ⟨.gaussian,16,11,(7/8),(111/125),(727/10000),0,1⟩ 150770605951 Borcea.HighDrift.Light.Ninety299.n35 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r38 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(41/100)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,64,42,(9/10),(111/125),(769/10000),0,1⟩ 59373213471640 Borcea.HighDrift.Light.Ninety299.n38 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r39 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(41/100)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,32,21,(9/10),(111/125),(769/10000),0,1⟩ 3147525811610 Borcea.HighDrift.Light.Ninety299.n39 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r37 : Receipt ⟨⟨⟨(19/50),(41/100)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .degree 349 r38 r39

theorem r41 : Receipt ⟨⟨⟨(41/100),(11/25)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(41/100),(11/25)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,128,87,(7/8),(111/125),(49/625),0,1⟩ 818329449350531 Borcea.HighDrift.Light.Ninety299.n41 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r42 : Receipt ⟨⟨⟨(41/100),(11/25)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(41/100),(11/25)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,32,22,(7/8),(111/125),(49/625),0,1⟩ 2865165282353 Borcea.HighDrift.Light.Ninety299.n42 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r40 : Receipt ⟨⟨⟨(41/100),(11/25)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .degree 349 r41 r42

theorem r36 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .radius (41/100) r37 r40

theorem r34 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .angle (1/2) r35 r36

theorem r43 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(3/4),(7/8)⟩,⟨(9/20),(11/20)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(11/25)⟩,⟨(3/4),(7/8)⟩,⟨(9/20),(11/20)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,32,22,0,(491/500),(89/1250),0,1⟩ 2645714985206 Borcea.HighDrift.Light.Ninety299.n43 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r33 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .ratio (9/20) r34 r43

theorem r44 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(3/4),(7/8)⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(19/50),(11/25)⟩,⟨(3/4),(7/8)⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,16,11,0,1,(89/1250),0,1⟩ 109493255278 Borcea.HighDrift.Light.Ninety299.n44 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r32 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(3/4)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  Receipt.splitBox _ .ratio (11/20) r33 r44

theorem r48 : Receipt ⟨⟨⟨(11/25),(47/100)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨299,349⟩,⟨0,1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(11/25),(47/100)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨299,349⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,45,0,(491/500),(103/1250),0,1⟩ 45648211600569 Borcea.HighDrift.Light.Ninety299.n48 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r49 : Receipt ⟨⟨⟨(11/25),(47/100)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨349,398⟩,⟨0,1⟩⟩,1,0⟩ :=
  counted_leaf ⟨⟨⟨(11/25),(47/100)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨349,398⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,32,23,0,(491/500),(103/1250),0,1⟩ 2423676412256 Borcea.HighDrift.Light.Ninety299.n49 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Borcea.HighDrift.Ninety.Bank299
