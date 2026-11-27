import Borcea.EndpointMediumReceipts

namespace Borcea.MediumShape.Band2000

theorem r6 : Receipt ⟨⟨(19/50),(6211/12500)⟩,⟨0,(1/2)⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (8807/10000) (by decide +kernel) (by decide +kernel)

theorem r8 : Receipt ⟨⟨(19/50),(6211/12500)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (8807/10000) (by decide +kernel) (by decide +kernel)

theorem r10 : Receipt ⟨⟨(19/50),(6211/12500)⟩,⟨(3/4),1⟩,⟨(1/6),(25833/100000)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,64,(181/200),(719/1000),256⟩ (by decide +kernel)

theorem r11 : Receipt ⟨⟨(19/50),(6211/12500)⟩,⟨(3/4),1⟩,⟨(25833/100000),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨16,16,(8807/10000),(837/1000),192⟩ (by decide +kernel)

theorem r9 : Receipt ⟨⟨(19/50),(6211/12500)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r10 r11 (by decide +kernel) (by decide +kernel)

theorem r7 : Receipt ⟨⟨(19/50),(6211/12500)⟩,⟨(1/2),1⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (3/4) r8 r9 (by decide +kernel) (by decide +kernel)

theorem r5 : Receipt ⟨⟨(19/50),(6211/12500)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (1/2) r6 r7 (by decide +kernel) (by decide +kernel)

theorem r13 : Receipt ⟨⟨(6211/12500),(491/800)⟩,⟨0,1⟩,⟨(1/6),(25833/100000)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,32,(8519/10000),(719/1000),256⟩ (by decide +kernel)

theorem r14 : Receipt ⟨⟨(6211/12500),(491/800)⟩,⟨0,1⟩,⟨(25833/100000),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨16,16,(8209/10000),(837/1000),256⟩ (by decide +kernel)

theorem r12 : Receipt ⟨⟨(6211/12500),(491/800)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r13 r14 (by decide +kernel) (by decide +kernel)

theorem r4 : Receipt ⟨⟨(19/50),(491/800)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (6211/12500) r5 r12 (by decide +kernel) (by decide +kernel)

theorem r16 : Receipt ⟨⟨(491/800),(73063/100000)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,32,(3793/5000),(837/1000),256⟩ (by decide +kernel)

theorem r17 : Receipt ⟨⟨(73063/100000),(339/400)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,32,(1747/2500),(837/1000),512⟩ (by decide +kernel)

theorem r15 : Receipt ⟨⟨(491/800),(339/400)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (73063/100000) r16 r17 (by decide +kernel) (by decide +kernel)

theorem r3 : Receipt ⟨⟨(19/50),(339/400)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (491/800) r4 r15 (by decide +kernel) (by decide +kernel)

theorem r20 : Receipt ⟨⟨(339/400),(173/160)⟩,⟨0,(1/2)⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,26,(2973/5000),(74/125),0⟩ (by decide +kernel)

theorem r23 : Receipt ⟨⟨(339/400),(173/160)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨2000,2750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨16,15,(2973/5000),(29/40),-1⟩ (by decide +kernel)

theorem r24 : Receipt ⟨⟨(339/400),(173/160)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨2000,2750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,31,(2973/5000),(837/1000),512⟩ (by decide +kernel)

theorem r22 : Receipt ⟨⟨(339/400),(173/160)⟩,⟨(1/2),1⟩,⟨(1/6),(7/20)⟩,⟨2000,2750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (3/4) r23 r24 (by decide +kernel) (by decide +kernel)

theorem r26 : Receipt ⟨⟨(339/400),(173/160)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨2750,3500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨16,15,(2973/5000),(29/40),-1⟩ (by decide +kernel)

theorem r27 : Receipt ⟨⟨(339/400),(173/160)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨2750,3500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,63,(2973/5000),(837/1000),1024⟩ (by decide +kernel)

theorem r25 : Receipt ⟨⟨(339/400),(173/160)⟩,⟨(1/2),1⟩,⟨(1/6),(7/20)⟩,⟨2750,3500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (3/4) r26 r27 (by decide +kernel) (by decide +kernel)

theorem r21 : Receipt ⟨⟨(339/400),(173/160)⟩,⟨(1/2),1⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 2750 r22 r25 (by decide +kernel) (by decide +kernel)

theorem r19 : Receipt ⟨⟨(339/400),(173/160)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (1/2) r20 r21 (by decide +kernel) (by decide +kernel)

theorem r29 : Receipt ⟨⟨(173/160),(263/200)⟩,⟨0,(1/2)⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,27,(1281/2500),(74/125),0⟩ (by decide +kernel)

theorem r31 : Receipt ⟨⟨(173/160),(263/200)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨16,15,(1281/2500),(29/40),-1⟩ (by decide +kernel)

theorem r33 : Receipt ⟨⟨(173/160),(263/200)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨16,15,(1281/2500),(783/1000),-1⟩ (by decide +kernel)

theorem r34 : Receipt ⟨⟨(173/160),(263/200)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,63,(1281/2500),(837/1000),1024⟩ (by decide +kernel)

theorem r32 : Receipt ⟨⟨(173/160),(263/200)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (7/8) r33 r34 (by decide +kernel) (by decide +kernel)

theorem r30 : Receipt ⟨⟨(173/160),(263/200)⟩,⟨(1/2),1⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (3/4) r31 r32 (by decide +kernel) (by decide +kernel)

theorem r28 : Receipt ⟨⟨(173/160),(263/200)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (1/2) r29 r30 (by decide +kernel) (by decide +kernel)

theorem r18 : Receipt ⟨⟨(339/400),(263/200)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (173/160) r19 r28 (by decide +kernel) (by decide +kernel)

theorem r2 : Receipt ⟨⟨(19/50),(263/200)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (339/400) r3 r18 (by decide +kernel) (by decide +kernel)

theorem r38 : Receipt ⟨⟨(263/200),(713/400)⟩,⟨0,(1/4)⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,22,(1987/5000),(419/1000),0⟩ (by decide +kernel)

theorem r39 : Receipt ⟨⟨(263/200),(713/400)⟩,⟨(1/4),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,29,(1987/5000),(74/125),0⟩ (by decide +kernel)

theorem r37 : Receipt ⟨⟨(263/200),(713/400)⟩,⟨0,(1/2)⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (1/4) r38 r39 (by decide +kernel) (by decide +kernel)

theorem r41 : Receipt ⟨⟨(713/400),(9/4)⟩,⟨0,(1/4)⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,24,(323/1000),(419/1000),0⟩ (by decide +kernel)

theorem r42 : Receipt ⟨⟨(713/400),(9/4)⟩,⟨(1/4),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨16,15,(323/1000),(74/125),0⟩ (by decide +kernel)

theorem r40 : Receipt ⟨⟨(713/400),(9/4)⟩,⟨0,(1/2)⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (1/4) r41 r42 (by decide +kernel) (by decide +kernel)

theorem r36 : Receipt ⟨⟨(263/200),(9/4)⟩,⟨0,(1/2)⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (713/400) r37 r40 (by decide +kernel) (by decide +kernel)

theorem r44 : Receipt ⟨⟨(263/200),(9/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,31,(323/1000),(29/40),-1⟩ (by decide +kernel)

theorem r46 : Receipt ⟨⟨(263/200),(9/4)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,31,(323/1000),(783/1000),-1⟩ (by decide +kernel)

theorem r48 : Receipt ⟨⟨(263/200),(9/4)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,31,(323/1000),(811/1000),-1⟩ (by decide +kernel)

theorem r50 : Receipt ⟨⟨(263/200),(9/4)⟩,⟨(15/16),(31/32)⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,31,(323/1000),(103/125),-1⟩ (by decide +kernel)

theorem r51 : Receipt ⟨⟨(263/200),(9/4)⟩,⟨(31/32),1⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,127,(323/1000),(837/1000),1024⟩ (by decide +kernel)

theorem r49 : Receipt ⟨⟨(263/200),(9/4)⟩,⟨(15/16),1⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (31/32) r50 r51 (by decide +kernel) (by decide +kernel)

theorem r47 : Receipt ⟨⟨(263/200),(9/4)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (15/16) r48 r49 (by decide +kernel) (by decide +kernel)

theorem r45 : Receipt ⟨⟨(263/200),(9/4)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (7/8) r46 r47 (by decide +kernel) (by decide +kernel)

theorem r43 : Receipt ⟨⟨(263/200),(9/4)⟩,⟨(1/2),1⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (3/4) r44 r45 (by decide +kernel) (by decide +kernel)

theorem r35 : Receipt ⟨⟨(263/200),(9/4)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (1/2) r36 r43 (by decide +kernel) (by decide +kernel)

theorem r1 : Receipt ⟨⟨(19/50),(9/4)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨2000,3500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (263/200) r2 r35 (by decide +kernel) (by decide +kernel)

end Borcea.MediumShape.Band2000
