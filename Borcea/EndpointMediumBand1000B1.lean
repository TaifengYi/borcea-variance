import Borcea.EndpointMediumReceipts

namespace Borcea.MediumShape.Band1000

theorem r6 : Receipt ⟨⟨(19/50),(6211/12500)⟩,⟨0,(1/2)⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (8807/10000) (by decide +kernel) (by decide +kernel)

theorem r8 : Receipt ⟨⟨(19/50),(6211/12500)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (8807/10000) (by decide +kernel) (by decide +kernel)

theorem r13 : Receipt ⟨⟨(19/50),(10961/25000)⟩,⟨(3/4),1⟩,⟨(1/6),(17/80)⟩,⟨1000,1500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,64,(2347/2500),(163/250),96⟩ (by decide +kernel)

theorem r14 : Receipt ⟨⟨(19/50),(10961/25000)⟩,⟨(3/4),1⟩,⟨(17/80),(25833/100000)⟩,⟨1000,1500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,32,(9279/10000),(719/1000),96⟩ (by decide +kernel)

theorem r12 : Receipt ⟨⟨(19/50),(10961/25000)⟩,⟨(3/4),1⟩,⟨(1/6),(25833/100000)⟩,⟨1000,1500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r13 r14 (by decide +kernel) (by decide +kernel)

theorem r15 : Receipt ⟨⟨(19/50),(10961/25000)⟩,⟨(3/4),1⟩,⟨(1/6),(25833/100000)⟩,⟨1500,2000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,32,(9279/10000),(719/1000),128⟩ (by decide +kernel)

theorem r11 : Receipt ⟨⟨(19/50),(10961/25000)⟩,⟨(3/4),1⟩,⟨(1/6),(25833/100000)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 1500 r12 r15 (by decide +kernel) (by decide +kernel)

theorem r16 : Receipt ⟨⟨(19/50),(10961/25000)⟩,⟨(3/4),1⟩,⟨(25833/100000),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,64,(4539/5000),(837/1000),64⟩ (by decide +kernel)

theorem r10 : Receipt ⟨⟨(19/50),(10961/25000)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r11 r16 (by decide +kernel) (by decide +kernel)

theorem r19 : Receipt ⟨⟨(10961/25000),(6211/12500)⟩,⟨(3/4),1⟩,⟨(1/6),(25833/100000)⟩,⟨1000,1500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,64,(181/200),(719/1000),128⟩ (by decide +kernel)

theorem r20 : Receipt ⟨⟨(10961/25000),(6211/12500)⟩,⟨(3/4),1⟩,⟨(1/6),(25833/100000)⟩,⟨1500,2000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨16,16,(181/200),(719/1000),192⟩ (by decide +kernel)

theorem r18 : Receipt ⟨⟨(10961/25000),(6211/12500)⟩,⟨(3/4),1⟩,⟨(1/6),(25833/100000)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 1500 r19 r20 (by decide +kernel) (by decide +kernel)

theorem r21 : Receipt ⟨⟨(10961/25000),(6211/12500)⟩,⟨(3/4),1⟩,⟨(25833/100000),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,32,(8807/10000),(837/1000),96⟩ (by decide +kernel)

theorem r17 : Receipt ⟨⟨(10961/25000),(6211/12500)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r18 r21 (by decide +kernel) (by decide +kernel)

theorem r9 : Receipt ⟨⟨(19/50),(6211/12500)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (10961/25000) r10 r17 (by decide +kernel) (by decide +kernel)

theorem r7 : Receipt ⟨⟨(19/50),(6211/12500)⟩,⟨(1/2),1⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (3/4) r8 r9 (by decide +kernel) (by decide +kernel)

theorem r5 : Receipt ⟨⟨(19/50),(6211/12500)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (1/2) r6 r7 (by decide +kernel) (by decide +kernel)

theorem r23 : Receipt ⟨⟨(6211/12500),(491/800)⟩,⟨0,(1/2)⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (8209/10000) (by decide +kernel) (by decide +kernel)

theorem r27 : Receipt ⟨⟨(6211/12500),(13883/25000)⟩,⟨(1/2),1⟩,⟨(1/6),(25833/100000)⟩,⟨1000,1500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,32,(1759/2000),(719/1000),128⟩ (by decide +kernel)

theorem r28 : Receipt ⟨⟨(13883/25000),(491/800)⟩,⟨(1/2),1⟩,⟨(1/6),(25833/100000)⟩,⟨1000,1500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,32,(8519/10000),(719/1000),192⟩ (by decide +kernel)

theorem r26 : Receipt ⟨⟨(6211/12500),(491/800)⟩,⟨(1/2),1⟩,⟨(1/6),(25833/100000)⟩,⟨1000,1500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (13883/25000) r27 r28 (by decide +kernel) (by decide +kernel)

theorem r29 : Receipt ⟨⟨(6211/12500),(491/800)⟩,⟨(1/2),1⟩,⟨(1/6),(25833/100000)⟩,⟨1500,2000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,32,(8519/10000),(719/1000),256⟩ (by decide +kernel)

theorem r25 : Receipt ⟨⟨(6211/12500),(491/800)⟩,⟨(1/2),1⟩,⟨(1/6),(25833/100000)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 1500 r26 r29 (by decide +kernel) (by decide +kernel)

theorem r30 : Receipt ⟨⟨(6211/12500),(491/800)⟩,⟨(1/2),1⟩,⟨(25833/100000),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,64,(8209/10000),(837/1000),128⟩ (by decide +kernel)

theorem r24 : Receipt ⟨⟨(6211/12500),(491/800)⟩,⟨(1/2),1⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r25 r30 (by decide +kernel) (by decide +kernel)

theorem r22 : Receipt ⟨⟨(6211/12500),(491/800)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (1/2) r23 r24 (by decide +kernel) (by decide +kernel)

theorem r4 : Receipt ⟨⟨(19/50),(491/800)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (6211/12500) r5 r22 (by decide +kernel) (by decide +kernel)

theorem r34 : Receipt ⟨⟨(491/800),(73063/100000)⟩,⟨0,(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (3967/5000) (by decide +kernel) (by decide +kernel)

theorem r36 : Receipt ⟨⟨(491/800),(73063/100000)⟩,⟨(1/2),1⟩,⟨(1/6),(25833/100000)⟩,⟨1000,1500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,64,(3967/5000),(719/1000),192⟩ (by decide +kernel)

theorem r37 : Receipt ⟨⟨(491/800),(73063/100000)⟩,⟨(1/2),1⟩,⟨(1/6),(25833/100000)⟩,⟨1500,2000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,32,(3967/5000),(719/1000),256⟩ (by decide +kernel)

theorem r35 : Receipt ⟨⟨(491/800),(73063/100000)⟩,⟨(1/2),1⟩,⟨(1/6),(25833/100000)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 1500 r36 r37 (by decide +kernel) (by decide +kernel)

theorem r33 : Receipt ⟨⟨(491/800),(73063/100000)⟩,⟨0,1⟩,⟨(1/6),(25833/100000)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (1/2) r34 r35 (by decide +kernel) (by decide +kernel)

theorem r38 : Receipt ⟨⟨(491/800),(73063/100000)⟩,⟨0,1⟩,⟨(25833/100000),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,32,(3793/5000),(837/1000),192⟩ (by decide +kernel)

theorem r32 : Receipt ⟨⟨(491/800),(73063/100000)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r33 r38 (by decide +kernel) (by decide +kernel)

theorem r41 : Receipt ⟨⟨(73063/100000),(339/400)⟩,⟨0,(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (3673/5000) (by decide +kernel) (by decide +kernel)

theorem r43 : Receipt ⟨⟨(73063/100000),(339/400)⟩,⟨(1/2),1⟩,⟨(1/6),(25833/100000)⟩,⟨1000,1500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,63,(3673/5000),(719/1000),256⟩ (by decide +kernel)

theorem r44 : Receipt ⟨⟨(73063/100000),(339/400)⟩,⟨(1/2),1⟩,⟨(1/6),(25833/100000)⟩,⟨1500,2000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,32,(3673/5000),(719/1000),512⟩ (by decide +kernel)

theorem r42 : Receipt ⟨⟨(73063/100000),(339/400)⟩,⟨(1/2),1⟩,⟨(1/6),(25833/100000)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 1500 r43 r44 (by decide +kernel) (by decide +kernel)

theorem r40 : Receipt ⟨⟨(73063/100000),(339/400)⟩,⟨0,1⟩,⟨(1/6),(25833/100000)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (1/2) r41 r42 (by decide +kernel) (by decide +kernel)

theorem r45 : Receipt ⟨⟨(73063/100000),(339/400)⟩,⟨0,1⟩,⟨(25833/100000),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,32,(1747/2500),(837/1000),256⟩ (by decide +kernel)

theorem r39 : Receipt ⟨⟨(73063/100000),(339/400)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r40 r45 (by decide +kernel) (by decide +kernel)

theorem r31 : Receipt ⟨⟨(491/800),(339/400)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (73063/100000) r32 r39 (by decide +kernel) (by decide +kernel)

theorem r3 : Receipt ⟨⟨(19/50),(339/400)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨1000,2000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (491/800) r4 r31 (by decide +kernel) (by decide +kernel)

end Borcea.MediumShape.Band1000
