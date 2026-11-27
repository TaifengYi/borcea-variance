import Borcea.EndpointMediumReceipts

namespace Borcea.MediumShape.Band500

theorem r15 : Receipt ⟨⟨(19/50),(20461/50000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (9381/10000) (by decide +kernel) (by decide +kernel)

theorem r19 : Receipt ⟨⟨(19/50),(39461/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨500,563⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,128,(9519/10000),(163/250),32⟩ (by decide +kernel)

theorem r20 : Receipt ⟨⟨(39461/100000),(20461/50000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨500,563⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,64,(9477/10000),(163/250),32⟩ (by decide +kernel)

theorem r18 : Receipt ⟨⟨(19/50),(20461/50000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨500,563⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (39461/100000) r19 r20 (by decide +kernel) (by decide +kernel)

theorem r21 : Receipt ⟨⟨(19/50),(20461/50000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨563,625⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,128,(9477/10000),(163/250),32⟩ (by decide +kernel)

theorem r17 : Receipt ⟨⟨(19/50),(20461/50000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 563 r18 r21 (by decide +kernel) (by decide +kernel)

theorem r23 : Receipt ⟨⟨(19/50),(20461/50000)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨500,563⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,128,(9381/10000),(719/1000),24⟩ (by decide +kernel)

theorem r24 : Receipt ⟨⟨(19/50),(20461/50000)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨563,625⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,64,(9381/10000),(719/1000),32⟩ (by decide +kernel)

theorem r22 : Receipt ⟨⟨(19/50),(20461/50000)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 563 r23 r24 (by decide +kernel) (by decide +kernel)

theorem r16 : Receipt ⟨⟨(19/50),(20461/50000)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r17 r22 (by decide +kernel) (by decide +kernel)

theorem r14 : Receipt ⟨⟨(19/50),(20461/50000)⟩,⟨(3/4),1⟩,⟨(1/6),(25833/100000)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (7/8) r15 r16 (by decide +kernel) (by decide +kernel)

theorem r27 : Receipt ⟨⟨(20461/50000),(10961/25000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (2347/2500) (by decide +kernel) (by decide +kernel)

theorem r29 : Receipt ⟨⟨(20461/50000),(10961/25000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨500,563⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,128,(2347/2500),(163/250),32⟩ (by decide +kernel)

theorem r30 : Receipt ⟨⟨(20461/50000),(10961/25000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨563,625⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,64,(2347/2500),(163/250),48⟩ (by decide +kernel)

theorem r28 : Receipt ⟨⟨(20461/50000),(10961/25000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 563 r29 r30 (by decide +kernel) (by decide +kernel)

theorem r26 : Receipt ⟨⟨(20461/50000),(10961/25000)⟩,⟨(3/4),1⟩,⟨(1/6),(17/80)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (7/8) r27 r28 (by decide +kernel) (by decide +kernel)

theorem r31 : Receipt ⟨⟨(20461/50000),(10961/25000)⟩,⟨(3/4),1⟩,⟨(17/80),(25833/100000)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,128,(9279/10000),(719/1000),32⟩ (by decide +kernel)

theorem r25 : Receipt ⟨⟨(20461/50000),(10961/25000)⟩,⟨(3/4),1⟩,⟨(1/6),(25833/100000)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r26 r31 (by decide +kernel) (by decide +kernel)

theorem r13 : Receipt ⟨⟨(19/50),(10961/25000)⟩,⟨(3/4),1⟩,⟨(1/6),(25833/100000)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (20461/50000) r14 r25 (by decide +kernel) (by decide +kernel)

theorem r34 : Receipt ⟨⟨(19/50),(20461/50000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨625,750⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (9381/10000) (by decide +kernel) (by decide +kernel)

theorem r36 : Receipt ⟨⟨(19/50),(20461/50000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨625,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,64,(9477/10000),(163/250),48⟩ (by decide +kernel)

theorem r37 : Receipt ⟨⟨(19/50),(20461/50000)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨625,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,64,(9381/10000),(719/1000),32⟩ (by decide +kernel)

theorem r35 : Receipt ⟨⟨(19/50),(20461/50000)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨625,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r36 r37 (by decide +kernel) (by decide +kernel)

theorem r33 : Receipt ⟨⟨(19/50),(20461/50000)⟩,⟨(3/4),1⟩,⟨(1/6),(25833/100000)⟩,⟨625,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (7/8) r34 r35 (by decide +kernel) (by decide +kernel)

theorem r38 : Receipt ⟨⟨(20461/50000),(10961/25000)⟩,⟨(3/4),1⟩,⟨(1/6),(25833/100000)⟩,⟨625,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,128,(9279/10000),(719/1000),48⟩ (by decide +kernel)

theorem r32 : Receipt ⟨⟨(19/50),(10961/25000)⟩,⟨(3/4),1⟩,⟨(1/6),(25833/100000)⟩,⟨625,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (20461/50000) r33 r38 (by decide +kernel) (by decide +kernel)

theorem r12 : Receipt ⟨⟨(19/50),(10961/25000)⟩,⟨(3/4),1⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 625 r13 r32 (by decide +kernel) (by decide +kernel)

theorem r41 : Receipt ⟨⟨(19/50),(10961/25000)⟩,⟨(3/4),(13/16)⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (4539/5000) (by decide +kernel) (by decide +kernel)

theorem r44 : Receipt ⟨⟨(19/50),(20461/50000)⟩,⟨(13/16),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,42,(9203/10000),(783/1000),-1⟩ (by decide +kernel)

theorem r45 : Receipt ⟨⟨(20461/50000),(10961/25000)⟩,⟨(13/16),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,44,(4539/5000),(783/1000),-1⟩ (by decide +kernel)

theorem r43 : Receipt ⟨⟨(19/50),(10961/25000)⟩,⟨(13/16),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (20461/50000) r44 r45 (by decide +kernel) (by decide +kernel)

theorem r46 : Receipt ⟨⟨(19/50),(10961/25000)⟩,⟨(13/16),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨625,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,44,(4539/5000),(783/1000),-1⟩ (by decide +kernel)

theorem r42 : Receipt ⟨⟨(19/50),(10961/25000)⟩,⟨(13/16),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 625 r43 r46 (by decide +kernel) (by decide +kernel)

theorem r40 : Receipt ⟨⟨(19/50),(10961/25000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (13/16) r41 r42 (by decide +kernel) (by decide +kernel)

theorem r48 : Receipt ⟨⟨(19/50),(10961/25000)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨0,(1/2)⟩⟩ :=
  Receipt.leaf _ ⟨64,60,(4539/5000),(837/1000),24⟩ (by decide +kernel)

theorem r52 : Receipt ⟨⟨(19/50),(20461/50000)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨500,625⟩,⟨(1/2),1⟩⟩ :=
  Receipt.leaf _ ⟨64,45,(9203/10000),(811/1000),-1⟩ (by decide +kernel)

theorem r53 : Receipt ⟨⟨(20461/50000),(10961/25000)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨500,625⟩,⟨(1/2),1⟩⟩ :=
  Receipt.leaf _ ⟨64,47,(4539/5000),(811/1000),-1⟩ (by decide +kernel)

theorem r51 : Receipt ⟨⟨(19/50),(10961/25000)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨500,625⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .radius (20461/50000) r52 r53 (by decide +kernel) (by decide +kernel)

theorem r56 : Receipt ⟨⟨(19/50),(20461/50000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨500,625⟩,⟨(1/2),1⟩⟩ :=
  Receipt.leaf _ ⟨64,64,(929/1000),(39/50),24⟩ (by decide +kernel)

theorem r57 : Receipt ⟨⟨(19/50),(20461/50000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨500,625⟩,⟨(1/2),1⟩⟩ :=
  Receipt.leaf _ ⟨128,124,(9203/10000),(837/1000),16⟩ (by decide +kernel)

theorem r55 : Receipt ⟨⟨(19/50),(20461/50000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(7/20)⟩,⟨500,625⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .ratio (30417/100000) r56 r57 (by decide +kernel) (by decide +kernel)

theorem r58 : Receipt ⟨⟨(20461/50000),(10961/25000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(7/20)⟩,⟨500,625⟩,⟨(1/2),1⟩⟩ :=
  Receipt.leaf _ ⟨128,126,(4539/5000),(837/1000),24⟩ (by decide +kernel)

theorem r54 : Receipt ⟨⟨(19/50),(10961/25000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(7/20)⟩,⟨500,625⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .radius (20461/50000) r55 r58 (by decide +kernel) (by decide +kernel)

theorem r50 : Receipt ⟨⟨(19/50),(10961/25000)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨500,625⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .second (15/16) r51 r54 (by decide +kernel) (by decide +kernel)

theorem r60 : Receipt ⟨⟨(19/50),(20461/50000)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨625,750⟩,⟨(1/2),1⟩⟩ :=
  Receipt.leaf _ ⟨128,127,(9203/10000),(837/1000),24⟩ (by decide +kernel)

theorem r61 : Receipt ⟨⟨(20461/50000),(10961/25000)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨625,750⟩,⟨(1/2),1⟩⟩ :=
  Receipt.leaf _ ⟨64,63,(4539/5000),(837/1000),32⟩ (by decide +kernel)

theorem r59 : Receipt ⟨⟨(19/50),(10961/25000)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨625,750⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .radius (20461/50000) r60 r61 (by decide +kernel) (by decide +kernel)

theorem r49 : Receipt ⟨⟨(19/50),(10961/25000)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .degree 625 r50 r59 (by decide +kernel) (by decide +kernel)

theorem r47 : Receipt ⟨⟨(19/50),(10961/25000)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .angle (1/2) r48 r49 (by decide +kernel) (by decide +kernel)

theorem r39 : Receipt ⟨⟨(19/50),(10961/25000)⟩,⟨(3/4),1⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (7/8) r40 r47 (by decide +kernel) (by decide +kernel)

theorem r11 : Receipt ⟨⟨(19/50),(10961/25000)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r12 r39 (by decide +kernel) (by decide +kernel)

end Borcea.MediumShape.Band500
