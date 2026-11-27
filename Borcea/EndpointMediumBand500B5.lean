import Borcea.EndpointMediumReceipts

namespace Borcea.MediumShape.Band500

theorem r77 : Receipt ⟨⟨(10961/25000),(23383/50000)⟩,⟨(3/4),1⟩,⟨(1/6),(17/80)⟩,⟨500,563⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,64,(929/1000),(163/250),48⟩ (by decide +kernel)

theorem r78 : Receipt ⟨⟨(10961/25000),(23383/50000)⟩,⟨(3/4),1⟩,⟨(1/6),(17/80)⟩,⟨563,625⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,64,(929/1000),(163/250),48⟩ (by decide +kernel)

theorem r76 : Receipt ⟨⟨(10961/25000),(23383/50000)⟩,⟨(3/4),1⟩,⟨(1/6),(17/80)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 563 r77 r78 (by decide +kernel) (by decide +kernel)

theorem r79 : Receipt ⟨⟨(23383/50000),(6211/12500)⟩,⟨(3/4),1⟩,⟨(1/6),(17/80)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,128,(1837/2000),(163/250),48⟩ (by decide +kernel)

theorem r75 : Receipt ⟨⟨(10961/25000),(6211/12500)⟩,⟨(3/4),1⟩,⟨(1/6),(17/80)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (23383/50000) r76 r79 (by decide +kernel) (by decide +kernel)

theorem r81 : Receipt ⟨⟨(10961/25000),(23383/50000)⟩,⟨(3/4),1⟩,⟨(17/80),(25833/100000)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,64,(573/625),(719/1000),32⟩ (by decide +kernel)

theorem r82 : Receipt ⟨⟨(23383/50000),(6211/12500)⟩,⟨(3/4),1⟩,⟨(17/80),(25833/100000)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,64,(181/200),(719/1000),48⟩ (by decide +kernel)

theorem r80 : Receipt ⟨⟨(10961/25000),(6211/12500)⟩,⟨(3/4),1⟩,⟨(17/80),(25833/100000)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (23383/50000) r81 r82 (by decide +kernel) (by decide +kernel)

theorem r74 : Receipt ⟨⟨(10961/25000),(6211/12500)⟩,⟨(3/4),1⟩,⟨(1/6),(25833/100000)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r75 r80 (by decide +kernel) (by decide +kernel)

theorem r84 : Receipt ⟨⟨(10961/25000),(6211/12500)⟩,⟨(3/4),1⟩,⟨(1/6),(17/80)⟩,⟨625,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,128,(1837/2000),(163/250),64⟩ (by decide +kernel)

theorem r85 : Receipt ⟨⟨(10961/25000),(6211/12500)⟩,⟨(3/4),1⟩,⟨(17/80),(25833/100000)⟩,⟨625,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,64,(181/200),(719/1000),64⟩ (by decide +kernel)

theorem r83 : Receipt ⟨⟨(10961/25000),(6211/12500)⟩,⟨(3/4),1⟩,⟨(1/6),(25833/100000)⟩,⟨625,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r84 r85 (by decide +kernel) (by decide +kernel)

theorem r73 : Receipt ⟨⟨(10961/25000),(6211/12500)⟩,⟨(3/4),1⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 625 r74 r83 (by decide +kernel) (by decide +kernel)

theorem r88 : Receipt ⟨⟨(10961/25000),(6211/12500)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,93,(8807/10000),(783/1000),-1⟩ (by decide +kernel)

theorem r89 : Receipt ⟨⟨(10961/25000),(6211/12500)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨625,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,24,(8807/10000),(783/1000),-1⟩ (by decide +kernel)

theorem r87 : Receipt ⟨⟨(10961/25000),(6211/12500)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 625 r88 r89 (by decide +kernel) (by decide +kernel)

theorem r92 : Receipt ⟨⟨(10961/25000),(6211/12500)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,49,(8807/10000),(811/1000),-1⟩ (by decide +kernel)

theorem r93 : Receipt ⟨⟨(10961/25000),(6211/12500)⟩,⟨(15/16),1⟩,⟨(25833/100000),(7/20)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,127,(8807/10000),(837/1000),24⟩ (by decide +kernel)

theorem r91 : Receipt ⟨⟨(10961/25000),(6211/12500)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (15/16) r92 r93 (by decide +kernel) (by decide +kernel)

theorem r94 : Receipt ⟨⟨(10961/25000),(6211/12500)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨625,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,64,(8807/10000),(837/1000),32⟩ (by decide +kernel)

theorem r90 : Receipt ⟨⟨(10961/25000),(6211/12500)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 625 r91 r94 (by decide +kernel) (by decide +kernel)

theorem r86 : Receipt ⟨⟨(10961/25000),(6211/12500)⟩,⟨(3/4),1⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (7/8) r87 r90 (by decide +kernel) (by decide +kernel)

theorem r72 : Receipt ⟨⟨(10961/25000),(6211/12500)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r73 r86 (by decide +kernel) (by decide +kernel)

theorem r97 : Receipt ⟨⟨(10961/25000),(6211/12500)⟩,⟨(3/4),1⟩,⟨(1/6),(17/80)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,64,(1837/2000),(163/250),96⟩ (by decide +kernel)

theorem r98 : Receipt ⟨⟨(10961/25000),(6211/12500)⟩,⟨(3/4),1⟩,⟨(17/80),(25833/100000)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,32,(181/200),(719/1000),64⟩ (by decide +kernel)

theorem r96 : Receipt ⟨⟨(10961/25000),(6211/12500)⟩,⟨(3/4),1⟩,⟨(1/6),(25833/100000)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r97 r98 (by decide +kernel) (by decide +kernel)

theorem r99 : Receipt ⟨⟨(10961/25000),(6211/12500)⟩,⟨(3/4),1⟩,⟨(25833/100000),(7/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,64,(8807/10000),(837/1000),48⟩ (by decide +kernel)

theorem r95 : Receipt ⟨⟨(10961/25000),(6211/12500)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r96 r99 (by decide +kernel) (by decide +kernel)

theorem r71 : Receipt ⟨⟨(10961/25000),(6211/12500)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 750 r72 r95 (by decide +kernel) (by decide +kernel)

end Borcea.MediumShape.Band500
