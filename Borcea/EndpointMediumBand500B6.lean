import Borcea.EndpointMediumReceipts

namespace Borcea.MediumShape.Band500

theorem r104 : Receipt ⟨⟨(6211/12500),(13883/25000)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (1759/2000) (by decide +kernel) (by decide +kernel)

theorem r108 : Receipt ⟨⟨(6211/12500),(5261/10000)⟩,⟨(3/4),1⟩,⟨(1/6),(17/80)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,64,(9073/10000),(163/250),64⟩ (by decide +kernel)

theorem r109 : Receipt ⟨⟨(5261/10000),(13883/25000)⟩,⟨(3/4),1⟩,⟨(1/6),(17/80)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,64,(4477/5000),(163/250),64⟩ (by decide +kernel)

theorem r107 : Receipt ⟨⟨(6211/12500),(13883/25000)⟩,⟨(3/4),1⟩,⟨(1/6),(17/80)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (5261/10000) r108 r109 (by decide +kernel) (by decide +kernel)

theorem r110 : Receipt ⟨⟨(6211/12500),(13883/25000)⟩,⟨(3/4),1⟩,⟨(17/80),(25833/100000)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,128,(1759/2000),(719/1000),48⟩ (by decide +kernel)

theorem r106 : Receipt ⟨⟨(6211/12500),(13883/25000)⟩,⟨(3/4),1⟩,⟨(1/6),(25833/100000)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r107 r110 (by decide +kernel) (by decide +kernel)

theorem r112 : Receipt ⟨⟨(6211/12500),(13883/25000)⟩,⟨(3/4),1⟩,⟨(1/6),(17/80)⟩,⟨625,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,64,(4477/5000),(163/250),96⟩ (by decide +kernel)

theorem r113 : Receipt ⟨⟨(6211/12500),(13883/25000)⟩,⟨(3/4),1⟩,⟨(17/80),(25833/100000)⟩,⟨625,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,32,(1759/2000),(719/1000),64⟩ (by decide +kernel)

theorem r111 : Receipt ⟨⟨(6211/12500),(13883/25000)⟩,⟨(3/4),1⟩,⟨(1/6),(25833/100000)⟩,⟨625,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r112 r113 (by decide +kernel) (by decide +kernel)

theorem r105 : Receipt ⟨⟨(6211/12500),(13883/25000)⟩,⟨(3/4),1⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 625 r106 r111 (by decide +kernel) (by decide +kernel)

theorem r103 : Receipt ⟨⟨(6211/12500),(13883/25000)⟩,⟨(1/2),1⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (3/4) r104 r105 (by decide +kernel) (by decide +kernel)

theorem r116 : Receipt ⟨⟨(6211/12500),(13883/25000)⟩,⟨(1/2),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,128,(8649/10000),(39/50),48⟩ (by decide +kernel)

theorem r117 : Receipt ⟨⟨(6211/12500),(13883/25000)⟩,⟨(1/2),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨625,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,32,(8649/10000),(39/50),64⟩ (by decide +kernel)

theorem r115 : Receipt ⟨⟨(6211/12500),(13883/25000)⟩,⟨(1/2),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 625 r116 r117 (by decide +kernel) (by decide +kernel)

theorem r119 : Receipt ⟨⟨(6211/12500),(13883/25000)⟩,⟨(1/2),(3/4)⟩,⟨(30417/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,25,(1703/2000),(29/40),-1⟩ (by decide +kernel)

theorem r121 : Receipt ⟨⟨(6211/12500),(13883/25000)⟩,⟨(3/4),(7/8)⟩,⟨(30417/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,25,(1703/2000),(783/1000),-1⟩ (by decide +kernel)

theorem r122 : Receipt ⟨⟨(6211/12500),(13883/25000)⟩,⟨(7/8),1⟩,⟨(30417/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,64,(1703/2000),(837/1000),32⟩ (by decide +kernel)

theorem r120 : Receipt ⟨⟨(6211/12500),(13883/25000)⟩,⟨(3/4),1⟩,⟨(30417/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (7/8) r121 r122 (by decide +kernel) (by decide +kernel)

theorem r118 : Receipt ⟨⟨(6211/12500),(13883/25000)⟩,⟨(1/2),1⟩,⟨(30417/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (3/4) r119 r120 (by decide +kernel) (by decide +kernel)

theorem r114 : Receipt ⟨⟨(6211/12500),(13883/25000)⟩,⟨(1/2),1⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (30417/100000) r115 r118 (by decide +kernel) (by decide +kernel)

theorem r102 : Receipt ⟨⟨(6211/12500),(13883/25000)⟩,⟨(1/2),1⟩,⟨(1/6),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r103 r114 (by decide +kernel) (by decide +kernel)

theorem r126 : Receipt ⟨⟨(13883/25000),(491/800)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (8699/10000) (by decide +kernel) (by decide +kernel)

theorem r128 : Receipt ⟨⟨(13883/25000),(491/800)⟩,⟨(3/4),1⟩,⟨(1/6),(17/80)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,128,(8699/10000),(163/250),64⟩ (by decide +kernel)

theorem r129 : Receipt ⟨⟨(13883/25000),(491/800)⟩,⟨(3/4),1⟩,⟨(1/6),(17/80)⟩,⟨625,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,32,(8699/10000),(163/250),96⟩ (by decide +kernel)

theorem r127 : Receipt ⟨⟨(13883/25000),(491/800)⟩,⟨(3/4),1⟩,⟨(1/6),(17/80)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 625 r128 r129 (by decide +kernel) (by decide +kernel)

theorem r125 : Receipt ⟨⟨(13883/25000),(491/800)⟩,⟨(1/2),1⟩,⟨(1/6),(17/80)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (3/4) r126 r127 (by decide +kernel) (by decide +kernel)

theorem r131 : Receipt ⟨⟨(13883/25000),(491/800)⟩,⟨(1/2),1⟩,⟨(17/80),(25833/100000)⟩,⟨500,625⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,64,(8519/10000),(719/1000),64⟩ (by decide +kernel)

theorem r132 : Receipt ⟨⟨(13883/25000),(491/800)⟩,⟨(1/2),1⟩,⟨(17/80),(25833/100000)⟩,⟨625,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,32,(8519/10000),(719/1000),96⟩ (by decide +kernel)

theorem r130 : Receipt ⟨⟨(13883/25000),(491/800)⟩,⟨(1/2),1⟩,⟨(17/80),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 625 r131 r132 (by decide +kernel) (by decide +kernel)

theorem r124 : Receipt ⟨⟨(13883/25000),(491/800)⟩,⟨(1/2),1⟩,⟨(1/6),(25833/100000)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r125 r130 (by decide +kernel) (by decide +kernel)

theorem r134 : Receipt ⟨⟨(13883/25000),(491/800)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,50,(8209/10000),(29/40),-1⟩ (by decide +kernel)

theorem r136 : Receipt ⟨⟨(13883/25000),(491/800)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,25,(8209/10000),(783/1000),-1⟩ (by decide +kernel)

theorem r137 : Receipt ⟨⟨(13883/25000),(491/800)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,64,(8209/10000),(837/1000),48⟩ (by decide +kernel)

theorem r135 : Receipt ⟨⟨(13883/25000),(491/800)⟩,⟨(3/4),1⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (7/8) r136 r137 (by decide +kernel) (by decide +kernel)

theorem r133 : Receipt ⟨⟨(13883/25000),(491/800)⟩,⟨(1/2),1⟩,⟨(25833/100000),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (3/4) r134 r135 (by decide +kernel) (by decide +kernel)

theorem r123 : Receipt ⟨⟨(13883/25000),(491/800)⟩,⟨(1/2),1⟩,⟨(1/6),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r124 r133 (by decide +kernel) (by decide +kernel)

theorem r101 : Receipt ⟨⟨(6211/12500),(491/800)⟩,⟨(1/2),1⟩,⟨(1/6),(7/20)⟩,⟨500,750⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (13883/25000) r102 r123 (by decide +kernel) (by decide +kernel)

theorem r140 : Receipt ⟨⟨(6211/12500),(13883/25000)⟩,⟨(1/2),1⟩,⟨(1/6),(25833/100000)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,64,(1759/2000),(719/1000),96⟩ (by decide +kernel)

theorem r141 : Receipt ⟨⟨(13883/25000),(491/800)⟩,⟨(1/2),1⟩,⟨(1/6),(25833/100000)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,64,(8519/10000),(719/1000),128⟩ (by decide +kernel)

theorem r139 : Receipt ⟨⟨(6211/12500),(491/800)⟩,⟨(1/2),1⟩,⟨(1/6),(25833/100000)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (13883/25000) r140 r141 (by decide +kernel) (by decide +kernel)

theorem r143 : Receipt ⟨⟨(6211/12500),(13883/25000)⟩,⟨(1/2),1⟩,⟨(25833/100000),(7/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,32,(1703/2000),(837/1000),64⟩ (by decide +kernel)

theorem r144 : Receipt ⟨⟨(13883/25000),(491/800)⟩,⟨(1/2),1⟩,⟨(25833/100000),(7/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨32,32,(8209/10000),(837/1000),96⟩ (by decide +kernel)

theorem r142 : Receipt ⟨⟨(6211/12500),(491/800)⟩,⟨(1/2),1⟩,⟨(25833/100000),(7/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (13883/25000) r143 r144 (by decide +kernel) (by decide +kernel)

theorem r138 : Receipt ⟨⟨(6211/12500),(491/800)⟩,⟨(1/2),1⟩,⟨(1/6),(7/20)⟩,⟨750,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r139 r142 (by decide +kernel) (by decide +kernel)

theorem r100 : Receipt ⟨⟨(6211/12500),(491/800)⟩,⟨(1/2),1⟩,⟨(1/6),(7/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 750 r101 r138 (by decide +kernel) (by decide +kernel)

end Borcea.MediumShape.Band500
