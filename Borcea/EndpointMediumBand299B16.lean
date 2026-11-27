import Borcea.EndpointMediumReceipts

namespace Borcea.MediumShape.Band299

theorem r400 : Receipt ⟨⟨(2/5),(20723/50000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,91,(4731/5000),(79/125),-1⟩ (by decide +kernel)

theorem r401 : Receipt ⟨⟨(20723/50000),(42891/100000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,93,(4709/5000),(79/125),-1⟩ (by decide +kernel)

theorem r399 : Receipt ⟨⟨(2/5),(42891/100000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (20723/50000) r400 r401 (by decide +kernel) (by decide +kernel)

theorem r402 : Receipt ⟨⟨(2/5),(42891/100000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(17/80)⟩,⟨450,500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,92,(4709/5000),(79/125),-1⟩ (by decide +kernel)

theorem r398 : Receipt ⟨⟨(2/5),(42891/100000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 450 r399 r402 (by decide +kernel) (by decide +kernel)

theorem r404 : Receipt ⟨⟨(2/5),(42891/100000)⟩,⟨(7/8),(15/16)⟩,⟨(17/80),(25833/100000)⟩,⟨400,450⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,92,(9313/10000),(87/125),-1⟩ (by decide +kernel)

theorem r405 : Receipt ⟨⟨(2/5),(42891/100000)⟩,⟨(7/8),(15/16)⟩,⟨(17/80),(25833/100000)⟩,⟨450,500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,46,(9313/10000),(87/125),-1⟩ (by decide +kernel)

theorem r403 : Receipt ⟨⟨(2/5),(42891/100000)⟩,⟨(7/8),(15/16)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 450 r404 r405 (by decide +kernel) (by decide +kernel)

theorem r397 : Receipt ⟨⟨(2/5),(42891/100000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r398 r403 (by decide +kernel) (by decide +kernel)

theorem r409 : Receipt ⟨⟨(42891/100000),(44337/100000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,94,(2343/2500),(79/125),-1⟩ (by decide +kernel)

theorem r410 : Receipt ⟨⟨(44337/100000),(22891/50000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,48,(2331/2500),(79/125),-1⟩ (by decide +kernel)

theorem r408 : Receipt ⟨⟨(42891/100000),(22891/50000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (44337/100000) r409 r410 (by decide +kernel) (by decide +kernel)

theorem r411 : Receipt ⟨⟨(42891/100000),(22891/50000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(17/80)⟩,⟨450,500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨64,48,(2331/2500),(79/125),-1⟩ (by decide +kernel)

theorem r407 : Receipt ⟨⟨(42891/100000),(22891/50000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 450 r408 r411 (by decide +kernel) (by decide +kernel)

theorem r412 : Receipt ⟨⟨(42891/100000),(22891/50000)⟩,⟨(7/8),(15/16)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.leaf _ ⟨128,95,(4603/5000),(87/125),-1⟩ (by decide +kernel)

theorem r406 : Receipt ⟨⟨(42891/100000),(22891/50000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r407 r412 (by decide +kernel) (by decide +kernel)

theorem r396 : Receipt ⟨⟨(2/5),(22891/50000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (42891/100000) r397 r406 (by decide +kernel) (by decide +kernel)

theorem r414 : Receipt ⟨⟨(2/5),(22891/50000)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ :=
  Receipt.leaf _ ⟨16,12,(8991/10000),(811/1000),-1⟩ (by decide +kernel)

theorem r417 : Receipt ⟨⟨(2/5),(42891/100000)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩ :=
  Receipt.leaf _ ⟨128,92,(114/125),(811/1000),-1⟩ (by decide +kernel)

theorem r418 : Receipt ⟨⟨(2/5),(42891/100000)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨450,500⟩,⟨(1/2),1⟩⟩ :=
  Receipt.leaf _ ⟨64,46,(114/125),(811/1000),-1⟩ (by decide +kernel)

theorem r416 : Receipt ⟨⟨(2/5),(42891/100000)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .degree 450 r417 r418 (by decide +kernel) (by decide +kernel)

theorem r419 : Receipt ⟨⟨(42891/100000),(22891/50000)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  Receipt.leaf _ ⟨128,96,(8991/10000),(811/1000),-1⟩ (by decide +kernel)

theorem r415 : Receipt ⟨⟨(2/5),(22891/50000)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .radius (42891/100000) r416 r419 (by decide +kernel) (by decide +kernel)

theorem r413 : Receipt ⟨⟨(2/5),(22891/50000)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .angle (1/2) r414 r415 (by decide +kernel) (by decide +kernel)

theorem r395 : Receipt ⟨⟨(2/5),(22891/50000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r396 r413 (by decide +kernel) (by decide +kernel)

end Borcea.MediumShape.Band299
