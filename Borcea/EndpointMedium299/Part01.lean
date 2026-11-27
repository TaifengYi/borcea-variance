import Borcea.EndpointMedium299.Prices01
import Borcea.EndpointMediumLightBridge
import Borcea.EndpointMediumWindowCover
import Borcea.EndpointMediumBand299B6
import Borcea.EndpointMediumBand299B7
import Borcea.EndpointMediumBand299B8

namespace Borcea.MediumShape.Full299

set_option maxRecDepth 100000

theorem r11 : WindowCover (1/2) 399 ⟨⟨(2/5),(22891/50000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.below _ (by decide +kernel)

theorem r105 : Receipt ⟨⟨(22891/50000),(51563/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (48673/100000) Borcea.MediumShape.Band299.r106 Borcea.MediumShape.Band299.r147 (by decide +kernel) (by decide +kernel)

theorem r104 : Receipt ⟨⟨(22891/50000),(51563/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 400 r105 Borcea.MediumShape.Band299.r182 (by decide +kernel) (by decide +kernel)

theorem r10 : WindowCover (1/2) 399 ⟨⟨(2/5),(51563/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .radius (22891/50000) r11 (WindowCover.known r104) (by decide +kernel) (by decide +kernel)

theorem r202 : WindowCover (1/2) 399 ⟨⟨(2/5),(22891/50000)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.below _ (by decide +kernel)

theorem r1468 : WindowCover (1/2) 399 ⟨⟨(22891/50000),(48673/100000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  WindowCover.below _ (by decide +kernel)

theorem cell1515 : Receipt ⟨⟨(48673/100000),(25059/50000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(48673/100000),(25059/50000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ ⟨128,103,(4621/5000),(597/1000),-1⟩ 666242670466759 Borcea.HighDrift.Light.Remaining299.n1515 (by decide +kernel)

theorem cell1516 : Receipt ⟨⟨(25059/50000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(25059/50000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ ⟨128,105,(919/1000),(597/1000),-1⟩ 605945781238026 Borcea.HighDrift.Light.Remaining299.n1516 (by decide +kernel)

theorem r1514 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (25059/50000) cell1515 cell1516 (by decide +kernel) (by decide +kernel)

theorem cell1517 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(9479/50000),(17/80)⟩,⟨299,325⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(9479/50000),(17/80)⟩,⟨299,325⟩,⟨0,1⟩⟩ ⟨128,103,(4557/5000),(79/125),-1⟩ 637214835858840 Borcea.HighDrift.Light.Remaining299.n1517 (by decide +kernel)

theorem r1513 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(17/80)⟩,⟨299,325⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (9479/50000) r1514 cell1517 (by decide +kernel) (by decide +kernel)

theorem cell1519 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(9479/50000)⟩,⟨325,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(9479/50000)⟩,⟨325,350⟩,⟨0,1⟩⟩ ⟨128,104,(919/1000),(597/1000),-1⟩ 575262676756838 Borcea.HighDrift.Light.Remaining299.n1519 (by decide +kernel)

theorem cell1520 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(9479/50000),(17/80)⟩,⟨325,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(9479/50000),(17/80)⟩,⟨325,350⟩,⟨0,1⟩⟩ ⟨64,51,(4557/5000),(79/125),-1⟩ 36230142008287 Borcea.HighDrift.Light.Remaining299.n1520 (by decide +kernel)

theorem r1518 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(17/80)⟩,⟨325,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (9479/50000) cell1519 cell1520 (by decide +kernel) (by decide +kernel)

theorem r1512 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 325 r1513 r1518 (by decide +kernel) (by decide +kernel)

theorem cell1522 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,325⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,325⟩,⟨0,1⟩⟩ ⟨128,100,(8971/10000),(87/125),-1⟩ 624137667517521 Borcea.HighDrift.Light.Remaining299.n1522 (by decide +kernel)

theorem cell1523 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(17/80),(25833/100000)⟩,⟨325,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(17/80),(25833/100000)⟩,⟨325,350⟩,⟨0,1⟩⟩ ⟨64,50,(8971/10000),(87/125),-1⟩ 35653735621682 Borcea.HighDrift.Light.Remaining299.n1523 (by decide +kernel)

theorem r1521 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 325 cell1522 cell1523 (by decide +kernel) (by decide +kernel)

theorem r1511 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r1512 r1521 (by decide +kernel) (by decide +kernel)

theorem cell1526 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(9479/50000)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(9479/50000)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨128,104,(919/1000),(597/1000),-1⟩ 494486403583548 Borcea.HighDrift.Light.Remaining299.n1526 (by decide +kernel)

theorem cell1527 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(9479/50000),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(9479/50000),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨64,51,(4557/5000),(79/125),-1⟩ 30900933310990 Borcea.HighDrift.Light.Remaining299.n1527 (by decide +kernel)

theorem r1525 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (9479/50000) cell1526 cell1527 (by decide +kernel) (by decide +kernel)

theorem cell1528 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨64,50,(8971/10000),(87/125),-1⟩ 30294087195158 Borcea.HighDrift.Light.Remaining299.n1528 (by decide +kernel)

theorem r1524 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r1525 cell1528 (by decide +kernel) (by decide +kernel)

theorem r1510 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 350 r1511 r1524 (by decide +kernel) (by decide +kernel)

theorem cell1530 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ :=
  counted_leaf ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ ⟨16,13,(2179/2500),(811/1000),-1⟩ 96431679747 Borcea.HighDrift.Light.Remaining299.n1530 (by decide +kernel)

theorem cell1533 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ ⟨128,100,(8839/10000),(189/250),-1⟩ 543029836988200 Borcea.HighDrift.Light.Remaining299.n1533 (by decide +kernel)

theorem cell1534 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(30417/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(30417/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ ⟨64,50,(2179/2500),(811/1000),-1⟩ 32570367008572 Borcea.HighDrift.Light.Remaining299.n1534 (by decide +kernel)

theorem r1532 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .ratio (30417/100000) cell1533 cell1534 (by decide +kernel) (by decide +kernel)

theorem cell1535 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ ⟨64,50,(2179/2500),(811/1000),-1⟩ 28951467219295 Borcea.HighDrift.Light.Remaining299.n1535 (by decide +kernel)

theorem r1531 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .degree 350 r1532 cell1535 (by decide +kernel) (by decide +kernel)

theorem r1529 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .angle (1/2) cell1530 r1531 (by decide +kernel) (by decide +kernel)

theorem r1509 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r1510 r1529 (by decide +kernel) (by decide +kernel)

theorem r1467 : WindowCover (1/2) 399 ⟨⟨(22891/50000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .radius (48673/100000) r1468 (WindowCover.known r1509) (by decide +kernel) (by decide +kernel)

theorem r1539 : WindowCover (1/2) 399 ⟨⟨(22891/50000),(48673/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  WindowCover.below _ (by decide +kernel)

theorem cell1572 : Receipt ⟨⟨(48673/100000),(25059/50000)⟩,⟨(15/16),1⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(48673/100000),(25059/50000)⟩,⟨(15/16),1⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ ⟨128,128,(4621/5000),(77/125),24⟩ 585978956505140 Borcea.HighDrift.Light.Remaining299.n1572 (by decide +kernel)

theorem cell1573 : Receipt ⟨⟨(25059/50000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(25059/50000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ ⟨64,64,(919/1000),(77/125),32⟩ 35943141163710 Borcea.HighDrift.Light.Remaining299.n1573 (by decide +kernel)

theorem r1571 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (25059/50000) cell1572 cell1573 (by decide +kernel) (by decide +kernel)

theorem cell1574 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(9479/50000),(17/80)⟩,⟨299,325⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(9479/50000),(17/80)⟩,⟨299,325⟩,⟨0,1⟩⟩ ⟨128,128,(4557/5000),(163/250),24⟩ 560624902119115 Borcea.HighDrift.Light.Remaining299.n1574 (by decide +kernel)

theorem r1570 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨299,325⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (9479/50000) r1571 cell1574 (by decide +kernel) (by decide +kernel)

theorem cell1575 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨325,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨325,350⟩,⟨0,1⟩⟩ ⟨128,128,(4557/5000),(163/250),32⟩ 543872808194661 Borcea.HighDrift.Light.Remaining299.n1575 (by decide +kernel)

theorem r1569 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 325 r1570 cell1575 (by decide +kernel) (by decide +kernel)

theorem cell1577 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(17/80),(25833/100000)⟩,⟨299,325⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(17/80),(25833/100000)⟩,⟨299,325⟩,⟨0,1⟩⟩ ⟨128,128,(8971/10000),(719/1000),24⟩ 587985871754909 Borcea.HighDrift.Light.Remaining299.n1577 (by decide +kernel)

theorem cell1578 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(17/80),(25833/100000)⟩,⟨325,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(17/80),(25833/100000)⟩,⟨325,350⟩,⟨0,1⟩⟩ ⟨64,64,(8971/10000),(719/1000),24⟩ 33195995782824 Borcea.HighDrift.Light.Remaining299.n1578 (by decide +kernel)

end Borcea.MediumShape.Full299
