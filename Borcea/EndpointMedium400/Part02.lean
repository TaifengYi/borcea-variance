import Borcea.EndpointMedium400.Prices02
import Borcea.EndpointMediumDegreeReceipt
import Borcea.EndpointMediumLightBridge
import Borcea.EndpointMedium400.Part01
import Borcea.EndpointMediumBand299B2

namespace Borcea.MediumShape.Band400

set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem cell1463 : Receipt ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩ ⟨128,123,(8991/10000),(837/1000),16⟩ 489690706240173 Borcea.HighDrift.Light.Medium400.n1463 (by decide +kernel)

theorem r1463 : DegreeReceipt 400 ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell1463

theorem cell1464 : Receipt ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨450,500⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨450,500⟩,⟨(1/2),1⟩⟩ ⟨64,62,(8991/10000),(837/1000),24⟩ 24632287602184 Borcea.HighDrift.Light.Medium400.n1464 (by decide +kernel)

theorem r1464 : DegreeReceipt 400 ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨450,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell1464

theorem r1462 : DegreeReceipt 400 ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.join _ .degree 450 r1463 r1464 (by decide +kernel) (by decide +kernel)

theorem r1460 : DegreeReceipt 400 ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.join _ .ratio (30417/100000) r1461 r1462 (by decide +kernel) (by decide +kernel)

theorem r1446 : DegreeReceipt 400 ⟨⟨(2/5),(22891/50000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.join _ .radius (42891/100000) r1447 r1460 (by decide +kernel) (by decide +kernel)

theorem r1444 : DegreeReceipt 400 ⟨⟨(2/5),(22891/50000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .angle (1/2) r1445 r1446 (by decide +kernel) (by decide +kernel)

theorem r1422 : DegreeReceipt 400 ⟨⟨(2/5),(22891/50000)⟩,⟨(15/16),1⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r1423 r1444 (by decide +kernel) (by decide +kernel)

theorem r420 : DegreeReceipt 400 ⟨⟨(2/5),(22891/50000)⟩,⟨(15/16),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r1422 (by decide +kernel) (by decide +kernel)

theorem r202 : DegreeReceipt 400 ⟨⟨(2/5),(22891/50000)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (15/16) r203 r420 (by decide +kernel) (by decide +kernel)

theorem cell1646 : Receipt ⟨⟨(22891/50000),(48673/100000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(22891/50000),(48673/100000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ ⟨128,99,(4611/5000),(79/125),-1⟩ 496439481085101 Borcea.HighDrift.Light.Medium400.n1646 (by decide +kernel)

theorem r1646 : DegreeReceipt 400 ⟨⟨(22891/50000),(48673/100000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1646

theorem cell1647 : Receipt ⟨⟨(22891/50000),(48673/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(22891/50000),(48673/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ ⟨64,64,(4611/5000),(163/250),32⟩ 29830390667603 Borcea.HighDrift.Light.Medium400.n1647 (by decide +kernel)

theorem r1647 : DegreeReceipt 400 ⟨⟨(22891/50000),(48673/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1647

theorem r1645 : DegreeReceipt 400 ⟨⟨(22891/50000),(48673/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (15/16) r1646 r1647 (by decide +kernel) (by decide +kernel)

theorem cell1648 : Receipt ⟨⟨(22891/50000),(48673/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨450,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(22891/50000),(48673/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨450,500⟩,⟨0,1⟩⟩ ⟨64,64,(4611/5000),(163/250),48⟩ 26957609943279 Borcea.HighDrift.Light.Medium400.n1648 (by decide +kernel)

theorem r1648 : DegreeReceipt 400 ⟨⟨(22891/50000),(48673/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨450,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1648

theorem r1644 : DegreeReceipt 400 ⟨⟨(22891/50000),(48673/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .degree 450 r1645 r1648 (by decide +kernel) (by decide +kernel)

theorem cell1650 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ ⟨128,128,(4557/5000),(163/250),48⟩ 406271583124101 Borcea.HighDrift.Light.Medium400.n1650 (by decide +kernel)

theorem r1650 : DegreeReceipt 400 ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1650

theorem cell1651 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨450,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨450,500⟩,⟨0,1⟩⟩ ⟨64,64,(4557/5000),(163/250),48⟩ 21641004225830 Borcea.HighDrift.Light.Medium400.n1651 (by decide +kernel)

theorem r1651 : DegreeReceipt 400 ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨450,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1651

theorem r1649 : DegreeReceipt 400 ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .degree 450 r1650 r1651 (by decide +kernel) (by decide +kernel)

theorem r1643 : DegreeReceipt 400 ⟨⟨(22891/50000),(51563/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (48673/100000) r1644 r1649 (by decide +kernel) (by decide +kernel)

theorem cell1654 : Receipt ⟨⟨(22891/50000),(48673/100000)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨400,450⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(22891/50000),(48673/100000)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨400,450⟩,⟨0,1⟩⟩ ⟨64,64,(2273/2500),(719/1000),32⟩ 30191504993057 Borcea.HighDrift.Light.Medium400.n1654 (by decide +kernel)

theorem r1654 : DegreeReceipt 400 ⟨⟨(22891/50000),(48673/100000)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨400,450⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1654

theorem cell1655 : Receipt ⟨⟨(22891/50000),(48673/100000)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨450,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(22891/50000),(48673/100000)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨450,500⟩,⟨0,1⟩⟩ ⟨64,64,(2273/2500),(719/1000),32⟩ 22615033249389 Borcea.HighDrift.Light.Medium400.n1655 (by decide +kernel)

theorem r1655 : DegreeReceipt 400 ⟨⟨(22891/50000),(48673/100000)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨450,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1655

theorem r1653 : DegreeReceipt 400 ⟨⟨(22891/50000),(48673/100000)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .degree 450 r1654 r1655 (by decide +kernel) (by decide +kernel)

theorem cell1656 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,64,(8971/10000),(719/1000),32⟩ 23501930415624 Borcea.HighDrift.Light.Medium400.n1656 (by decide +kernel)

theorem r1656 : DegreeReceipt 400 ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1656

theorem r1652 : DegreeReceipt 400 ⟨⟨(22891/50000),(51563/100000)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (48673/100000) r1653 r1656 (by decide +kernel) (by decide +kernel)

theorem r1642 : DegreeReceipt 400 ⟨⟨(22891/50000),(51563/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (17/80) r1643 r1652 (by decide +kernel) (by decide +kernel)

theorem cell1658 : Receipt ⟨⟨(22891/50000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(22891/50000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨128,100,(2179/2500),(811/1000),-1⟩ 407653556317947 Borcea.HighDrift.Light.Medium400.n1658 (by decide +kernel)

theorem r1658 : DegreeReceipt 400 ⟨⟨(22891/50000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1658

theorem cell1660 : Receipt ⟨⟨(22891/50000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(22891/50000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨128,128,(8839/10000),(39/50),24⟩ 353233666567999 Borcea.HighDrift.Light.Medium400.n1660 (by decide +kernel)

theorem r1660 : DegreeReceipt 400 ⟨⟨(22891/50000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1660

theorem cell1662 : Receipt ⟨⟨(22891/50000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ :=
  counted_leaf ⟨⟨(22891/50000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ ⟨16,15,(2179/2500),(837/1000),24⟩ 50427100277 Borcea.HighDrift.Light.Medium400.n1662 (by decide +kernel)

theorem r1662 : DegreeReceipt 400 ⟨⟨(22891/50000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ :=
  DegreeReceipt.known cell1662

theorem cell1664 : Receipt ⟨⟨(22891/50000),(48673/100000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(22891/50000),(48673/100000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ ⟨64,61,(1107/1250),(837/1000),24⟩ 25601426363296 Borcea.HighDrift.Light.Medium400.n1664 (by decide +kernel)

theorem r1664 : DegreeReceipt 400 ⟨⟨(22891/50000),(48673/100000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell1664

theorem cell1665 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ ⟨64,63,(2179/2500),(837/1000),24⟩ 18623724271610 Borcea.HighDrift.Light.Medium400.n1665 (by decide +kernel)

theorem r1665 : DegreeReceipt 400 ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell1665

theorem r1663 : DegreeReceipt 400 ⟨⟨(22891/50000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.join _ .radius (48673/100000) r1664 r1665 (by decide +kernel) (by decide +kernel)

theorem r1661 : DegreeReceipt 400 ⟨⟨(22891/50000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .angle (1/2) r1662 r1663 (by decide +kernel) (by decide +kernel)

theorem r1659 : DegreeReceipt 400 ⟨⟨(22891/50000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (30417/100000) r1660 r1661 (by decide +kernel) (by decide +kernel)

theorem r1657 : DegreeReceipt 400 ⟨⟨(22891/50000),(51563/100000)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (15/16) r1658 r1659 (by decide +kernel) (by decide +kernel)

theorem r1641 : DegreeReceipt 400 ⟨⟨(22891/50000),(51563/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r1642 r1657 (by decide +kernel) (by decide +kernel)

theorem r1465 : DegreeReceipt 400 ⟨⟨(22891/50000),(51563/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r1641 (by decide +kernel) (by decide +kernel)

theorem r201 : DegreeReceipt 400 ⟨⟨(2/5),(51563/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (22891/50000) r202 r1465 (by decide +kernel) (by decide +kernel)

theorem r9 : DegreeReceipt 400 ⟨⟨(2/5),(51563/100000)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (7/8) r10 r201 (by decide +kernel) (by decide +kernel)

theorem r7 : DegreeReceipt 400 ⟨⟨(2/5),(51563/100000)⟩,⟨(1/2),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (3/4) (DegreeReceipt.known Band299.r8) r9 (by decide +kernel) (by decide +kernel)

theorem r1668 : DegreeReceipt 400 ⟨⟨(51563/100000),(101/160)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known (Receipt.void _ (2029/2500) (by decide +kernel) (by decide +kernel))

theorem r1671 : DegreeReceipt 400 ⟨⟨(51563/100000),(1792/3125)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known (Receipt.void _ (8711/10000) (by decide +kernel) (by decide +kernel))

theorem r1673 : DegreeReceipt 400 ⟨⟨(51563/100000),(1792/3125)⟩,⟨(5/8),(11/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known (Receipt.void _ (8421/10000) (by decide +kernel) (by decide +kernel))

theorem cell1686 : Receipt ⟨⟨(51563/100000),(1792/3125)⟩,⟨(11/16),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(51563/100000),(1792/3125)⟩,⟨(11/16),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨128,98,(8421/10000),(29/40),-1⟩ 413480285893451 Borcea.HighDrift.Light.Medium400.n1686 (by decide +kernel)

theorem r1686 : DegreeReceipt 400 ⟨⟨(51563/100000),(1792/3125)⟩,⟨(11/16),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1686

theorem r1674 : DegreeReceipt 400 ⟨⟨(51563/100000),(1792/3125)⟩,⟨(11/16),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r1686 (by decide +kernel) (by decide +kernel)

theorem r1672 : DegreeReceipt 400 ⟨⟨(51563/100000),(1792/3125)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (11/16) r1673 r1674 (by decide +kernel) (by decide +kernel)

theorem r1670 : DegreeReceipt 400 ⟨⟨(51563/100000),(1792/3125)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r1671 r1672 (by decide +kernel) (by decide +kernel)

theorem r1719 : DegreeReceipt 400 ⟨⟨(1792/3125),(101/160)⟩,⟨(5/8),(11/16)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known (Receipt.void _ (4217/5000) (by decide +kernel) (by decide +kernel))

theorem cell1721 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(11/16),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(1792/3125),(101/160)⟩,⟨(11/16),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨128,101,(8619/10000),(113/200),-1⟩ 327643914031512 Borcea.HighDrift.Light.Medium400.n1721 (by decide +kernel)

theorem r1721 : DegreeReceipt 400 ⟨⟨(1792/3125),(101/160)⟩,⟨(11/16),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1721

theorem cell1722 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(11/16),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(1792/3125),(101/160)⟩,⟨(11/16),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,51,(4217/5000),(623/1000),-1⟩ 20152964123407 Borcea.HighDrift.Light.Medium400.n1722 (by decide +kernel)

theorem r1722 : DegreeReceipt 400 ⟨⟨(1792/3125),(101/160)⟩,⟨(11/16),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1722

theorem r1720 : DegreeReceipt 400 ⟨⟨(1792/3125),(101/160)⟩,⟨(11/16),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (17/80) r1721 r1722 (by decide +kernel) (by decide +kernel)

theorem r1718 : DegreeReceipt 400 ⟨⟨(1792/3125),(101/160)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (11/16) r1719 r1720 (by decide +kernel) (by decide +kernel)

theorem cell1723 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(1792/3125),(101/160)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨128,101,(2029/2500),(29/40),-1⟩ 325940234769446 Borcea.HighDrift.Light.Medium400.n1723 (by decide +kernel)

theorem r1723 : DegreeReceipt 400 ⟨⟨(1792/3125),(101/160)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1723

theorem r1717 : DegreeReceipt 400 ⟨⟨(1792/3125),(101/160)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r1718 r1723 (by decide +kernel) (by decide +kernel)

theorem r1687 : DegreeReceipt 400 ⟨⟨(1792/3125),(101/160)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r1717 (by decide +kernel) (by decide +kernel)

theorem r1669 : DegreeReceipt 400 ⟨⟨(51563/100000),(101/160)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (1792/3125) r1670 r1687 (by decide +kernel) (by decide +kernel)

theorem r1667 : DegreeReceipt 400 ⟨⟨(51563/100000),(101/160)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (5/8) r1668 r1669 (by decide +kernel) (by decide +kernel)

theorem cell1785 : Receipt ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨128,96,(8999/10000),(61/100),-1⟩ 381946746888809 Borcea.HighDrift.Light.Medium400.n1785 (by decide +kernel)

theorem r1785 : DegreeReceipt 400 ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1785

end Borcea.MediumShape.Band400
