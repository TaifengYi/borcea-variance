import Borcea.EndpointMedium400.Prices01
import Borcea.EndpointMediumDegreeReceipt
import Borcea.EndpointMediumLightBridge
import Borcea.EndpointMediumBand299B5
import Borcea.EndpointMediumBand299B8
import Borcea.EndpointMediumBand299B16

namespace Borcea.MediumShape.Band400

set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem r11 : DegreeReceipt 400 ⟨⟨(2/5),(22891/50000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 (DegreeReceipt.known Band299.r81) (by decide +kernel) (by decide +kernel)

theorem r104 : DegreeReceipt 400 ⟨⟨(22891/50000),(51563/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 (DegreeReceipt.known Band299.r182) (by decide +kernel) (by decide +kernel)

theorem r10 : DegreeReceipt 400 ⟨⟨(2/5),(51563/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (22891/50000) r11 r104 (by decide +kernel) (by decide +kernel)

theorem r203 : DegreeReceipt 400 ⟨⟨(2/5),(22891/50000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 (DegreeReceipt.known Band299.r395) (by decide +kernel) (by decide +kernel)

theorem cell1428 : Receipt ⟨⟨(2/5),(20723/50000)⟩,⟨(15/16),1⟩,⟨(1/6),(9479/50000)⟩,⟨400,450⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2/5),(20723/50000)⟩,⟨(15/16),1⟩,⟨(1/6),(9479/50000)⟩,⟨400,450⟩,⟨0,1⟩⟩ ⟨128,128,(9513/10000),(77/125),24⟩ 640255818868689 Borcea.HighDrift.Light.Medium400.n1428 (by decide +kernel)

theorem r1428 : DegreeReceipt 400 ⟨⟨(2/5),(20723/50000)⟩,⟨(15/16),1⟩,⟨(1/6),(9479/50000)⟩,⟨400,450⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1428

theorem cell1429 : Receipt ⟨⟨(2/5),(20723/50000)⟩,⟨(15/16),1⟩,⟨(9479/50000),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2/5),(20723/50000)⟩,⟨(15/16),1⟩,⟨(9479/50000),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ ⟨64,64,(4731/5000),(163/250),24⟩ 40718455911316 Borcea.HighDrift.Light.Medium400.n1429 (by decide +kernel)

theorem r1429 : DegreeReceipt 400 ⟨⟨(2/5),(20723/50000)⟩,⟨(15/16),1⟩,⟨(9479/50000),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1429

theorem r1427 : DegreeReceipt 400 ⟨⟨(2/5),(20723/50000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (9479/50000) r1428 r1429 (by decide +kernel) (by decide +kernel)

theorem cell1430 : Receipt ⟨⟨(20723/50000),(42891/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(20723/50000),(42891/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ ⟨128,128,(4709/5000),(163/250),24⟩ 610298106454614 Borcea.HighDrift.Light.Medium400.n1430 (by decide +kernel)

theorem r1430 : DegreeReceipt 400 ⟨⟨(20723/50000),(42891/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1430

theorem r1426 : DegreeReceipt 400 ⟨⟨(2/5),(42891/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (20723/50000) r1427 r1430 (by decide +kernel) (by decide +kernel)

theorem cell1431 : Receipt ⟨⟨(2/5),(42891/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨450,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2/5),(42891/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨450,500⟩,⟨0,1⟩⟩ ⟨128,128,(4709/5000),(163/250),32⟩ 555051715594203 Borcea.HighDrift.Light.Medium400.n1431 (by decide +kernel)

theorem r1431 : DegreeReceipt 400 ⟨⟨(2/5),(42891/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨450,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1431

theorem r1425 : DegreeReceipt 400 ⟨⟨(2/5),(42891/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .degree 450 r1426 r1431 (by decide +kernel) (by decide +kernel)

theorem cell1434 : Receipt ⟨⟨(2/5),(20723/50000)⟩,⟨(15/16),1⟩,⟨(17/80),(25833/100000)⟩,⟨400,450⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2/5),(20723/50000)⟩,⟨(15/16),1⟩,⟨(17/80),(25833/100000)⟩,⟨400,450⟩,⟨0,1⟩⟩ ⟨128,128,(2341/2500),(719/1000),24⟩ 620107956493072 Borcea.HighDrift.Light.Medium400.n1434 (by decide +kernel)

theorem r1434 : DegreeReceipt 400 ⟨⟨(2/5),(20723/50000)⟩,⟨(15/16),1⟩,⟨(17/80),(25833/100000)⟩,⟨400,450⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1434

theorem cell1435 : Receipt ⟨⟨(20723/50000),(42891/100000)⟩,⟨(15/16),1⟩,⟨(17/80),(25833/100000)⟩,⟨400,450⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(20723/50000),(42891/100000)⟩,⟨(15/16),1⟩,⟨(17/80),(25833/100000)⟩,⟨400,450⟩,⟨0,1⟩⟩ ⟨64,64,(9313/10000),(719/1000),24⟩ 37133420974482 Borcea.HighDrift.Light.Medium400.n1435 (by decide +kernel)

theorem r1435 : DegreeReceipt 400 ⟨⟨(20723/50000),(42891/100000)⟩,⟨(15/16),1⟩,⟨(17/80),(25833/100000)⟩,⟨400,450⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1435

theorem r1433 : DegreeReceipt 400 ⟨⟨(2/5),(42891/100000)⟩,⟨(15/16),1⟩,⟨(17/80),(25833/100000)⟩,⟨400,450⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (20723/50000) r1434 r1435 (by decide +kernel) (by decide +kernel)

theorem cell1436 : Receipt ⟨⟨(2/5),(42891/100000)⟩,⟨(15/16),1⟩,⟨(17/80),(25833/100000)⟩,⟨450,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2/5),(42891/100000)⟩,⟨(15/16),1⟩,⟨(17/80),(25833/100000)⟩,⟨450,500⟩,⟨0,1⟩⟩ ⟨64,64,(9313/10000),(719/1000),24⟩ 33207536967625 Borcea.HighDrift.Light.Medium400.n1436 (by decide +kernel)

theorem r1436 : DegreeReceipt 400 ⟨⟨(2/5),(42891/100000)⟩,⟨(15/16),1⟩,⟨(17/80),(25833/100000)⟩,⟨450,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1436

theorem r1432 : DegreeReceipt 400 ⟨⟨(2/5),(42891/100000)⟩,⟨(15/16),1⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .degree 450 r1433 r1436 (by decide +kernel) (by decide +kernel)

theorem r1424 : DegreeReceipt 400 ⟨⟨(2/5),(42891/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (17/80) r1425 r1432 (by decide +kernel) (by decide +kernel)

theorem cell1440 : Receipt ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(1/6),(9479/50000)⟩,⟨400,450⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(1/6),(9479/50000)⟩,⟨400,450⟩,⟨0,1⟩⟩ ⟨128,128,(4693/5000),(77/125),32⟩ 511713727875930 Borcea.HighDrift.Light.Medium400.n1440 (by decide +kernel)

theorem r1440 : DegreeReceipt 400 ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(1/6),(9479/50000)⟩,⟨400,450⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1440

theorem cell1441 : Receipt ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(9479/50000),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(9479/50000),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ ⟨64,64,(2331/2500),(163/250),32⟩ 32182914830925 Borcea.HighDrift.Light.Medium400.n1441 (by decide +kernel)

theorem r1441 : DegreeReceipt 400 ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(9479/50000),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1441

theorem r1439 : DegreeReceipt 400 ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (9479/50000) r1440 r1441 (by decide +kernel) (by decide +kernel)

theorem cell1442 : Receipt ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨450,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨450,500⟩,⟨0,1⟩⟩ ⟨64,64,(2331/2500),(163/250),32⟩ 29457693464230 Borcea.HighDrift.Light.Medium400.n1442 (by decide +kernel)

theorem r1442 : DegreeReceipt 400 ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨450,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1442

theorem r1438 : DegreeReceipt 400 ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .degree 450 r1439 r1442 (by decide +kernel) (by decide +kernel)

theorem cell1443 : Receipt ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨128,128,(4603/5000),(719/1000),24⟩ 480496977598339 Borcea.HighDrift.Light.Medium400.n1443 (by decide +kernel)

theorem r1443 : DegreeReceipt 400 ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1443

theorem r1437 : DegreeReceipt 400 ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (17/80) r1438 r1443 (by decide +kernel) (by decide +kernel)

theorem r1423 : DegreeReceipt 400 ⟨⟨(2/5),(22891/50000)⟩,⟨(15/16),1⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (42891/100000) r1424 r1437 (by decide +kernel) (by decide +kernel)

theorem cell1445 : Receipt ⟨⟨(2/5),(22891/50000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ :=
  counted_leaf ⟨⟨(2/5),(22891/50000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ ⟨64,59,(8991/10000),(837/1000),16⟩ 21460154930738 Borcea.HighDrift.Light.Medium400.n1445 (by decide +kernel)

theorem r1445 : DegreeReceipt 400 ⟨⟨(2/5),(22891/50000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ :=
  DegreeReceipt.known cell1445

theorem cell1450 : Receipt ⟨⟨(2/5),(20723/50000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(2/5),(20723/50000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩ ⟨128,127,(927/1000),(39/50),16⟩ 598902003685483 Borcea.HighDrift.Light.Medium400.n1450 (by decide +kernel)

theorem r1450 : DegreeReceipt 400 ⟨⟨(2/5),(20723/50000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell1450

theorem cell1451 : Receipt ⟨⟨(20723/50000),(42891/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(20723/50000),(42891/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩ ⟨64,64,(4607/5000),(39/50),16⟩ 36065716097383 Borcea.HighDrift.Light.Medium400.n1451 (by decide +kernel)

theorem r1451 : DegreeReceipt 400 ⟨⟨(20723/50000),(42891/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell1451

theorem r1449 : DegreeReceipt 400 ⟨⟨(2/5),(42891/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.join _ .radius (20723/50000) r1450 r1451 (by decide +kernel) (by decide +kernel)

theorem cell1452 : Receipt ⟨⟨(2/5),(42891/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨450,500⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(2/5),(42891/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨450,500⟩,⟨(1/2),1⟩⟩ ⟨64,64,(4607/5000),(39/50),24⟩ 31560826079049 Borcea.HighDrift.Light.Medium400.n1452 (by decide +kernel)

theorem r1452 : DegreeReceipt 400 ⟨⟨(2/5),(42891/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨450,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell1452

theorem r1448 : DegreeReceipt 400 ⟨⟨(2/5),(42891/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.join _ .degree 450 r1449 r1452 (by decide +kernel) (by decide +kernel)

theorem cell1454 : Receipt ⟨⟨(2/5),(42891/100000)⟩,⟨(15/16),(31/32)⟩,⟨(30417/100000),(7/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(2/5),(42891/100000)⟩,⟨(15/16),(31/32)⟩,⟨(30417/100000),(7/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ ⟨64,53,(114/125),(103/125),-1⟩ 33562646216652 Borcea.HighDrift.Light.Medium400.n1454 (by decide +kernel)

theorem r1454 : DegreeReceipt 400 ⟨⟨(2/5),(42891/100000)⟩,⟨(15/16),(31/32)⟩,⟨(30417/100000),(7/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell1454

theorem cell1457 : Receipt ⟨⟨(2/5),(20723/50000)⟩,⟨(31/32),1⟩,⟨(30417/100000),(7/20)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(2/5),(20723/50000)⟩,⟨(31/32),1⟩,⟨(30417/100000),(7/20)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩ ⟨128,123,(9181/10000),(837/1000),12⟩ 597712168972964 Borcea.HighDrift.Light.Medium400.n1457 (by decide +kernel)

theorem r1457 : DegreeReceipt 400 ⟨⟨(2/5),(20723/50000)⟩,⟨(31/32),1⟩,⟨(30417/100000),(7/20)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell1457

theorem cell1458 : Receipt ⟨⟨(20723/50000),(42891/100000)⟩,⟨(31/32),1⟩,⟨(30417/100000),(7/20)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(20723/50000),(42891/100000)⟩,⟨(31/32),1⟩,⟨(30417/100000),(7/20)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩ ⟨64,60,(114/125),(837/1000),16⟩ 35464449343392 Borcea.HighDrift.Light.Medium400.n1458 (by decide +kernel)

theorem r1458 : DegreeReceipt 400 ⟨⟨(20723/50000),(42891/100000)⟩,⟨(31/32),1⟩,⟨(30417/100000),(7/20)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell1458

theorem r1456 : DegreeReceipt 400 ⟨⟨(2/5),(42891/100000)⟩,⟨(31/32),1⟩,⟨(30417/100000),(7/20)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.join _ .radius (20723/50000) r1457 r1458 (by decide +kernel) (by decide +kernel)

theorem cell1459 : Receipt ⟨⟨(2/5),(42891/100000)⟩,⟨(31/32),1⟩,⟨(30417/100000),(7/20)⟩,⟨450,500⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(2/5),(42891/100000)⟩,⟨(31/32),1⟩,⟨(30417/100000),(7/20)⟩,⟨450,500⟩,⟨(1/2),1⟩⟩ ⟨64,61,(114/125),(837/1000),16⟩ 31287555579456 Borcea.HighDrift.Light.Medium400.n1459 (by decide +kernel)

theorem r1459 : DegreeReceipt 400 ⟨⟨(2/5),(42891/100000)⟩,⟨(31/32),1⟩,⟨(30417/100000),(7/20)⟩,⟨450,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell1459

theorem r1455 : DegreeReceipt 400 ⟨⟨(2/5),(42891/100000)⟩,⟨(31/32),1⟩,⟨(30417/100000),(7/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.join _ .degree 450 r1456 r1459 (by decide +kernel) (by decide +kernel)

theorem r1453 : DegreeReceipt 400 ⟨⟨(2/5),(42891/100000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.join _ .second (31/32) r1454 r1455 (by decide +kernel) (by decide +kernel)

theorem r1447 : DegreeReceipt 400 ⟨⟨(2/5),(42891/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.join _ .ratio (30417/100000) r1448 r1453 (by decide +kernel) (by decide +kernel)

theorem cell1461 : Receipt ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ ⟨128,127,(1137/1250),(39/50),24⟩ 448186702191303 Borcea.HighDrift.Light.Medium400.n1461 (by decide +kernel)

theorem r1461 : DegreeReceipt 400 ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell1461

end Borcea.MediumShape.Band400
