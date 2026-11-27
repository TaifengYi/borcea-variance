import Borcea.EndpointHighNinetyRows
import Borcea.EndpointHighNinetyBank.Prices13
import Borcea.EndpointHighNinetyBank.Part12

namespace Borcea.HighDrift.Ninety.Bank299

set_option maxRecDepth 100000

theorem r399 : Receipt ⟨⟨⟨(41/100),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,32,0⟩ :=
  Receipt.splitBox _ .radius (17/40) r400 r401

theorem r397 : Receipt ⟨⟨⟨(41/100),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,16,0⟩ :=
  Receipt.splitD _ 32 r398 r399

theorem r395 : Receipt ⟨⟨⟨(41/100),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,8,0⟩ :=
  Receipt.splitD _ 16 r396 r397

theorem r371 : Receipt ⟨⟨⟨(41/100),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,8,0⟩ :=
  Receipt.splitBox _ .degree 349 r372 r395

theorem r253 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,8,0⟩ :=
  Receipt.splitBox _ .radius (41/100) r254 r371

theorem r223 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,4,0⟩ :=
  Receipt.splitD _ 8 r224 r253

theorem r185 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,2,0⟩ :=
  Receipt.splitD _ 4 r186 r223

theorem r123 : Receipt ⟨⟨⟨(19/50),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ :=
  Receipt.splitD _ 2 r124 r185

theorem r405 : Receipt ⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,2⟩ :=
  counted_leaf ⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,2⟩ ⟨.split,128,111,0,(949/1000),(2353/10000),(27/100),(349/1000)⟩ 596111196233662 Borcea.HighDrift.Light.Ninety299.n405 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r406 : Receipt ⟨⟨⟨(47/100),(1/2)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,2⟩ :=
  counted_leaf ⟨⟨⟨(47/100),(1/2)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,2⟩ ⟨.radial,64,56,0,(949/1000),(1259/5000),0,1⟩ 31116251232436 Borcea.HighDrift.Light.Ninety299.n406 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r404 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,2⟩ :=
  Receipt.splitBox _ .radius (47/100) r405 r406

theorem r407 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,2⟩ :=
  counted_leaf ⟨⟨⟨(11/25),(1/2)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,2⟩ ⟨.split,64,56,0,(949/1000),(1181/5000),(27/100),(89/250)⟩ 28903665309984 Borcea.HighDrift.Light.Ninety299.n407 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r403 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,2⟩ :=
  Receipt.splitBox _ .degree 349 r404 r407

theorem r411 : Receipt ⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,2,4⟩ :=
  counted_leaf ⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,2,4⟩ ⟨.split,128,111,0,(949/1000),(1143/5000),(27/100),(177/500)⟩ 596111196233662 Borcea.HighDrift.Light.Ninety299.n411 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r412 : Receipt ⟨⟨⟨(47/100),(1/2)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,2,4⟩ :=
  counted_leaf ⟨⟨⟨(47/100),(1/2)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,2,4⟩ ⟨.radial,64,56,0,(949/1000),(2451/10000),0,1⟩ 31116251232436 Borcea.HighDrift.Light.Ninety299.n412 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r410 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,2,4⟩ :=
  Receipt.splitBox _ .radius (47/100) r411 r412

theorem r413 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,2,4⟩ :=
  counted_leaf ⟨⟨⟨(11/25),(1/2)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,2,4⟩ ⟨.split,64,56,0,(949/1000),(461/2000),(27/100),(361/1000)⟩ 28903665309984 Borcea.HighDrift.Light.Ninety299.n413 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r409 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,2,4⟩ :=
  Receipt.splitBox _ .degree 349 r410 r413

theorem r417 : Receipt ⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,4,8⟩ :=
  counted_leaf ⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,4,8⟩ ⟨.split,128,111,0,(949/1000),(269/1250),(27/100),(73/200)⟩ 596111196233662 Borcea.HighDrift.Light.Ninety299.n417 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r418 : Receipt ⟨⟨⟨(47/100),(1/2)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,4,8⟩ :=
  counted_leaf ⟨⟨⟨(47/100),(1/2)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,4,8⟩ ⟨.radial,64,56,0,(949/1000),(2317/10000),0,1⟩ 31116251232436 Borcea.HighDrift.Light.Ninety299.n418 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r416 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,4,8⟩ :=
  Receipt.splitBox _ .radius (47/100) r417 r418

theorem r419 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,4,8⟩ :=
  counted_leaf ⟨⟨⟨(11/25),(1/2)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,4,8⟩ ⟨.radial,64,56,0,(949/1000),(219/1000),0,1⟩ 28903665309984 Borcea.HighDrift.Light.Ninety299.n419 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r415 : Receipt ⟨⟨⟨(11/25),(1/2)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,4,8⟩ :=
  Receipt.splitBox _ .degree 349 r416 r419

theorem r423 : Receipt ⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,8,16⟩ :=
  counted_leaf ⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,8,16⟩ ⟨.split,128,111,0,(949/1000),(471/2500),(6/25),(181/500)⟩ 596111196233662 Borcea.HighDrift.Light.Ninety299.n423 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r424 : Receipt ⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,8,16⟩ :=
  counted_leaf ⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,8,16⟩ ⟨.split,32,28,0,(949/1000),(1961/10000),(6/25),(89/250)⟩ 2223458340373 Borcea.HighDrift.Light.Ninety299.n424 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r422 : Receipt ⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,8,16⟩ :=
  Receipt.splitBox _ .degree 349 r423 r424

theorem r429 : Receipt ⟨⟨⟨(11/25),(91/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,16,32⟩ :=
  counted_leaf ⟨⟨⟨(11/25),(91/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,16,32⟩ ⟨.split,64,55,0,(949/1000),(1349/10000),(9/50),(353/1000)⟩ 38925933156021 Borcea.HighDrift.Light.Ninety299.n429 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r430 : Receipt ⟨⟨⟨(11/25),(91/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,32,0⟩ :=
  counted_leaf ⟨⟨⟨(11/25),(91/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,32,0⟩ ⟨.radial,128,110,0,(949/1000),(213/2000),0,1⟩ 555667340812782 Borcea.HighDrift.Light.Ninety299.n430 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r428 : Receipt ⟨⟨⟨(11/25),(91/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,16,0⟩ :=
  Receipt.splitD _ 32 r429 r430

theorem r431 : Receipt ⟨⟨⟨(91/200),(47/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,16,0⟩ :=
  counted_leaf ⟨⟨⟨(91/200),(47/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,16,0⟩ ⟨.radial,128,112,0,(949/1000),(1101/10000),0,1⟩ 510173756349015 Borcea.HighDrift.Light.Ninety299.n431 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r427 : Receipt ⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,16,0⟩ :=
  Receipt.splitBox _ .radius (91/200) r428 r431

theorem r433 : Receipt ⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,16,32⟩ :=
  counted_leaf ⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,16,32⟩ ⟨.radial,64,56,0,(949/1000),(179/1250),0,1⟩ 34686397948351 Borcea.HighDrift.Light.Ninety299.n433 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r434 : Receipt ⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,32,0⟩ :=
  counted_leaf ⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,32,0⟩ ⟨.radial,64,56,0,(949/1000),(213/2000),0,1⟩ 34686397948351 Borcea.HighDrift.Light.Ninety299.n434 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Borcea.HighDrift.Ninety.Bank299
