import Borcea.EndpointMidPlanes

namespace Borcea.EndpointShape.MidPlanes
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

private theorem row0 : Covered (1/18) (3/2) (3/2) (27/16) (1/2) (3/5) :=
  ofPlane (G:=128) (b:=(-1327/2000)) (β:=(179/200)) (by decide +kernel)

private theorem row1 : Covered (1/18) (3/2) (3/2) (27/16) (3/5) (7/10) :=
  ofPlane (G:=64) (b:=(-4231/5000)) (β:=(1149/1000)) (by decide +kernel)

private theorem row2 : Covered (1/18) (3/2) (27/16) (15/8) (1/2) (3/5) :=
  ofPlane (G:=64) (b:=(-3247/5000)) (β:=(97/100)) (by decide +kernel)

private theorem row3 : Covered (1/18) (3/2) (27/16) (15/8) (3/5) (7/10) :=
  ofPlane (G:=32) (b:=(-8101/10000)) (β:=(311/250)) (by decide +kernel)

private theorem row4 : Covered (1/18) (3/2) (3/2) (51/32) (7/10) (4/5) :=
  ofPlane (G:=32) (b:=(-259/250)) (β:=(733/500)) (by decide +kernel)

private theorem row5 : Covered (1/18) (3/2) (3/2) (99/64) (4/5) (9/10) :=
  ofPlane (G:=128) (b:=(-11651/10000)) (β:=(829/500)) (by decide +kernel)

private theorem row6 : Covered (1/18) (3/2) (99/64) (51/32) (4/5) (9/10) :=
  ofPlane (G:=128) (b:=(-2947/2500)) (β:=(1719/1000)) (by decide +kernel)

private theorem row7 : Covered (1/18) (3/2) (51/32) (27/16) (7/10) (9/10) :=
  ofPlane (G:=256) (b:=(-2833/2500)) (β:=(1707/1000)) (by decide +kernel)

private theorem row8 : Covered (1/18) (3/2) (27/16) (15/8) (7/10) (4/5) :=
  ofPlane (G:=32) (b:=(-26/25)) (β:=(829/500)) (by decide +kernel)

private theorem row9 : Covered (1/18) (3/2) (27/16) (57/32) (4/5) (9/10) :=
  ofPlane (G:=128) (b:=(-12637/10000)) (β:=(252/125)) (by decide +kernel)

private theorem row10 : Covered (1/18) (3/2) (57/32) (15/8) (4/5) (9/10) :=
  ofPlane (G:=128) (b:=(-13271/10000)) (β:=(1103/500)) (by decide +kernel)

private theorem row11 : Covered (1/18) (3/2) (15/8) (9/4) (1/2) (3/5) :=
  ofPlane (G:=64) (b:=(-6497/10000)) (β:=(1111/1000)) (by decide +kernel)

private theorem row12 : Covered (1/18) (3/2) (15/8) (9/4) (3/5) (7/10) :=
  ofPlane (G:=64) (b:=(-8481/10000)) (β:=(707/500)) (by decide +kernel)

private theorem row13 : Covered (1/18) (3/2) (15/8) (33/16) (7/10) (9/10) :=
  ofPlane (G:=128) (b:=(-11269/10000)) (β:=(251/125)) (by decide +kernel)

private theorem row14 : Covered (1/18) (3/2) (33/16) (9/4) (7/10) (9/10) :=
  ofPlane (G:=128) (b:=(-1127/1000)) (β:=(268/125)) (by decide +kernel)

theorem coverB : Covered (1/18) (3/2) (3/2) (9/4) (1/2) (9/10) :=
  (splitRadius (splitTime (splitRadius (splitTime row0 row1) (splitTime row2 row3)) (splitRadius (splitRadius (splitTime row4 (splitRadius row5 row6)) row7) (splitTime row8 (splitRadius row9 row10)))) (splitTime (splitTime row11 row12) (splitRadius row13 row14)))

end Borcea.EndpointShape.MidPlanes

