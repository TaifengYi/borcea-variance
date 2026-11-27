import Borcea.EndpointMidPlanes

namespace Borcea.EndpointShape.MidPlanes
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

private theorem rowA1_0 : Covered (1/40) (7/10) (3/2) (99/64) (1/4) (33/128) :=
  ofPlane (G:=88) (b:=(-2777/10000)) (β:=(379/1000)) (by decide +kernel)

private theorem rowA1_1 : Covered (1/40) (7/10) (3/2) (99/64) (33/128) (17/64) :=
  ofPlane (G:=64) (b:=(-2851/10000)) (β:=(39/100)) (by decide +kernel)

private theorem rowA1_2 : Covered (1/40) (7/10) (99/64) (51/32) (1/4) (17/64) :=
  ofPlane (G:=144) (b:=(-1403/5000)) (β:=(79/200)) (by decide +kernel)

private theorem rowA1_3 : Covered (1/40) (7/10) (3/2) (99/64) (17/64) (9/32) :=
  ofPlane (G:=88) (b:=(-2979/10000)) (β:=(51/125)) (by decide +kernel)

private theorem rowA1_4 : Covered (1/40) (7/10) (99/64) (51/32) (17/64) (9/32) :=
  ofPlane (G:=88) (b:=(-2979/10000)) (β:=(209/500)) (by decide +kernel)

private theorem rowA1_5 : Covered (1/40) (7/10) (51/32) (105/64) (1/4) (17/64) :=
  ofPlane (G:=144) (b:=(-1403/5000)) (β:=(81/200)) (by decide +kernel)

private theorem rowA1_6 : Covered (1/40) (7/10) (105/64) (27/16) (1/4) (17/64) :=
  ofPlane (G:=112) (b:=(-2793/10000)) (β:=(83/200)) (by decide +kernel)

private theorem rowA1_7 : Covered (1/40) (7/10) (51/32) (105/64) (17/64) (9/32) :=
  ofPlane (G:=64) (b:=(-59/200)) (β:=(429/1000)) (by decide +kernel)

private theorem rowA1_8 : Covered (1/40) (7/10) (105/64) (27/16) (17/64) (9/32) :=
  ofPlane (G:=64) (b:=(-2943/10000)) (β:=(11/25)) (by decide +kernel)

private theorem rowA1_9 : Covered (1/40) (7/10) (3/2) (99/64) (9/32) (19/64) :=
  ofPlane (G:=64) (b:=(-63/200)) (β:=(43/100)) (by decide +kernel)

private theorem rowA1_10 : Covered (1/40) (7/10) (99/64) (51/32) (9/32) (19/64) :=
  ofPlane (G:=64) (b:=(-3153/10000)) (β:=(443/1000)) (by decide +kernel)

private theorem rowA1_11 : Covered (1/40) (7/10) (3/2) (51/32) (19/64) (5/16) :=
  ofPlane (G:=88) (b:=(-1693/5000)) (β:=(93/200)) (by decide +kernel)

private theorem rowA1_12 : Covered (1/40) (7/10) (51/32) (27/16) (9/32) (19/64) :=
  ofPlane (G:=88) (b:=(-3183/10000)) (β:=(93/200)) (by decide +kernel)

private theorem rowA1_13 : Covered (1/40) (7/10) (51/32) (27/16) (19/64) (5/16) :=
  ofPlane (G:=64) (b:=(-3359/10000)) (β:=(49/100)) (by decide +kernel)

private theorem rowA1_14 : Covered (1/40) (7/10) (27/16) (111/64) (1/4) (17/64) :=
  ofPlane (G:=88) (b:=(-1389/5000)) (β:=(17/40)) (by decide +kernel)

private theorem rowA1_15 : Covered (1/40) (7/10) (111/64) (57/32) (1/4) (17/64) :=
  ofPlane (G:=88) (b:=(-1389/5000)) (β:=(217/500)) (by decide +kernel)

private theorem rowA1_16 : Covered (1/40) (7/10) (27/16) (57/32) (17/64) (9/32) :=
  ofPlane (G:=88) (b:=(-2977/10000)) (β:=(459/1000)) (by decide +kernel)

private theorem rowA1_17 : Covered (1/40) (7/10) (57/32) (117/64) (1/4) (17/64) :=
  ofPlane (G:=64) (b:=(-172/625)) (β:=(111/250)) (by decide +kernel)

private theorem rowA1_18 : Covered (1/40) (7/10) (117/64) (15/8) (1/4) (17/64) :=
  ofPlane (G:=64) (b:=(-549/2000)) (β:=(91/200)) (by decide +kernel)

private theorem rowA1_19 : Covered (1/40) (7/10) (57/32) (15/8) (17/64) (9/32) :=
  ofPlane (G:=88) (b:=(-2979/10000)) (β:=(12/25)) (by decide +kernel)

private theorem rowA1_20 : Covered (1/40) (7/10) (27/16) (57/32) (9/32) (5/16) :=
  ofPlane (G:=112) (b:=(-799/2500)) (β:=(497/1000)) (by decide +kernel)

private theorem rowA1_21 : Covered (1/40) (7/10) (57/32) (15/8) (9/32) (5/16) :=
  ofPlane (G:=88) (b:=(-3179/10000)) (β:=(519/1000)) (by decide +kernel)

private theorem rowA1_22 : Covered (1/40) (7/10) (15/8) (63/32) (1/4) (17/64) :=
  ofPlane (G:=88) (b:=(-1389/5000)) (β:=(473/1000)) (by decide +kernel)

private theorem rowA1_23 : Covered (1/40) (7/10) (15/8) (63/32) (17/64) (9/32) :=
  ofPlane (G:=64) (b:=(-1473/5000)) (β:=(501/1000)) (by decide +kernel)

private theorem rowA1_24 : Covered (1/40) (7/10) (63/32) (33/16) (1/4) (17/64) :=
  ofPlane (G:=64) (b:=(-549/2000)) (β:=(491/1000)) (by decide +kernel)

private theorem rowA1_25 : Covered (1/40) (7/10) (63/32) (33/16) (17/64) (9/32) :=
  ofPlane (G:=48) (b:=(-729/2500)) (β:=(13/25)) (by decide +kernel)

private theorem rowA1_26 : Covered (1/40) (7/10) (15/8) (63/32) (9/32) (5/16) :=
  ofPlane (G:=64) (b:=(-63/200)) (β:=(271/500)) (by decide +kernel)

private theorem rowA1_27 : Covered (1/40) (7/10) (63/32) (33/16) (9/32) (5/16) :=
  ofPlane (G:=48) (b:=(-311/1000)) (β:=(281/500)) (by decide +kernel)

private theorem rowA1_28 : Covered (1/40) (7/10) (33/16) (69/32) (1/4) (17/64) :=
  ofPlane (G:=64) (b:=(-172/625)) (β:=(511/1000)) (by decide +kernel)

private theorem rowA1_29 : Covered (1/40) (7/10) (33/16) (69/32) (17/64) (9/32) :=
  ofPlane (G:=48) (b:=(-729/2500)) (β:=(543/1000)) (by decide +kernel)

private theorem rowA1_30 : Covered (1/40) (7/10) (69/32) (9/4) (1/4) (9/32) :=
  ofPlane (G:=88) (b:=(-2773/10000)) (β:=(543/1000)) (by decide +kernel)

private theorem rowA1_31 : Covered (1/40) (7/10) (33/16) (9/4) (9/32) (5/16) :=
  ofPlane (G:=88) (b:=(-3183/10000)) (β:=(603/1000)) (by decide +kernel)

theorem coverA1 : Covered (1/40) (7/10) (3/2) (9/4) (1/4) (5/16) :=
  (splitRadius (splitRadius (splitTime (splitRadius (splitTime (splitRadius (splitTime rowA1_0 rowA1_1) rowA1_2) (splitRadius rowA1_3 rowA1_4)) (splitTime (splitRadius rowA1_5 rowA1_6) (splitRadius rowA1_7 rowA1_8))) (splitRadius (splitTime (splitRadius rowA1_9 rowA1_10) rowA1_11) (splitTime rowA1_12 rowA1_13))) (splitTime (splitRadius (splitTime (splitRadius rowA1_14 rowA1_15) rowA1_16) (splitTime (splitRadius rowA1_17 rowA1_18) rowA1_19)) (splitRadius rowA1_20 rowA1_21))) (splitRadius (splitTime (splitRadius (splitTime rowA1_22 rowA1_23) (splitTime rowA1_24 rowA1_25)) (splitRadius rowA1_26 rowA1_27)) (splitTime (splitRadius (splitTime rowA1_28 rowA1_29) rowA1_30) rowA1_31)))

private theorem rowA2_0 : Covered (1/28) (7/10) (3/2) (99/64) (5/16) (43/128) :=
  ofPlane (G:=88) (b:=(-3597/10000)) (β:=(241/500)) (by decide +kernel)

private theorem rowA2_1 : Covered (1/28) (7/10) (99/64) (51/32) (5/16) (43/128) :=
  ofPlane (G:=64) (b:=(-3569/10000)) (β:=(62/125)) (by decide +kernel)

private theorem rowA2_2 : Covered (1/28) (7/10) (3/2) (51/32) (43/128) (23/64) :=
  ofPlane (G:=88) (b:=(-983/2500)) (β:=(531/1000)) (by decide +kernel)

private theorem rowA2_3 : Covered (1/28) (7/10) (51/32) (27/16) (5/16) (43/128) :=
  ofPlane (G:=112) (b:=(-1811/5000)) (β:=(519/1000)) (by decide +kernel)

private theorem rowA2_4 : Covered (1/28) (7/10) (51/32) (27/16) (43/128) (23/64) :=
  ofPlane (G:=64) (b:=(-3891/10000)) (β:=(557/1000)) (by decide +kernel)

private theorem rowA2_5 : Covered (1/28) (7/10) (3/2) (51/32) (23/64) (13/32) :=
  ofPlane (G:=88) (b:=(-4271/10000)) (β:=(291/500)) (by decide +kernel)

private theorem rowA2_6 : Covered (1/28) (7/10) (51/32) (27/16) (23/64) (13/32) :=
  ofPlane (G:=64) (b:=(-264/625)) (β:=(61/100)) (by decide +kernel)

private theorem rowA2_7 : Covered (1/28) (7/10) (27/16) (57/32) (5/16) (43/128) :=
  ofPlane (G:=88) (b:=(-3601/10000)) (β:=(271/500)) (by decide +kernel)

private theorem rowA2_8 : Covered (1/28) (7/10) (27/16) (57/32) (43/128) (23/64) :=
  ofPlane (G:=48) (b:=(-48/125)) (β:=(291/500)) (by decide +kernel)

private theorem rowA2_9 : Covered (1/28) (7/10) (57/32) (15/8) (5/16) (43/128) :=
  ofPlane (G:=64) (b:=(-3569/10000)) (β:=(71/125)) (by decide +kernel)

private theorem rowA2_10 : Covered (1/28) (7/10) (57/32) (15/8) (43/128) (23/64) :=
  ofPlane (G:=48) (b:=(-3843/10000)) (β:=(303/500)) (by decide +kernel)

private theorem rowA2_11 : Covered (1/28) (7/10) (27/16) (57/32) (23/64) (13/32) :=
  ofPlane (G:=48) (b:=(-4171/10000)) (β:=(319/500)) (by decide +kernel)

private theorem rowA2_12 : Covered (1/28) (7/10) (57/32) (15/8) (23/64) (13/32) :=
  ofPlane (G:=48) (b:=(-167/400)) (β:=(133/200)) (by decide +kernel)

private theorem rowA2_13 : Covered (1/28) (7/10) (3/2) (51/32) (13/32) (29/64) :=
  ofPlane (G:=32) (b:=(-2373/5000)) (β:=(657/1000)) (by decide +kernel)

private theorem rowA2_14 : Covered (1/28) (7/10) (51/32) (27/16) (13/32) (29/64) :=
  ofPlane (G:=32) (b:=(-2373/5000)) (β:=(86/125)) (by decide +kernel)

private theorem rowA2_15 : Covered (1/28) (7/10) (3/2) (27/16) (29/64) (1/2) :=
  ofPlane (G:=48) (b:=(-1401/2500)) (β:=(767/1000)) (by decide +kernel)

private theorem rowA2_16 : Covered (1/28) (7/10) (27/16) (15/8) (13/32) (29/64) :=
  ofPlane (G:=48) (b:=(-4867/10000)) (β:=(747/1000)) (by decide +kernel)

private theorem rowA2_17 : Covered (1/28) (7/10) (27/16) (15/8) (29/64) (1/2) :=
  ofPlane (G:=24) (b:=(-133/250)) (β:=(837/1000)) (by decide +kernel)

private theorem rowA2_18 : Covered (1/28) (7/10) (15/8) (63/32) (5/16) (43/128) :=
  ofPlane (G:=48) (b:=(-3527/10000)) (β:=(74/125)) (by decide +kernel)

private theorem rowA2_19 : Covered (1/28) (7/10) (63/32) (33/16) (5/16) (43/128) :=
  ofPlane (G:=48) (b:=(-3523/10000)) (β:=(153/250)) (by decide +kernel)

private theorem rowA2_20 : Covered (1/28) (7/10) (15/8) (33/16) (43/128) (23/64) :=
  ofPlane (G:=64) (b:=(-3893/10000)) (β:=(131/200)) (by decide +kernel)

private theorem rowA2_21 : Covered (1/28) (7/10) (33/16) (69/32) (5/16) (23/64) :=
  ofPlane (G:=64) (b:=(-3569/10000)) (β:=(131/200)) (by decide +kernel)

private theorem rowA2_22 : Covered (1/28) (7/10) (69/32) (9/4) (5/16) (23/64) :=
  ofPlane (G:=48) (b:=(-3527/10000)) (β:=(679/1000)) (by decide +kernel)

private theorem rowA2_23 : Covered (1/28) (7/10) (15/8) (33/16) (23/64) (13/32) :=
  ofPlane (G:=64) (b:=(-4227/10000)) (β:=(717/1000)) (by decide +kernel)

private theorem rowA2_24 : Covered (1/28) (7/10) (33/16) (9/4) (23/64) (13/32) :=
  ofPlane (G:=48) (b:=(-4171/10000)) (β:=(96/125)) (by decide +kernel)

private theorem rowA2_25 : Covered (1/28) (7/10) (15/8) (33/16) (13/32) (1/2) :=
  ofPlane (G:=48) (b:=(-973/2000)) (β:=(21/25)) (by decide +kernel)

private theorem rowA2_26 : Covered (1/28) (7/10) (33/16) (9/4) (13/32) (1/2) :=
  ofPlane (G:=32) (b:=(-2371/5000)) (β:=(903/1000)) (by decide +kernel)

theorem coverA2 : Covered (1/28) (7/10) (3/2) (9/4) (5/16) (1/2) :=
  (splitRadius (splitTime (splitRadius (splitTime (splitRadius (splitTime (splitRadius rowA2_0 rowA2_1) rowA2_2) (splitTime rowA2_3 rowA2_4)) (splitRadius rowA2_5 rowA2_6)) (splitTime (splitRadius (splitTime rowA2_7 rowA2_8) (splitTime rowA2_9 rowA2_10)) (splitRadius rowA2_11 rowA2_12))) (splitRadius (splitTime (splitRadius rowA2_13 rowA2_14) rowA2_15) (splitTime rowA2_16 rowA2_17))) (splitTime (splitTime (splitRadius (splitTime (splitRadius rowA2_18 rowA2_19) rowA2_20) (splitRadius rowA2_21 rowA2_22)) (splitRadius rowA2_23 rowA2_24)) (splitRadius rowA2_25 rowA2_26)))

end Borcea.EndpointShape.MidPlanes
