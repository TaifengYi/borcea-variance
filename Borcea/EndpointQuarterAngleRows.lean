import Mathlib.Tactic
namespace Borcea

/-- Certified drift and quadratic angle rows for the quarter disk. The signed
third-moment inequality eliminates the two extreme moments occurring together. -/
theorem quarter_drift_angles {j y r : ℝ}
    (hj : 23/100≤j) (ju : j≤393/1000) (hy : 0≤y) (yu : y≤1)
    (hs : (1-2*j)^2+y^2≤1) (hr : 0≤r) (hu : r≤1/6) (hd : j≤r*(65/32+(1/2)*(1-(243/250)*j)))
    (hproj : j^2≤r*((65/32)*j+(1/2)*(367/500+(111/400)*j-(3/4)*y))) :
    ∃ d v : ℝ, 0≤d ∧ d≤1 ∧ 0≤v ∧ v≤1 ∧ d*(5/6+(3/10)*y)≤r ∧
      (1-v^2)*y≤2*v*(1-2*j) ∧ (1-(11/20)*d)*v≤11/20+d := by
  have jp : 0<j := by linarith only [hj]
  have cap (l u Y T K : ℝ) (hl : l≤j) (hh : j≤u) (hY : Y≤y)
      (hT : 0≤T) (htop : 367/500+111/400*u-(3/4)*Y≤T*l)
      (hK : 65/32+(1/2)*(1-(243/250)*l)≤K ∨ 65/32+(1/2)*T≤K) : j≤K*r := by
    rcases hK with h | h
    · nlinarith only [hd,mul_le_mul_of_nonneg_left hl hr,mul_le_mul_of_nonneg_left h hr]
    · have base : 367/500+(111/400)*j-(3/4)*y≤T*j := by
        nlinarith only [hh,hY,htop,mul_le_mul_of_nonneg_left hl hT]
      apply (mul_le_mul_iff_left₀ jp).mp
      nlinarith only [hproj,mul_le_mul_of_nonneg_left base hr,
        mul_le_mul_of_nonneg_right h (mul_nonneg hr jp.le)]
  have cell (l u Y K d v : ℝ) (hl : l≤j) (hh : j≤u) (hY : y≤Y) (hp : 0<K) (h : j≤K*r)
      (d0 : 0≤d) (d1 : d≤1) (v0 : 0≤v) (v1 : v≤1) (c1 : K*d*(5/6+(3/10)*Y)≤l)
      (c2 : (1-v^2)*Y≤2*v*(1-2*u)) (c3 : (1-(11/20)*d)*v≤11/20+d) :
      ∃ d v : ℝ, 0≤d ∧ d≤1 ∧ 0≤v ∧ v≤1 ∧ d*(5/6+(3/10)*y)≤r ∧
        (1-v^2)*y≤2*v*(1-2*j) ∧ (1-(11/20)*d)*v≤11/20+d := by
    refine ⟨d,v,d0,d1,v0,v1,?_,?_,c3⟩
    · apply (mul_le_mul_iff_right₀ hp).mp; nlinarith only [c1,hl,h,mul_le_mul_of_nonneg_left hY (mul_nonneg hp.le d0)]
    · have c := pow_le_pow_left₀ v0 v1 2
      nlinarith only [c2,mul_le_mul_of_nonneg_left hY (show 0≤1-v^2 by linarith only [c]),
        mul_le_mul_of_nonneg_left hh v0]
  have empty (u Y : ℝ) (hh : j≤u) (hY : Y≤y) (h0 : 0≤Y) (h1 : 0≤1-2*u)
      (h2 : 1<(1-2*u)^2+Y^2) : False := by
    nlinarith only [hs,h2,pow_le_pow_left₀ h0 hY 2,pow_le_pow_left₀ h1
      (show 1-2*u≤1-2*j by linarith only [hh]) 2]
  by_cases b1 : y≤(1/2)
  ·
    have hcap := cap (23/100) (393/1000) 0 (916367/250000) (2419471/1000000) hj ju hy (by norm_num) (by norm_num) (by norm_num)
    apply cell (23/100) (393/1000) (1/2) (2419471/1000000) (96673/1000000) (659743/1000000) hj ju b1 (by norm_num) hcap <;> norm_num
  ·
    by_cases b2 : j≤(623/2000)
    ·
      by_cases b3 : y≤(3/4)
      ·
        have hcap := cap (23/100) (623/2000) (1/2) (968351/500000) (2419471/1000000) hj b2 (le_of_not_ge b1) (by norm_num) (by norm_num) (by norm_num)
        apply cell (23/100) (623/2000) (3/4) (2419471/1000000) (44911/500000) (616563/1000000) hj b2 b3 (by norm_num) hcap <;> norm_num
      ·
        by_cases b4 : j≤(1083/4000)
        ·
          have hcap := cap (23/100) (1083/4000) (3/4) (536159/500000) (2419471/1000000) hj b4 (le_of_not_ge b3) (by norm_num) (by norm_num) (by norm_num)
          apply cell (23/100) (1083/4000) 1 (2419471/1000000) (41939/500000) (320801/500000) hj b4 yu (by norm_num) hcap <;> norm_num
        ·
          by_cases b5 : y≤(7/8)
          ·
            have hcap := cap (1083/4000) (623/2000) (3/4) (238173/250000) (1199833/500000) (le_of_not_ge b4) b2 (le_of_not_ge b3) (by norm_num) (by norm_num) (by norm_num)
            apply cell (1083/4000) (623/2000) (7/8) (1199833/500000) (102961/1000000) (658013/1000000) (le_of_not_ge b4) b2 b5 (by norm_num) hcap <;> norm_num
          ·
            by_cases b6 : j≤(2329/8000)
            ·
              have hcap := cap (1083/4000) (2329/8000) (7/8) (585549/1000000) (92961/40000) (le_of_not_ge b4) b6 (le_of_not_ge b5) (by norm_num) (by norm_num) (by norm_num)
              apply cell (1083/4000) (2329/8000) 1 (92961/40000) (51397/500000) (666001/1000000) (le_of_not_ge b4) b6 yu (by norm_num) hcap <;> norm_num
            ·
              have hcap := cap (2329/8000) (623/2000) (7/8) (563989/1000000) (462649/200000) (le_of_not_ge b6) b2 (le_of_not_ge b5) (by norm_num) (by norm_num) (by norm_num)
              apply cell (2329/8000) (623/2000) 1 (462649/200000) (22209/200000) (138341/200000) (le_of_not_ge b6) b2 yu (by norm_num) hcap <;> norm_num
    ·
      by_cases b7 : y≤(3/4)
      ·
        by_cases b8 : j≤(1409/4000)
        ·
          have hcap := cap (623/2000) (1409/4000) (1/2) (1466291/1000000) (1189931/500000) (le_of_not_ge b2) b8 (le_of_not_ge b1) (by norm_num) (by norm_num) (by norm_num)
          apply cell (623/2000) (1409/4000) (3/4) (1189931/500000) (4947/40000) (34041/50000) (le_of_not_ge b2) b8 b7 (by norm_num) hcap <;> norm_num
        ·
          by_cases b9 : y≤(5/8)
          ·
            have hcap := cap (1409/4000) (393/1000) (1/2) (664383/500000) (2360057/1000000) (le_of_not_ge b8) ju (le_of_not_ge b1) (by norm_num) (by norm_num) (by norm_num)
            apply cell (1409/4000) (393/1000) (5/8) (2360057/1000000) (4569/31250) (142919/200000) (le_of_not_ge b8) ju b9 (by norm_num) hcap <;> norm_num
          ·
            by_cases b10 : j≤(2981/8000)
            ·
              have hcap := cap (1409/4000) (2981/8000) (5/8) (130821/125000) (2360057/1000000) (le_of_not_ge b8) b10 (le_of_not_ge b9) (by norm_num) (by norm_num) (by norm_num)
              apply cell (1409/4000) (2981/8000) (3/4) (2360057/1000000) (35257/250000) (358223/500000) (le_of_not_ge b8) b10 b7 (by norm_num) hcap <;> norm_num
            ·
              have hcap := cap (2981/8000) (393/1000) (5/8) (251129/250000) (470031/200000) (le_of_not_ge b10) ju (le_of_not_ge b9) (by norm_num) (by norm_num) (by norm_num)
              apply cell (2981/8000) (393/1000) (3/4) (470031/200000) (74907/500000) (377289/500000) (le_of_not_ge b10) ju b7 (by norm_num) hcap <;> norm_num
      ·
        by_cases b11 : j≤(1409/4000)
        ·
          by_cases b12 : y≤(7/8)
          ·
            by_cases b13 : j≤(531/1600)
            ·
              have hcap := cap (623/2000) (531/1600) (3/4) (846213/1000000) (1189931/500000) (le_of_not_ge b2) b13 (le_of_not_ge b7) (by norm_num) (by norm_num) (by norm_num)
              apply cell (623/2000) (531/1600) (7/8) (1189931/500000) (119443/1000000) (687011/1000000) (le_of_not_ge b2) b13 b12 (by norm_num) hcap <;> norm_num
            ·
              have hcap := cap (531/1600) (1409/4000) (3/4) (405649/500000) (2369959/1000000) (le_of_not_ge b13) b11 (le_of_not_ge b7) (by norm_num) (by norm_num) (by norm_num)
              apply cell (531/1600) (1409/4000) (7/8) (2369959/1000000) (127787/1000000) (179443/250000) (le_of_not_ge b13) b11 b12 (by norm_num) hcap <;> norm_num
          ·
            by_cases b14 : j≤(531/1600)
            ·
              by_cases b15 : y≤(15/16)
              ·
                have hcap := cap (623/2000) (531/1600) (7/8) (2181/4000) (575969/250000) (le_of_not_ge b2) b14 (le_of_not_ge b12) (by norm_num) (by norm_num) (by norm_num)
                apply cell (623/2000) (531/1600) (15/16) (575969/250000) (121307/1000000) (703709/1000000) (le_of_not_ge b2) b14 b15 (by norm_num) hcap <;> norm_num
              ·
                have hcap := cap (623/2000) (531/1600) (15/16) (394769/1000000) (445727/200000) (le_of_not_ge b2) b14 (le_of_not_ge b15) (by norm_num) (by norm_num) (by norm_num)
                apply cell (623/2000) (531/1600) 1 (445727/200000) (123327/1000000) (718769/1000000) (le_of_not_ge b2) b14 yu (by norm_num) hcap <;> norm_num
            ·
              by_cases b16 : y≤(15/16)
              ·
                by_cases b17 : j≤(342063/1000000)
                ·
                  have hcap := cap (531/1600) (342063/1000000) (7/8) (260147/500000) (1145699/500000) (le_of_not_ge b14) b17 (le_of_not_ge b12) (by norm_num) (by norm_num) (by norm_num)
                  apply cell (531/1600) (342063/1000000) (15/16) (1145699/500000) (25989/200000) (22447/31250) (le_of_not_ge b14) b17 b16 (by norm_num) hcap <;> norm_num
                ·
                  have hcap := cap (342063/1000000) (1409/4000) (7/8) (256531/500000) (1143891/500000) (le_of_not_ge b17) b11 (le_of_not_ge b12) (by norm_num) (by norm_num) (by norm_num)
                  apply cell (342063/1000000) (1409/4000) (15/16) (1143891/500000) (67073/500000) (7333/10000) (le_of_not_ge b17) b11 b16 (by norm_num) hcap <;> norm_num
              ·
                by_cases b18 : j≤(342063/1000000)
                ·
                  have hcap := cap (531/1600) (342063/1000000) (15/16) (379051/1000000) (277597/125000) (le_of_not_ge b14) b18 (le_of_not_ge b16) (by norm_num) (by norm_num) (by norm_num)
                  apply cell (531/1600) (342063/1000000) 1 (277597/125000) (131859/1000000) (732829/1000000) (le_of_not_ge b14) b18 yu (by norm_num) hcap <;> norm_num
                ·
                  by_cases b19 : y≤(31/32)
                  ·
                    have hcap := cap (342063/1000000) (1409/4000) (15/16) (188013/500000) (34676/15625) (le_of_not_ge b18) b11 (le_of_not_ge b16) (by norm_num) (by norm_num) (by norm_num)
                    apply cell (342063/1000000) (1409/4000) (31/32) (34676/15625) (68567/500000) (92557/125000) (le_of_not_ge b18) b11 b19 (by norm_num) hcap <;> norm_num
                  ·
                    exact False.elim (empty (1409/4000) (31/32) b11 (le_of_not_ge b19) (by norm_num) (by norm_num) (by norm_num))
        ·
          by_cases b20 : y≤(7/8)
          ·
            by_cases b21 : j≤(2981/8000)
            ·
              by_cases b22 : y≤(13/16)
              ·
                have hcap := cap (1409/4000) (2981/8000) (3/4) (390211/500000) (2360057/1000000) (le_of_not_ge b11) b21 (le_of_not_ge b7) (by norm_num) (by norm_num) (by norm_num)
                apply cell (1409/4000) (2981/8000) (13/16) (2360057/1000000) (138573/1000000) (734463/1000000) (le_of_not_ge b11) b21 b22 (by norm_num) hcap <;> norm_num
              ·
                by_cases b23 : j≤(362437/1000000)
                ·
                  have hcap := cap (1409/4000) (362437/1000000) (13/16) (639323/1000000) (36733/15625) (le_of_not_ge b11) b23 (le_of_not_ge b22) (by norm_num) (by norm_num) (by norm_num)
                  apply cell (1409/4000) (362437/1000000) (7/8) (36733/15625) (136731/1000000) (733839/1000000) (le_of_not_ge b11) b23 b20 (by norm_num) hcap <;> norm_num
                ·
                  by_cases b24 : y≤(27/32)
                  ·
                    have hcap := cap (362437/1000000) (2981/8000) (13/16) (314577/500000) (586457/250000) (le_of_not_ge b23) b21 (le_of_not_ge b22) (by norm_num) (by norm_num) (by norm_num)
                    apply cell (362437/1000000) (2981/8000) (27/32) (586457/250000) (142207/1000000) (37133/50000) (le_of_not_ge b23) b21 b24 (by norm_num) hcap <;> norm_num
                  ·
                    have hcap := cap (362437/1000000) (2981/8000) (27/32) (564487/1000000) (1156747/500000) (le_of_not_ge b23) b21 (le_of_not_ge b24) (by norm_num) (by norm_num) (by norm_num)
                    apply cell (362437/1000000) (2981/8000) (7/8) (1156747/500000) (142961/1000000) (375189/500000) (le_of_not_ge b23) b21 b20 (by norm_num) hcap <;> norm_num
            ·
              by_cases b25 : y≤(13/16)
              ·
                by_cases b26 : j≤(382813/1000000)
                ·
                  have hcap := cap (2981/8000) (382813/1000000) (3/4) (93167/125000) (470031/200000) (le_of_not_ge b21) b26 (le_of_not_ge b7) (by norm_num) (by norm_num) (by norm_num)
                  apply cell (2981/8000) (382813/1000000) (13/16) (470031/200000) (73603/500000) (376157/500000) (le_of_not_ge b21) b26 b25 (by norm_num) hcap <;> norm_num
                ·
                  by_cases b27 : y≤(25/32)
                  ·
                    have hcap := cap (382813/1000000) (393/1000) (3/4) (183221/250000) (2345203/1000000) (le_of_not_ge b26) ju (le_of_not_ge b7) (by norm_num) (by norm_num) (by norm_num)
                    apply cell (382813/1000000) (393/1000) (25/32) (2345203/1000000) (152881/1000000) (381459/500000) (le_of_not_ge b26) ju b27 (by norm_num) hcap <;> norm_num
                  ·
                    by_cases b28 : j≤(387907/1000000)
                    ·
                      have hcap := cap (382813/1000000) (387907/1000000) (25/32) (10437/15625) (2345203/1000000) (le_of_not_ge b26) b28 (le_of_not_ge b27) (by norm_num) (by norm_num) (by norm_num)
                      apply cell (382813/1000000) (387907/1000000) (13/16) (2345203/1000000) (3031/20000) (761447/1000000) (le_of_not_ge b26) b28 b25 (by norm_num) hcap <;> norm_num
                    ·
                      by_cases b29 : y≤(51/64)
                      ·
                        have hcap := cap (387907/1000000) (393/1000) (25/32) (16571/25000) (292841/125000) (le_of_not_ge b28) ju (le_of_not_ge b27) (by norm_num) (by norm_num) (by norm_num)
                        apply cell (387907/1000000) (393/1000) (51/64) (292841/125000) (154401/1000000) (766883/1000000) (le_of_not_ge b28) ju b29 (by norm_num) hcap <;> norm_num
                      ·
                        by_cases b30 : j≤(195227/500000)
                        ·
                          have hcap := cap (387907/1000000) (195227/500000) (51/64) (78851/125000) (292841/125000) (le_of_not_ge b28) b30 (le_of_not_ge b29) (by norm_num) (by norm_num) (by norm_num)
                          apply cell (387907/1000000) (195227/500000) (13/16) (292841/125000) (153729/1000000) (766067/1000000) (le_of_not_ge b28) b30 b25 (by norm_num) hcap <;> norm_num
                        ·
                          have hcap := cap (195227/500000) (393/1000) (51/64) (628503/1000000) (234149/100000) (le_of_not_ge b30) ju (le_of_not_ge b29) (by norm_num) (by norm_num) (by norm_num)
                          exfalso; nlinarith only [hcap,hu,(le_of_not_ge b30)]
              ·
                by_cases b31 : j≤(382813/1000000)
                ·
                  by_cases b32 : y≤(27/32)
                  ·
                    by_cases b33 : j≤(377719/1000000)
                    ·
                      have hcap := cap (2981/8000) (377719/1000000) (13/16) (307873/500000) (584781/250000) (le_of_not_ge b21) b33 (le_of_not_ge b25) (by norm_num) (by norm_num) (by norm_num)
                      apply cell (2981/8000) (377719/1000000) (27/32) (584781/250000) (2291/15625) (751309/1000000) (le_of_not_ge b21) b33 b32 (by norm_num) hcap <;> norm_num
                    ·
                      have hcap := cap (377719/1000000) (382813/1000000) (13/16) (38199/62500) (2336843/1000000) (le_of_not_ge b33) b31 (le_of_not_ge b25) (by norm_num) (by norm_num) (by norm_num)
                      apply cell (377719/1000000) (382813/1000000) (27/32) (2336843/1000000) (148773/1000000) (760087/1000000) (le_of_not_ge b33) b31 b32 (by norm_num) hcap <;> norm_num
                  ·
                    by_cases b34 : j≤(377719/1000000)
                    ·
                      have hcap := cap (2981/8000) (377719/1000000) (27/32) (552847/1000000) (1153837/500000) (le_of_not_ge b21) b34 (le_of_not_ge b32) (by norm_num) (by norm_num) (by norm_num)
                      apply cell (2981/8000) (377719/1000000) (7/8) (1153837/500000) (2947/20000) (758827/1000000) (le_of_not_ge b21) b34 b20 (by norm_num) hcap <;> norm_num
                    ·
                      by_cases b35 : y≤(55/64)
                      ·
                        by_cases b36 : j≤(190133/500000)
                        ·
                          have hcap := cap (377719/1000000) (190133/500000) (27/32) (547263/1000000) (1152441/500000) (le_of_not_ge b34) b36 (le_of_not_ge b32) (by norm_num) (by norm_num) (by norm_num)
                          apply cell (377719/1000000) (190133/500000) (55/64) (1152441/500000) (37547/250000) (151889/200000) (le_of_not_ge b34) b36 b35 (by norm_num) hcap <;> norm_num
                        ·
                          have hcap := cap (190133/500000) (382813/1000000) (27/32) (34091/62500) (2303979/1000000) (le_of_not_ge b36) b31 (le_of_not_ge b32) (by norm_num) (by norm_num) (by norm_num)
                          apply cell (190133/500000) (382813/1000000) (55/64) (2303979/1000000) (7563/50000) (763797/1000000) (le_of_not_ge b36) b31 b35 (by norm_num) hcap <;> norm_num
                      ·
                        by_cases b37 : j≤(190133/500000)
                        ·
                          have hcap := cap (377719/1000000) (190133/500000) (55/64) (258119/500000) (228937/100000) (le_of_not_ge b34) b37 (le_of_not_ge b35) (by norm_num) (by norm_num) (by norm_num)
                          apply cell (377719/1000000) (190133/500000) (7/8) (228937/100000) (150559/1000000) (95387/125000) (le_of_not_ge b34) b37 b20 (by norm_num) hcap <;> norm_num
                        ·
                          by_cases b38 : y≤(216797/250000)
                          ·
                            have hcap := cap (190133/500000) (382813/1000000) (55/64) (514639/1000000) (228857/100000) (le_of_not_ge b37) b31 (le_of_not_ge b35) (by norm_num) (by norm_num) (by norm_num)
                            apply cell (190133/500000) (382813/1000000) (216797/250000) (228857/100000) (9497/62500) (765611/1000000) (le_of_not_ge b37) b31 b38 (by norm_num) hcap <;> norm_num
                          ·
                            have hcap := cap (190133/500000) (382813/1000000) (216797/250000) (499229/1000000) (456173/200000) (le_of_not_ge b37) b31 (le_of_not_ge b38) (by norm_num) (by norm_num) (by norm_num)
                            exfalso; nlinarith only [hcap,hu,(le_of_not_ge b37)]
                ·
                  by_cases b39 : y≤(27/32)
                  ·
                    by_cases b40 : j≤(387907/1000000)
                    ·
                      by_cases b41 : y≤(53/64)
                      ·
                        have hcap := cap (382813/1000000) (387907/1000000) (13/16) (75843/125000) (2334623/1000000) (le_of_not_ge b31) b40 (le_of_not_ge b25) (by norm_num) (by norm_num) (by norm_num)
                        apply cell (382813/1000000) (387907/1000000) (53/64) (2334623/1000000) (151577/1000000) (765281/1000000) (le_of_not_ge b31) b40 b41 (by norm_num) hcap <;> norm_num
                      ·
                        by_cases b42 : j≤(4817/12500)
                        ·
                          have hcap := cap (382813/1000000) (4817/12500) (53/64) (114857/200000) (2318393/1000000) (le_of_not_ge b31) b42 (le_of_not_ge b41) (by norm_num) (by norm_num) (by norm_num)
                          apply cell (382813/1000000) (4817/12500) (27/32) (2318393/1000000) (7599/50000) (30581/40000) (le_of_not_ge b31) b42 b39 (by norm_num) hcap <;> norm_num
                        ·
                          by_cases b43 : y≤(417969/500000)
                          ·
                            have hcap := cap (4817/12500) (387907/1000000) (53/64) (143081/250000) (2317413/1000000) (le_of_not_ge b42) b40 (le_of_not_ge b41) (by norm_num) (by norm_num) (by norm_num)
                            apply cell (4817/12500) (387907/1000000) (417969/500000) (2317413/1000000) (76693/500000) (767153/1000000) (le_of_not_ge b42) b40 b43 (by norm_num) hcap <;> norm_num
                          ·
                            have hcap := cap (4817/12500) (387907/1000000) (417969/500000) (278559/500000) (230981/100000) (le_of_not_ge b42) b40 (le_of_not_ge b43) (by norm_num) (by norm_num) (by norm_num)
                            exfalso; nlinarith only [hcap,hu,(le_of_not_ge b42)]
                    ·
                      by_cases b44 : y≤(53/64)
                      ·
                        by_cases b45 : j≤(195227/500000)
                        ·
                          by_cases b46 : y≤(820313/1000000)
                          ·
                            have hcap := cap (387907/1000000) (195227/500000) (13/16) (300299/500000) (46631/20000) (le_of_not_ge b40) b45 (le_of_not_ge b25) (by norm_num) (by norm_num) (by norm_num)
                            apply cell (387907/1000000) (195227/500000) (820313/1000000) (46631/20000) (15413/100000) (76797/100000) (le_of_not_ge b40) b45 b46 (by norm_num) hcap <;> norm_num
                          ·
                            have hcap := cap (387907/1000000) (195227/500000) (820313/1000000) (146373/250000) (2323997/1000000) (le_of_not_ge b40) b45 (le_of_not_ge b46) (by norm_num) (by norm_num) (by norm_num)
                            exfalso; nlinarith only [hcap,hu,(le_of_not_ge b40)]
                        ·
                          have hcap := cap (195227/500000) (393/1000) (13/16) (59849/100000) (36414/15625) (le_of_not_ge b45) ju (le_of_not_ge b25) (by norm_num) (by norm_num) (by norm_num)
                          exfalso; nlinarith only [hcap,hu,(le_of_not_ge b45)]
                      ·
                        have hcap := cap (387907/1000000) (393/1000) (53/64) (572209/1000000) (463471/200000) (le_of_not_ge b40) ju (le_of_not_ge b44) (by norm_num) (by norm_num) (by norm_num)
                        exfalso; nlinarith only [hcap,hu,(le_of_not_ge b40)]
                  ·
                    by_cases b47 : j≤(387907/1000000)
                    ·
                      by_cases b48 : y≤(55/64)
                      ·
                        by_cases b49 : j≤(4817/12500)
                        ·
                          by_cases b50 : y≤(851563/1000000)
                          ·
                            have hcap := cap (382813/1000000) (4817/12500) (27/32) (543673/1000000) (2303087/1000000) (le_of_not_ge b31) b49 (le_of_not_ge b39) (by norm_num) (by norm_num) (by norm_num)
                            apply cell (382813/1000000) (4817/12500) (851563/1000000) (2303087/1000000) (7633/50000) (766367/1000000) (le_of_not_ge b31) b49 b50 (by norm_num) hcap <;> norm_num
                          ·
                            have hcap := cap (382813/1000000) (4817/12500) (851563/1000000) (264183/500000) (1147717/500000) (le_of_not_ge b31) b49 (le_of_not_ge b50) (by norm_num) (by norm_num) (by norm_num)
                            exfalso; nlinarith only [hcap,hu,(le_of_not_ge b31)]
                        ·
                          have hcap := cap (4817/12500) (387907/1000000) (27/32) (270957/500000) (35972/15625) (le_of_not_ge b49) b47 (le_of_not_ge b39) (by norm_num) (by norm_num) (by norm_num)
                          exfalso; nlinarith only [hcap,hu,(le_of_not_ge b49)]
                      ·
                        have hcap := cap (382813/1000000) (387907/1000000) (55/64) (514907/1000000) (35761/15625) (le_of_not_ge b31) b47 (le_of_not_ge b48) (by norm_num) (by norm_num) (by norm_num)
                        exfalso; nlinarith only [hcap,hu,(le_of_not_ge b31)]
                    ·
                      have hcap := cap (387907/1000000) (393/1000) (27/32) (541999/1000000) (9209/4000) (le_of_not_ge b47) ju (le_of_not_ge b39) (by norm_num) (by norm_num) (by norm_num)
                      exfalso; nlinarith only [hcap,hu,(le_of_not_ge b47)]
          ·
            by_cases b51 : j≤(2981/8000)
            ·
              by_cases b52 : y≤(15/16)
              ·
                by_cases b53 : j≤(362437/1000000)
                ·
                  by_cases b54 : y≤(29/32)
                  ·
                    have hcap := cap (1409/4000) (362437/1000000) (7/8) (81/160) (285547/125000) (le_of_not_ge b11) b53 (le_of_not_ge b20) (by norm_num) (by norm_num) (by norm_num)
                    apply cell (1409/4000) (362437/1000000) (29/32) (285547/125000) (436/3125) (18537/25000) (le_of_not_ge b11) b53 b54 (by norm_num) hcap <;> norm_num
                  ·
                    by_cases b55 : j≤(11167/31250)
                    ·
                      have hcap := cap (1409/4000) (11167/31250) (29/32) (435701/1000000) (2249101/1000000) (le_of_not_ge b11) b55 (le_of_not_ge b54) (by norm_num) (by norm_num) (by norm_num)
                      apply cell (1409/4000) (11167/31250) (15/16) (2249101/1000000) (140517/1000000) (92619/125000) (le_of_not_ge b11) b55 b52 (by norm_num) hcap <;> norm_num
                    ·
                      have hcap := cap (11167/31250) (362437/1000000) (29/32) (86689/200000) (2247973/1000000) (le_of_not_ge b55) b53 (le_of_not_ge b54) (by norm_num) (by norm_num) (by norm_num)
                      apply cell (11167/31250) (362437/1000000) (15/16) (2247973/1000000) (7131/50000) (149741/200000) (le_of_not_ge b55) b53 b52 (by norm_num) hcap <;> norm_num
                ·
                  by_cases b56 : y≤(29/32)
                  ·
                    by_cases b57 : j≤(367531/1000000)
                    ·
                      have hcap := cap (362437/1000000) (367531/1000000) (7/8) (495921/1000000) (2279211/1000000) (le_of_not_ge b53) b57 (le_of_not_ge b20) (by norm_num) (by norm_num) (by norm_num)
                      apply cell (362437/1000000) (367531/1000000) (29/32) (2279211/1000000) (143881/1000000) (93689/125000) (le_of_not_ge b53) b57 b56 (by norm_num) hcap <;> norm_num
                    ·
                      by_cases b58 : y≤(57/64)
                      ·
                        have hcap := cap (367531/1000000) (2981/8000) (7/8) (492893/1000000) (2277697/1000000) (le_of_not_ge b57) b51 (le_of_not_ge b20) (by norm_num) (by norm_num) (by norm_num)
                        apply cell (367531/1000000) (2981/8000) (57/64) (2277697/1000000) (73311/500000) (754069/1000000) (le_of_not_ge b57) b51 b58 (by norm_num) hcap <;> norm_num
                      ·
                        have hcap := cap (367531/1000000) (2981/8000) (57/64) (28813/62500) (452351/200000) (le_of_not_ge b57) b51 (le_of_not_ge b58) (by norm_num) (by norm_num) (by norm_num)
                        apply cell (367531/1000000) (2981/8000) (29/32) (452351/200000) (147029/1000000) (94707/125000) (le_of_not_ge b57) b51 b56 (by norm_num) hcap <;> norm_num
                  ·
                    by_cases b59 : j≤(367531/1000000)
                    ·
                      by_cases b60 : y≤(59/64)
                      ·
                        have hcap := cap (362437/1000000) (367531/1000000) (29/32) (215627/500000) (1123439/500000) (le_of_not_ge b53) b59 (le_of_not_ge b56) (by norm_num) (by norm_num) (by norm_num)
                        apply cell (362437/1000000) (367531/1000000) (59/64) (1123439/500000) (29067/200000) (11767/15625) (le_of_not_ge b53) b59 b60 (by norm_num) hcap <;> norm_num
                      ·
                        by_cases b61 : j≤(45623/125000)
                        ·
                          have hcap := cap (362437/1000000) (45623/125000) (59/64) (396971/1000000) (278717/125000) (le_of_not_ge b53) b61 (le_of_not_ge b60) (by norm_num) (by norm_num) (by norm_num)
                          apply cell (362437/1000000) (45623/125000) (15/16) (278717/125000) (36459/250000) (376311/500000) (le_of_not_ge b53) b61 b52 (by norm_num) hcap <;> norm_num
                        ·
                          have hcap := cap (45623/125000) (367531/1000000) (59/64) (396137/1000000) (2229319/1000000) (le_of_not_ge b61) b59 (le_of_not_ge b60) (by norm_num) (by norm_num) (by norm_num)
                          apply cell (45623/125000) (367531/1000000) (15/16) (2229319/1000000) (18361/125000) (151313/200000) (le_of_not_ge b61) b59 b52 (by norm_num) hcap <;> norm_num
                    ·
                      by_cases b62 : y≤(59/64)
                      ·
                        by_cases b63 : j≤(185039/500000)
                        ·
                          have hcap := cap (367531/1000000) (185039/500000) (29/32) (267/625) (2244851/1000000) (le_of_not_ge b59) b63 (le_of_not_ge b56) (by norm_num) (by norm_num) (by norm_num)
                          apply cell (367531/1000000) (185039/500000) (59/64) (2244851/1000000) (14751/100000) (757101/1000000) (le_of_not_ge b59) b63 b62 (by norm_num) hcap <;> norm_num
                        ·
                          by_cases b64 : y≤(914063/1000000)
                          ·
                            have hcap := cap (185039/500000) (2981/8000) (29/32) (42617/100000) (140271/62500) (le_of_not_ge b63) b51 (le_of_not_ge b56) (by norm_num) (by norm_num) (by norm_num)
                            apply cell (185039/500000) (2981/8000) (914063/1000000) (140271/62500) (148881/1000000) (759411/1000000) (le_of_not_ge b63) b51 b64 (by norm_num) hcap <;> norm_num
                          ·
                            have hcap := cap (185039/500000) (2981/8000) (914063/1000000) (12823/31250) (2236419/1000000) (le_of_not_ge b63) b51 (le_of_not_ge b64) (by norm_num) (by norm_num) (by norm_num)
                            apply cell (185039/500000) (2981/8000) (59/64) (2236419/1000000) (149093/1000000) (761141/1000000) (le_of_not_ge b63) b51 b62 (by norm_num) hcap <;> norm_num
                      ·
                        by_cases b65 : j≤(185039/500000)
                        ·
                          by_cases b66 : y≤(116211/125000)
                          ·
                            have hcap := cap (367531/1000000) (185039/500000) (59/64) (79063/200000) (557227/250000) (le_of_not_ge b59) b65 (le_of_not_ge b62) (by norm_num) (by norm_num) (by norm_num)
                            apply cell (367531/1000000) (185039/500000) (116211/125000) (557227/250000) (37063/250000) (758829/1000000) (le_of_not_ge b59) b65 b66 (by norm_num) hcap <;> norm_num
                          ·
                            have hcap := cap (367531/1000000) (185039/500000) (116211/125000) (94843/250000) (2220937/1000000) (le_of_not_ge b59) b65 (le_of_not_ge b66) (by norm_num) (by norm_num) (by norm_num)
                            apply cell (367531/1000000) (185039/500000) (15/16) (2220937/1000000) (18559/125000) (380267/500000) (le_of_not_ge b59) b65 b52 (by norm_num) hcap <;> norm_num
                        ·
                          by_cases b67 : y≤(116211/125000)
                          ·
                            by_cases b68 : j≤(46419/125000)
                            ·
                              have hcap := cap (185039/500000) (46419/125000) (59/64) (7871/20000) (1114013/500000) (le_of_not_ge b65) b68 (le_of_not_ge b62) (by norm_num) (by norm_num) (by norm_num)
                              apply cell (185039/500000) (46419/125000) (116211/125000) (1114013/500000) (149339/1000000) (152167/200000) (le_of_not_ge b65) b68 b67 (by norm_num) hcap <;> norm_num
                            ·
                              have hcap := cap (46419/125000) (2981/8000) (59/64) (393151/1000000) (1113913/500000) (le_of_not_ge b68) b51 (le_of_not_ge b62) (by norm_num) (by norm_num) (by norm_num)
                              exfalso; nlinarith only [hcap,hu,(le_of_not_ge b68)]
                          ·
                            by_cases b69 : j≤(46419/125000)
                            ·
                              have hcap := cap (185039/500000) (46419/125000) (116211/125000) (94429/250000) (2220109/1000000) (le_of_not_ge b65) b69 (le_of_not_ge b67) (by norm_num) (by norm_num) (by norm_num)
                              exfalso; nlinarith only [hcap,hu,(le_of_not_ge b65)]
                            ·
                              have hcap := cap (46419/125000) (2981/8000) (116211/125000) (377371/1000000) (69373/31250) (le_of_not_ge b69) b51 (le_of_not_ge b67) (by norm_num) (by norm_num) (by norm_num)
                              exfalso; nlinarith only [hcap,hu,(le_of_not_ge b69)]
              ·
                by_cases b70 : j≤(362437/1000000)
                ·
                  by_cases b71 : y≤(31/32)
                  ·
                    by_cases b72 : j≤(11167/31250)
                    ·
                      have hcap := cap (1409/4000) (11167/31250) (15/16) (92291/250000) (2215833/1000000) (le_of_not_ge b11) b72 (le_of_not_ge b52) (by norm_num) (by norm_num) (by norm_num)
                      apply cell (1409/4000) (11167/31250) (31/32) (2215833/1000000) (141437/1000000) (747953/1000000) (le_of_not_ge b11) b72 b71 (by norm_num) hcap <;> norm_num
                    ·
                      by_cases b73 : y≤(61/64)
                      ·
                        have hcap := cap (11167/31250) (362437/1000000) (15/16) (367857/1000000) (2215179/1000000) (le_of_not_ge b72) b70 (le_of_not_ge b52) (by norm_num) (by norm_num) (by norm_num)
                        apply cell (11167/31250) (362437/1000000) (61/64) (2215179/1000000) (72063/500000) (188043/250000) (le_of_not_ge b72) b70 b73 (by norm_num) hcap <;> norm_num
                      ·
                        by_cases b74 : j≤(359891/1000000)
                        ·
                          have hcap := cap (11167/31250) (359891/1000000) (61/64) (166543/500000) (1098897/500000) (le_of_not_ge b72) b74 (le_of_not_ge b73) (by norm_num) (by norm_num) (by norm_num)
                          apply cell (11167/31250) (359891/1000000) (31/32) (1098897/500000) (7233/50000) (375869/500000) (le_of_not_ge b72) b74 b71 (by norm_num) hcap <;> norm_num
                        ·
                          have hcap := cap (359891/1000000) (362437/1000000) (61/64) (83173/250000) (2197597/1000000) (le_of_not_ge b74) b70 (le_of_not_ge b73) (by norm_num) (by norm_num) (by norm_num)
                          apply cell (359891/1000000) (362437/1000000) (31/32) (2197597/1000000) (18213/125000) (377773/500000) (le_of_not_ge b74) b70 b71 (by norm_num) hcap <;> norm_num
                  ·
                    exact False.elim (empty (362437/1000000) (31/32) b70 (le_of_not_ge b71) (by norm_num) (by norm_num) (by norm_num))
                ·
                  by_cases b75 : y≤(31/32)
                  ·
                    by_cases b76 : j≤(367531/1000000)
                    ·
                      by_cases b77 : y≤(61/64)
                      ·
                        by_cases b78 : j≤(45623/125000)
                        ·
                          have hcap := cap (362437/1000000) (45623/125000) (15/16) (182319/500000) (221357/100000) (le_of_not_ge b70) b78 (le_of_not_ge b52) (by norm_num) (by norm_num) (by norm_num)
                          apply cell (362437/1000000) (45623/125000) (61/64) (221357/100000) (73143/500000) (756047/1000000) (le_of_not_ge b70) b78 b77 (by norm_num) hcap <;> norm_num
                        ·
                          by_cases b79 : y≤(945313/1000000)
                          ·
                            have hcap := cap (45623/125000) (367531/1000000) (15/16) (36403/100000) (1106633/500000) (le_of_not_ge b78) b76 (le_of_not_ge b52) (by norm_num) (by norm_num) (by norm_num)
                            apply cell (45623/125000) (367531/1000000) (945313/1000000) (1106633/500000) (147643/1000000) (758267/1000000) (le_of_not_ge b78) b76 b79 (by norm_num) hcap <;> norm_num
                          ·
                            by_cases b80 : j≤(183129/500000)
                            ·
                              have hcap := cap (45623/125000) (183129/500000) (945313/1000000) (347007/1000000) (1102377/500000) (le_of_not_ge b78) b80 (le_of_not_ge b79) (by norm_num) (by norm_num) (by norm_num)
                              apply cell (45623/125000) (183129/500000) (61/64) (1102377/500000) (147903/1000000) (378997/500000) (le_of_not_ge b78) b80 b77 (by norm_num) hcap <;> norm_num
                            ·
                              have hcap := cap (183129/500000) (367531/1000000) (945313/1000000) (69353/200000) (2204633/1000000) (le_of_not_ge b80) b76 (le_of_not_ge b79) (by norm_num) (by norm_num) (by norm_num)
                              apply cell (183129/500000) (367531/1000000) (61/64) (2204633/1000000) (148427/1000000) (759947/1000000) (le_of_not_ge b80) b76 b77 (by norm_num) hcap <;> norm_num
                      ·
                        by_cases b81 : j≤(45623/125000)
                        ·
                          by_cases b82 : y≤(480469/500000)
                          ·
                            have hcap := cap (362437/1000000) (45623/125000) (61/64) (66461/200000) (2197403/1000000) (le_of_not_ge b70) b81 (le_of_not_ge b77) (by norm_num) (by norm_num) (by norm_num)
                            apply cell (362437/1000000) (45623/125000) (480469/500000) (2197403/1000000) (73527/500000) (30309/40000) (le_of_not_ge b70) b81 b82 (by norm_num) hcap <;> norm_num
                          ·
                            by_cases b83 : j≤(363711/1000000)
                            ·
                              have hcap := cap (362437/1000000) (363711/1000000) (480469/500000) (157581/500000) (68401/31250) (le_of_not_ge b70) b83 (le_of_not_ge b82) (by norm_num) (by norm_num) (by norm_num)
                              apply cell (362437/1000000) (363711/1000000) (31/32) (68401/31250) (73661/500000) (757461/1000000) (le_of_not_ge b70) b83 b75 (by norm_num) hcap <;> norm_num
                            ·
                              have hcap := cap (363711/1000000) (45623/125000) (480469/500000) (31503/100000) (1094383/500000) (le_of_not_ge b83) b81 (le_of_not_ge b82) (by norm_num) (by norm_num) (by norm_num)
                              apply cell (363711/1000000) (45623/125000) (31/32) (1094383/500000) (29569/200000) (37969/50000) (le_of_not_ge b83) b81 b75 (by norm_num) hcap <;> norm_num
                        ·
                          by_cases b84 : y≤(480469/500000)
                          ·
                            by_cases b85 : j≤(183129/500000)
                            ·
                              have hcap := cap (45623/125000) (183129/500000) (61/64) (165477/500000) (274591/125000) (le_of_not_ge b81) b85 (le_of_not_ge b77) (by norm_num) (by norm_num) (by norm_num)
                              apply cell (45623/125000) (183129/500000) (480469/500000) (274591/125000) (148133/1000000) (379831/500000) (le_of_not_ge b81) b85 b84 (by norm_num) hcap <;> norm_num
                            ·
                              have hcap := cap (183129/500000) (367531/1000000) (61/64) (20673/62500) (439327/200000) (le_of_not_ge b85) b76 (le_of_not_ge b77) (by norm_num) (by norm_num) (by norm_num)
                              exfalso; nlinarith only [hcap,hu,(le_of_not_ge b85)]
                          ·
                            have hcap := cap (45623/125000) (367531/1000000) (480469/500000) (315867/1000000) (34206/15625) (le_of_not_ge b81) b76 (le_of_not_ge b84) (by norm_num) (by norm_num) (by norm_num)
                            exfalso; nlinarith only [hcap,hu,(le_of_not_ge b81)]
                    ·
                      by_cases b86 : y≤(61/64)
                      ·
                        by_cases b87 : j≤(185039/500000)
                        ·
                          by_cases b88 : y≤(945313/1000000)
                          ·
                            by_cases b89 : j≤(73761/200000)
                            ·
                              have hcap := cap (367531/1000000) (73761/200000) (15/16) (362469/1000000) (442497/200000) (le_of_not_ge b76) b89 (le_of_not_ge b52) (by norm_num) (by norm_num) (by norm_num)
                              apply cell (367531/1000000) (73761/200000) (945313/1000000) (442497/200000) (74363/500000) (760239/1000000) (le_of_not_ge b76) b89 b88 (by norm_num) hcap <;> norm_num
                            ·
                              have hcap := cap (73761/200000) (185039/500000) (15/16) (14487/40000) (1106169/500000) (le_of_not_ge b89) b87 (le_of_not_ge b52) (by norm_num) (by norm_num) (by norm_num)
                              exfalso; nlinarith only [hcap,hu,(le_of_not_ge b89)]
                          ·
                            have hcap := cap (367531/1000000) (185039/500000) (945313/1000000) (347487/1000000) (1102497/500000) (le_of_not_ge b76) b87 (le_of_not_ge b88) (by norm_num) (by norm_num) (by norm_num)
                            exfalso; nlinarith only [hcap,hu,(le_of_not_ge b76)]
                        ·
                          have hcap := cap (185039/500000) (2981/8000) (15/16) (362839/1000000) (221267/100000) (le_of_not_ge b87) b51 (le_of_not_ge b52) (by norm_num) (by norm_num) (by norm_num)
                          exfalso; nlinarith only [hcap,hu,(le_of_not_ge b87)]
                      ·
                        have hcap := cap (367531/1000000) (2981/8000) (61/64) (83367/250000) (439597/200000) (le_of_not_ge b76) b51 (le_of_not_ge b86) (by norm_num) (by norm_num) (by norm_num)
                        exfalso; nlinarith only [hcap,hu,(le_of_not_ge b76)]
                  ·
                    exact False.elim (empty (2981/8000) (31/32) b51 (le_of_not_ge b75) (by norm_num) (by norm_num) (by norm_num))
            ·
              by_cases b90 : y≤(15/16)
              ·
                by_cases b91 : j≤(382813/1000000)
                ·
                  by_cases b92 : y≤(29/32)
                  ·
                    by_cases b93 : j≤(377719/1000000)
                    ·
                      by_cases b94 : y≤(57/64)
                      ·
                        by_cases b95 : j≤(93793/250000)
                        ·
                          have hcap := cap (2981/8000) (93793/250000) (7/8) (122013/250000) (2275277/1000000) (le_of_not_ge b51) b95 (le_of_not_ge b20) (by norm_num) (by norm_num) (by norm_num)
                          apply cell (2981/8000) (93793/250000) (57/64) (2275277/1000000) (37203/250000) (758231/1000000) (le_of_not_ge b51) b95 b94 (by norm_num) hcap <;> norm_num
                        ·
                          have hcap := cap (93793/250000) (377719/1000000) (7/8) (486623/1000000) (1137281/500000) (le_of_not_ge b95) b93 (le_of_not_ge b20) (by norm_num) (by norm_num) (by norm_num)
                          apply cell (93793/250000) (377719/1000000) (57/64) (1137281/500000) (37469/250000) (762421/1000000) (le_of_not_ge b95) b93 b94 (by norm_num) hcap <;> norm_num
                      ·
                        by_cases b96 : j≤(93793/250000)
                        ·
                          by_cases b97 : y≤(449219/500000)
                          ·
                            have hcap := cap (2981/8000) (93793/250000) (57/64) (456603/1000000) (70611/31250) (le_of_not_ge b51) b96 (le_of_not_ge b94) (by norm_num) (by norm_num) (by norm_num)
                            apply cell (2981/8000) (93793/250000) (449219/500000) (70611/31250) (149529/1000000) (760013/1000000) (le_of_not_ge b51) b96 b97 (by norm_num) hcap <;> norm_num
                          ·
                            have hcap := cap (2981/8000) (93793/250000) (449219/500000) (440877/1000000) (2251689/1000000) (le_of_not_ge b51) b96 (le_of_not_ge b97) (by norm_num) (by norm_num) (by norm_num)
                            apply cell (2981/8000) (93793/250000) (29/32) (2251689/1000000) (149733/1000000) (761769/1000000) (le_of_not_ge b51) b96 b92 (by norm_num) hcap <;> norm_num
                        ·
                          by_cases b98 : y≤(449219/500000)
                          ·
                            by_cases b99 : j≤(188223/500000)
                            ·
                              have hcap := cap (93793/250000) (188223/500000) (57/64) (90889/200000) (2258473/1000000) (le_of_not_ge b96) b99 (le_of_not_ge b94) (by norm_num) (by norm_num) (by norm_num)
                              apply cell (93793/250000) (188223/500000) (449219/500000) (2258473/1000000) (150623/1000000) (762093/1000000) (le_of_not_ge b96) b99 b98 (by norm_num) hcap <;> norm_num
                            ·
                              have hcap := cap (188223/500000) (377719/1000000) (57/64) (226923/500000) (1129087/500000) (le_of_not_ge b99) b93 (le_of_not_ge b94) (by norm_num) (by norm_num) (by norm_num)
                              exfalso; nlinarith only [hcap,hu,(le_of_not_ge b99)]
                          ·
                            by_cases b100 : j≤(188223/500000)
                            ·
                              have hcap := cap (93793/250000) (188223/500000) (449219/500000) (438827/1000000) (281333/125000) (le_of_not_ge b96) b100 (le_of_not_ge b98) (by norm_num) (by norm_num) (by norm_num)
                              exfalso; nlinarith only [hcap,hu,(le_of_not_ge b96)]
                            ·
                              have hcap := cap (188223/500000) (377719/1000000) (449219/500000) (10957/25000) (2250391/1000000) (le_of_not_ge b100) b93 (le_of_not_ge b98) (by norm_num) (by norm_num) (by norm_num)
                              exfalso; nlinarith only [hcap,hu,(le_of_not_ge b100)]
                    ·
                      by_cases b101 : y≤(57/64)
                      ·
                        by_cases b102 : j≤(190133/500000)
                        ·
                          by_cases b103 : y≤(882813/1000000)
                          ·
                            have hcap := cap (377719/1000000) (190133/500000) (7/8) (485213/1000000) (2273857/1000000) (le_of_not_ge b93) b102 (le_of_not_ge b20) (by norm_num) (by norm_num) (by norm_num)
                            apply cell (377719/1000000) (190133/500000) (882813/1000000) (2273857/1000000) (151263/1000000) (382441/500000) (le_of_not_ge b93) b102 b103 (by norm_num) hcap <;> norm_num
                          ·
                            have hcap := cap (377719/1000000) (190133/500000) (882813/1000000) (469699/1000000) (22661/10000) (le_of_not_ge b93) b102 (le_of_not_ge b103) (by norm_num) (by norm_num) (by norm_num)
                            exfalso; nlinarith only [hcap,hu,(le_of_not_ge b93)]
                        ·
                          have hcap := cap (190133/500000) (382813/1000000) (7/8) (483821/1000000) (2273161/1000000) (le_of_not_ge b102) b91 (le_of_not_ge b20) (by norm_num) (by norm_num) (by norm_num)
                          exfalso; nlinarith only [hcap,hu,(le_of_not_ge b102)]
                      ·
                        have hcap := cap (377719/1000000) (382813/1000000) (57/64) (456059/1000000) (28241/12500) (le_of_not_ge b93) b91 (le_of_not_ge b101) (by norm_num) (by norm_num) (by norm_num)
                        exfalso; nlinarith only [hcap,hu,(le_of_not_ge b93)]
                  ·
                    by_cases b104 : j≤(377719/1000000)
                    ·
                      by_cases b105 : y≤(59/64)
                      ·
                        by_cases b106 : j≤(93793/250000)
                        ·
                          by_cases b107 : y≤(914063/1000000)
                          ·
                            by_cases b108 : j≤(373899/1000000)
                            ·
                              have hcap := cap (2981/8000) (373899/1000000) (29/32) (212103/500000) (1121677/500000) (le_of_not_ge b51) b108 (le_of_not_ge b92) (by norm_num) (by norm_num) (by norm_num)
                              apply cell (2981/8000) (373899/1000000) (914063/1000000) (1121677/500000) (149971/1000000) (761453/1000000) (le_of_not_ge b51) b108 b107 (by norm_num) hcap <;> norm_num
                            ·
                              have hcap := cap (373899/1000000) (93793/250000) (29/32) (84741/200000) (2243103/1000000) (le_of_not_ge b108) b106 (le_of_not_ge b92) (by norm_num) (by norm_num) (by norm_num)
                              exfalso; nlinarith only [hcap,hu,(le_of_not_ge b108)]
                          ·
                            by_cases b109 : j≤(373899/1000000)
                            ·
                              have hcap := cap (2981/8000) (373899/1000000) (914063/1000000) (2553/6250) (2235491/1000000) (le_of_not_ge b51) b109 (le_of_not_ge b107) (by norm_num) (by norm_num) (by norm_num)
                              exfalso; nlinarith only [hcap,hu,(le_of_not_ge b51)]
                            ·
                              have hcap := cap (373899/1000000) (93793/250000) (914063/1000000) (408033/1000000) (2235267/1000000) (le_of_not_ge b109) b106 (le_of_not_ge b107) (by norm_num) (by norm_num) (by norm_num)
                              exfalso; nlinarith only [hcap,hu,(le_of_not_ge b109)]
                        ·
                          have hcap := cap (93793/250000) (377719/1000000) (29/32) (424151/1000000) (1121663/500000) (le_of_not_ge b106) b104 (le_of_not_ge b92) (by norm_num) (by norm_num) (by norm_num)
                          exfalso; nlinarith only [hcap,hu,(le_of_not_ge b106)]
                      ·
                        have hcap := cap (2981/8000) (377719/1000000) (59/64) (395601/1000000) (2229051/1000000) (le_of_not_ge b51) b104 (le_of_not_ge b105) (by norm_num) (by norm_num) (by norm_num)
                        exfalso; nlinarith only [hcap,hu,(le_of_not_ge b51)]
                    ·
                      have hcap := cap (377719/1000000) (382813/1000000) (29/32) (212517/500000) (280471/125000) (le_of_not_ge b104) b91 (le_of_not_ge b92) (by norm_num) (by norm_num) (by norm_num)
                      exfalso; nlinarith only [hcap,hu,(le_of_not_ge b104)]
                ·
                  have hcap := cap (382813/1000000) (393/1000) (7/8) (487987/1000000) (568811/250000) (le_of_not_ge b91) ju (le_of_not_ge b20) (by norm_num) (by norm_num) (by norm_num)
                  exfalso; nlinarith only [hcap,hu,(le_of_not_ge b91)]
              ·
                have hcap := cap (2981/8000) (393/1000) (15/16) (93883/250000) (2219017/1000000) (le_of_not_ge b51) ju (le_of_not_ge b90) (by norm_num) (by norm_num) (by norm_num)
                exfalso; nlinarith only [hcap,hu,(le_of_not_ge b51)]
end Borcea
