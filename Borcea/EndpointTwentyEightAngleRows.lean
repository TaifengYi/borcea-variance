import Mathlib.Tactic
namespace Borcea
set_option maxHeartbeats 0

/-- Certified drift and quadratic angle rows for the radius seven twenty-fifths. The signed
third-moment inequality eliminates the two extreme moments occurring together. -/
theorem twenty_eight_drift_angles {j y r : ℝ}
    (hj : 23/100≤j) (ju : j≤2/5) (hy : 0≤y) (yu : y≤1)
    (hs : (1-2*j)^2+y^2≤1) (hr : 0≤r) (hu : r≤1/6) (hd : j≤r*(2549/1250+(14/25)*(1-(241/250)*j)))
    (hproj : j^2≤r*((2549/1250)*j+(14/25)*(92/125+(243/1000)*j-(3/4)*y))) :
    ∃ d v : ℝ, 0≤d ∧ d≤1 ∧ 0≤v ∧ v≤1 ∧ d*(189/250+(37/100)*y)≤r ∧
      (1-v^2)*y≤2*v*(1-2*j) ∧ (1-(11/20)*d)*v≤11/20+d := by
  have jp : 0<j := by linarith only [hj]
  have cap (l u Y T K : ℝ) (hl : l≤j) (hh : j≤u) (hY : Y≤y)
      (hT : 0≤T) (htop : 92/125+243/1000*u-(3/4)*Y≤T*l)
      (hK : 2549/1250+(14/25)*(1-(241/250)*l)≤K ∨ 2549/1250+(14/25)*T≤K) : j≤K*r := by
    rcases hK with h | h
    · nlinarith only [hd,mul_le_mul_of_nonneg_left hl hr,mul_le_mul_of_nonneg_left h hr]
    · have base : 92/125+(243/1000)*j-(3/4)*y≤T*j := by
        nlinarith only [hh,hY,htop,mul_le_mul_of_nonneg_left hl hT]
      apply (mul_le_mul_iff_left₀ jp).mp
      nlinarith only [hproj,mul_le_mul_of_nonneg_left base hr,
        mul_le_mul_of_nonneg_right h (mul_nonneg hr jp.le)]
  have cell (l u Y K d v : ℝ) (hl : l≤j) (hh : j≤u) (hY : y≤Y) (hp : 0<K) (h : j≤K*r)
      (d0 : 0≤d) (d1 : d≤1) (v0 : 0≤v) (v1 : v≤1) (c1 : K*d*(189/250+(37/100)*Y)≤l)
      (c2 : (1-v^2)*Y≤2*v*(1-2*u)) (c3 : (1-(11/20)*d)*v≤11/20+d) :
      ∃ d v : ℝ, 0≤d ∧ d≤1 ∧ 0≤v ∧ v≤1 ∧ d*(189/250+(37/100)*y)≤r ∧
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
    have hcap := cap (23/100) (2/5) 0 (3622609/1000000) (2475037/1000000) hj ju hy (by norm_num) (by norm_num) (by norm_num)
    apply cell (23/100) (2/5) (1/2) (2475037/1000000) (49377/500000) (677033/1000000) hj ju b1 (by norm_num) hcap <;> norm_num
  ·
    by_cases b2 : j≤(63/200)
    ·
      by_cases b3 : y≤(3/4)
      ·
        have hcap := cap (23/100) (63/200) (1/2) (190237/100000) (2475037/1000000) hj b2 (le_of_not_ge b1) (by norm_num) (by norm_num) (by norm_num)
        apply cell (23/100) (63/200) (3/4) (2475037/1000000) (17983/200000) (77717/125000) hj b2 b3 (by norm_num) hcap <;> norm_num
      ·
        by_cases b4 : j≤(109/400)
        ·
          have hcap := cap (23/100) (109/400) (3/4) (1042251/1000000) (2475037/1000000) hj b4 (le_of_not_ge b3) (by norm_num) (by norm_num) (by norm_num)
          apply cell (23/100) (109/400) 1 (2475037/1000000) (82529/1000000) (643647/1000000) hj b4 yu (by norm_num) hcap <;> norm_num
        ·
          by_cases b5 : y≤(7/8)
          ·
            have hcap := cap (109/400) (63/200) (3/4) (917597/1000000) (1226047/500000) (le_of_not_ge b4) b2 (le_of_not_ge b3) (by norm_num) (by norm_num) (by norm_num)
            apply cell (109/400) (63/200) (7/8) (1226047/500000) (102921/1000000) (662873/1000000) (le_of_not_ge b4) b2 b5 (by norm_num) hcap <;> norm_num
          ·
            by_cases b6 : j≤(47/160)
            ·
              have hcap := cap (109/400) (47/160) (7/8) (554611/1000000) (2349783/1000000) (le_of_not_ge b4) b6 (le_of_not_ge b5) (by norm_num) (by norm_num) (by norm_num)
              apply cell (109/400) (47/160) 1 (2349783/1000000) (102991/1000000) (334619/500000) (le_of_not_ge b4) b6 yu (by norm_num) hcap <;> norm_num
            ·
              have hcap := cap (47/160) (63/200) (7/8) (532069/1000000) (2337159/1000000) (le_of_not_ge b6) b2 (le_of_not_ge b5) (by norm_num) (by norm_num) (by norm_num)
              apply cell (47/160) (63/200) 1 (2337159/1000000) (55811/500000) (10879/15625) (le_of_not_ge b6) b2 yu (by norm_num) hcap <;> norm_num
    ·
      by_cases b7 : y≤(3/4)
      ·
        by_cases b8 : j≤(143/400)
        ·
          have hcap := cap (63/200) (143/400) (1/2) (710909/500000) (2429151/1000000) (le_of_not_ge b2) b8 (le_of_not_ge b1) (by norm_num) (by norm_num) (by norm_num)
          apply cell (63/200) (143/400) (3/4) (2429151/1000000) (125471/1000000) (689767/1000000) (le_of_not_ge b2) b8 b7 (by norm_num) hcap <;> norm_num
        ·
          by_cases b9 : y≤(5/8)
          ·
            have hcap := cap (143/400) (2/5) (1/2) (1281679/1000000) (37597/15625) (le_of_not_ge b8) ju (le_of_not_ge b1) (by norm_num) (by norm_num) (by norm_num)
            apply cell (143/400) (2/5) (5/8) (37597/15625) (37623/250000) (729953/1000000) (le_of_not_ge b8) ju b9 (by norm_num) hcap <;> norm_num
          ·
            by_cases b10 : j≤(303/800)
            ·
              have hcap := cap (143/400) (303/800) (5/8) (1004997/1000000) (37597/15625) (le_of_not_ge b8) b10 (le_of_not_ge b9) (by norm_num) (by norm_num) (by norm_num)
              apply cell (143/400) (303/800) (3/4) (37597/15625) (71879/500000) (18191/25000) (le_of_not_ge b8) b10 b7 (by norm_num) hcap <;> norm_num
            ·
              by_cases b11 : y≤(11/16)
              ·
                have hcap := cap (303/800) (2/5) (5/8) (192449/200000) (149671/62500) (le_of_not_ge b10) ju (le_of_not_ge b9) (by norm_num) (by norm_num) (by norm_num)
                apply cell (303/800) (2/5) (11/16) (149671/62500) (31307/200000) (375273/500000) (le_of_not_ge b10) ju b11 (by norm_num) hcap <;> norm_num
              ·
                by_cases b12 : j≤(623/1600)
                ·
                  have hcap := cap (303/800) (623/1600) (11/16) (415833/500000) (149671/62500) (le_of_not_ge b10) b12 (le_of_not_ge b11) (by norm_num) (by norm_num) (by norm_num)
                  apply cell (303/800) (623/1600) (3/4) (149671/62500) (19129/125000) (149521/200000) (le_of_not_ge b10) b12 b7 (by norm_num) hcap <;> norm_num
                ·
                  have hcap := cap (623/1600) (2/5) (11/16) (407801/500000) (2389/1000) (le_of_not_ge b12) ju (le_of_not_ge b11) (by norm_num) (by norm_num) (by norm_num)
                  apply cell (623/1600) (2/5) (3/4) (2389/1000) (157703/1000000) (768279/1000000) (le_of_not_ge b12) ju b7 (by norm_num) hcap <;> norm_num
      ·
        by_cases b13 : j≤(143/400)
        ·
          by_cases b14 : y≤(7/8)
          ·
            by_cases b15 : j≤(269/800)
            ·
              have hcap := cap (63/200) (269/800) (3/4) (810187/1000000) (2429151/1000000) (le_of_not_ge b2) b15 (le_of_not_ge b7) (by norm_num) (by norm_num) (by norm_num)
              apply cell (63/200) (269/800) (7/8) (2429151/1000000) (120097/1000000) (138693/200000) (le_of_not_ge b2) b15 b14 (by norm_num) hcap <;> norm_num
            ·
              have hcap := cap (269/800) (143/400) (3/4) (774343/1000000) (2417679/1000000) (le_of_not_ge b15) b13 (le_of_not_ge b7) (by norm_num) (by norm_num) (by norm_num)
              apply cell (269/800) (143/400) (7/8) (2417679/1000000) (128807/1000000) (362997/500000) (le_of_not_ge b15) b13 b14 (by norm_num) hcap <;> norm_num
          ·
            by_cases b16 : j≤(269/800)
            ·
              by_cases b17 : y≤(15/16)
              ·
                have hcap := cap (63/200) (269/800) (7/8) (64071/125000) (2326239/1000000) (le_of_not_ge b2) b16 (le_of_not_ge b14) (by norm_num) (by norm_num) (by norm_num)
                apply cell (63/200) (269/800) (15/16) (2326239/1000000) (6139/50000) (88741/125000) (le_of_not_ge b2) b16 b17 (by norm_num) hcap <;> norm_num
              ·
                by_cases b18 : j≤(521/1600)
                ·
                  exact False.elim (empty (521/1600) (15/16) b18 (le_of_not_ge b17) (by norm_num) (by norm_num) (by norm_num))
                ·
                  have hcap := cap (521/1600) (269/800) (15/16) (351889/1000000) (1118129/500000) (le_of_not_ge b18) b16 (le_of_not_ge b17) (by norm_num) (by norm_num) (by norm_num)
                  apply cell (521/1600) (269/800) 1 (1118129/500000) (129317/1000000) (724763/1000000) (le_of_not_ge b18) b16 yu (by norm_num) hcap <;> norm_num
            ·
              by_cases b19 : y≤(15/16)
              ·
                by_cases b20 : j≤(111/320)
                ·
                  have hcap := cap (269/800) (111/320) (7/8) (243927/500000) (2312399/1000000) (le_of_not_ge b16) b20 (le_of_not_ge b14) (by norm_num) (by norm_num) (by norm_num)
                  apply cell (269/800) (111/320) (15/16) (2312399/1000000) (131847/1000000) (725337/1000000) (le_of_not_ge b16) b20 b19 (by norm_num) hcap <;> norm_num
                ·
                  have hcap := cap (111/320) (143/400) (7/8) (240177/500000) (2308199/1000000) (le_of_not_ge b20) b13 (le_of_not_ge b14) (by norm_num) (by norm_num) (by norm_num)
                  apply cell (111/320) (143/400) (15/16) (2308199/1000000) (136261/1000000) (185297/250000) (le_of_not_ge b20) b13 b19 (by norm_num) hcap <;> norm_num
              ·
                by_cases b21 : j≤(111/320)
                ·
                  by_cases b22 : y≤(31/32)
                  ·
                    have hcap := cap (269/800) (111/320) (15/16) (10889/31250) (2234331/1000000) (le_of_not_ge b16) b21 (le_of_not_ge b19) (by norm_num) (by norm_num) (by norm_num)
                    apply cell (269/800) (111/320) (31/32) (2234331/1000000) (67519/500000) (732651/1000000) (le_of_not_ge b16) b21 b22 (by norm_num) hcap <;> norm_num
                  ·
                    exact False.elim (empty (111/320) (31/32) b21 (le_of_not_ge b22) (by norm_num) (by norm_num) (by norm_num))
                ·
                  by_cases b23 : y≤(31/32)
                  ·
                    by_cases b24 : j≤(88047/250000)
                    ·
                      have hcap := cap (111/320) (88047/250000) (15/16) (341497/1000000) (2230439/1000000) (le_of_not_ge b21) b24 (le_of_not_ge b19) (by norm_num) (by norm_num) (by norm_num)
                      apply cell (111/320) (88047/250000) (31/32) (2230439/1000000) (139549/1000000) (148073/200000) (le_of_not_ge b21) b24 b23 (by norm_num) hcap <;> norm_num
                    ·
                      have hcap := cap (88047/250000) (143/400) (15/16) (340011/1000000) (2229607/1000000) (le_of_not_ge b24) b13 (le_of_not_ge b19) (by norm_num) (by norm_num) (by norm_num)
                      apply cell (88047/250000) (143/400) (31/32) (2229607/1000000) (141739/1000000) (93523/125000) (le_of_not_ge b24) b13 b23 (by norm_num) hcap <;> norm_num
                  ·
                    exact False.elim (empty (143/400) (31/32) b13 (le_of_not_ge b23) (by norm_num) (by norm_num) (by norm_num))
        ·
          by_cases b25 : y≤(7/8)
          ·
            by_cases b26 : j≤(303/800)
            ·
              by_cases b27 : y≤(13/16)
              ·
                have hcap := cap (143/400) (303/800) (3/4) (742759/1000000) (37597/15625) (le_of_not_ge b13) b26 (le_of_not_ge b7) (by norm_num) (by norm_num) (by norm_num)
                apply cell (143/400) (303/800) (13/16) (37597/15625) (140611/1000000) (745129/1000000) (le_of_not_ge b13) b26 b27 (by norm_num) hcap <;> norm_num
              ·
                by_cases b28 : j≤(589/1600)
                ·
                  have hcap := cap (143/400) (589/1600) (13/16) (302209/500000) (95107/40000) (le_of_not_ge b13) b28 (le_of_not_ge b27) (by norm_num) (by norm_num) (by norm_num)
                  apply cell (143/400) (589/1600) (7/8) (95107/40000) (139251/1000000) (371507/500000) (le_of_not_ge b13) b28 b25 (by norm_num) hcap <;> norm_num
                ·
                  by_cases b29 : y≤(27/32)
                  ·
                    have hcap := cap (589/1600) (303/800) (13/16) (593987/1000000) (2371833/1000000) (le_of_not_ge b28) b26 (le_of_not_ge b27) (by norm_num) (by norm_num) (by norm_num)
                    apply cell (589/1600) (303/800) (27/32) (2371833/1000000) (145299/1000000) (30123/40000) (le_of_not_ge b28) b26 b29 (by norm_num) hcap <;> norm_num
                  ·
                    by_cases b30 : j≤(186719/500000)
                    ·
                      have hcap := cap (589/1600) (186719/500000) (27/32) (526813/1000000) (291777/125000) (le_of_not_ge b28) b30 (le_of_not_ge b29) (by norm_num) (by norm_num) (by norm_num)
                      apply cell (589/1600) (186719/500000) (7/8) (291777/125000) (146059/1000000) (375859/500000) (le_of_not_ge b28) b30 b25 (by norm_num) hcap <;> norm_num
                    ·
                      by_cases b31 : y≤(55/64)
                      ·
                        have hcap := cap (186719/500000) (303/800) (27/32) (20911/40000) (466391/200000) (le_of_not_ge b30) b26 (le_of_not_ge b29) (by norm_num) (by norm_num) (by norm_num)
                        apply cell (186719/500000) (303/800) (55/64) (466391/200000) (149109/1000000) (756869/1000000) (le_of_not_ge b30) b26 b31 (by norm_num) hcap <;> norm_num
                      ·
                        have hcap := cap (186719/500000) (303/800) (55/64) (245697/500000) (2314381/1000000) (le_of_not_ge b30) b26 (le_of_not_ge b31) (by norm_num) (by norm_num) (by norm_num)
                        apply cell (186719/500000) (303/800) (7/8) (2314381/1000000) (149437/1000000) (760551/1000000) (le_of_not_ge b30) b26 b25 (by norm_num) hcap <;> norm_num
            ·
              by_cases b32 : y≤(13/16)
              ·
                by_cases b33 : j≤(623/1600)
                ·
                  by_cases b34 : y≤(25/32)
                  ·
                    have hcap := cap (303/800) (623/1600) (3/4) (707903/1000000) (149671/62500) (le_of_not_ge b26) b33 (le_of_not_ge b7) (by norm_num) (by norm_num) (by norm_num)
                    apply cell (303/800) (623/1600) (25/32) (149671/62500) (151339/1000000) (23629/31250) (le_of_not_ge b26) b33 b34 (by norm_num) hcap <;> norm_num
                  ·
                    by_cases b35 : j≤(384063/1000000)
                    ·
                      have hcap := cap (303/800) (384063/1000000) (25/32) (321307/500000) (149671/62500) (le_of_not_ge b26) b35 (le_of_not_ge b34) (by norm_num) (by norm_num) (by norm_num)
                      apply cell (303/800) (384063/1000000) (13/16) (149671/62500) (149683/1000000) (377271/500000) (le_of_not_ge b26) b35 b32 (by norm_num) hcap <;> norm_num
                    ·
                      have hcap := cap (384063/1000000) (623/1600) (25/32) (127417/200000) (597967/250000) (le_of_not_ge b35) b33 (le_of_not_ge b34) (by norm_num) (by norm_num) (by norm_num)
                      apply cell (384063/1000000) (623/1600) (13/16) (597967/250000) (30393/200000) (382053/500000) (le_of_not_ge b35) b33 b32 (by norm_num) hcap <;> norm_num
                ·
                  by_cases b36 : y≤(25/32)
                  ·
                    by_cases b37 : j≤(6167/15625)
                    ·
                      have hcap := cap (623/1600) (6167/15625) (3/4) (345951/500000) (2389/1000) (le_of_not_ge b33) b37 (le_of_not_ge b7) (by norm_num) (by norm_num) (by norm_num)
                      apply cell (623/1600) (6167/15625) (25/32) (2389/1000) (77979/500000) (383053/500000) (le_of_not_ge b33) b37 b36 (by norm_num) hcap <;> norm_num
                    ·
                      by_cases b38 : y≤(49/64)
                      ·
                        have hcap := cap (6167/15625) (2/5) (3/4) (685859/1000000) (596533/250000) (le_of_not_ge b37) ju (le_of_not_ge b7) (by norm_num) (by norm_num) (by norm_num)
                        apply cell (6167/15625) (2/5) (49/64) (596533/250000) (159157/1000000) (193083/250000) (le_of_not_ge b37) ju b38 (by norm_num) hcap <;> norm_num
                      ·
                        by_cases b39 : j≤(12417/31250)
                        ·
                          have hcap := cap (6167/15625) (12417/31250) (49/64) (163633/250000) (596533/250000) (le_of_not_ge b37) b39 (le_of_not_ge b38) (by norm_num) (by norm_num) (by norm_num)
                          apply cell (6167/15625) (12417/31250) (25/32) (596533/250000) (39569/250000) (192789/250000) (le_of_not_ge b37) b39 b36 (by norm_num) hcap <;> norm_num
                        ·
                          have hcap := cap (12417/31250) (2/5) (49/64) (651781/1000000) (1192349/500000) (le_of_not_ge b39) ju (le_of_not_ge b38) (by norm_num) (by norm_num) (by norm_num)
                          apply cell (12417/31250) (2/5) (25/32) (1192349/500000) (159437/1000000) (776249/1000000) (le_of_not_ge b39) ju b36 (by norm_num) hcap <;> norm_num
                  ·
                    by_cases b40 : j≤(6167/15625)
                    ·
                      by_cases b41 : y≤(51/64)
                      ·
                        have hcap := cap (623/1600) (6167/15625) (25/32) (631709/1000000) (2389/1000) (le_of_not_ge b33) b40 (le_of_not_ge b36) (by norm_num) (by norm_num) (by norm_num)
                        apply cell (623/1600) (6167/15625) (51/64) (2389/1000) (1551/10000) (770029/1000000) (le_of_not_ge b33) b40 b41 (by norm_num) hcap <;> norm_num
                      ·
                        by_cases b42 : j≤(12251/31250)
                        ·
                          have hcap := cap (623/1600) (12251/31250) (51/64) (149989/250000) (296897/125000) (le_of_not_ge b33) b42 (le_of_not_ge b41) (by norm_num) (by norm_num) (by norm_num)
                          apply cell (623/1600) (12251/31250) (13/16) (296897/125000) (155149/1000000) (768947/1000000) (le_of_not_ge b33) b42 b32 (by norm_num) hcap <;> norm_num
                        ·
                          by_cases b43 : y≤(50293/62500)
                          ·
                            have hcap := cap (12251/31250) (6167/15625) (51/64) (18673/31250) (2373821/1000000) (le_of_not_ge b42) b40 (le_of_not_ge b41) (by norm_num) (by norm_num) (by norm_num)
                            apply cell (12251/31250) (6167/15625) (50293/62500) (2373821/1000000) (78363/500000) (385971/500000) (le_of_not_ge b42) b40 b43 (by norm_num) hcap <;> norm_num
                          ·
                            by_cases b44 : j≤(4917/12500)
                            ·
                              have hcap := cap (12251/31250) (4917/12500) (50293/62500) (116353/200000) (2364989/1000000) (le_of_not_ge b42) b44 (le_of_not_ge b43) (by norm_num) (by norm_num) (by norm_num)
                              apply cell (12251/31250) (4917/12500) (13/16) (2364989/1000000) (156881/1000000) (771381/1000000) (le_of_not_ge b42) b44 b32 (by norm_num) hcap <;> norm_num
                            ·
                              have hcap := cap (4917/12500) (6167/15625) (50293/62500) (290311/500000) (2364349/1000000) (le_of_not_ge b44) b40 (le_of_not_ge b43) (by norm_num) (by norm_num) (by norm_num)
                              apply cell (4917/12500) (6167/15625) (13/16) (2364349/1000000) (31491/200000) (30953/40000) (le_of_not_ge b44) b40 b32 (by norm_num) hcap <;> norm_num
                    ·
                      by_cases b45 : y≤(51/64)
                      ·
                        by_cases b46 : j≤(12417/31250)
                        ·
                          by_cases b47 : y≤(789063/1000000)
                          ·
                            have hcap := cap (6167/15625) (12417/31250) (25/32) (624841/1000000) (596533/250000) (le_of_not_ge b40) b46 (le_of_not_ge b36) (by norm_num) (by norm_num) (by norm_num)
                            apply cell (6167/15625) (12417/31250) (789063/1000000) (596533/250000) (1973/12500) (7731/10000) (le_of_not_ge b40) b46 b47 (by norm_num) hcap <;> norm_num
                          ·
                            by_cases b48 : j≤(24751/62500)
                            ·
                              have hcap := cap (6167/15625) (24751/62500) (789063/1000000) (609177/1000000) (119017/50000) (le_of_not_ge b40) b48 (le_of_not_ge b47) (by norm_num) (by norm_num) (by norm_num)
                              apply cell (6167/15625) (24751/62500) (51/64) (119017/50000) (157789/1000000) (154503/200000) (le_of_not_ge b40) b48 b45 (by norm_num) hcap <;> norm_num
                            ·
                              have hcap := cap (24751/62500) (12417/31250) (789063/1000000) (607949/1000000) (594913/250000) (le_of_not_ge b48) b46 (le_of_not_ge b47) (by norm_num) (by norm_num) (by norm_num)
                              apply cell (24751/62500) (12417/31250) (51/64) (594913/250000) (31673/200000) (193753/250000) (le_of_not_ge b48) b46 b45 (by norm_num) hcap <;> norm_num
                        ·
                          by_cases b49 : y≤(789063/1000000)
                          ·
                            by_cases b50 : j≤(24917/62500)
                            ·
                              have hcap := cap (12417/31250) (24917/62500) (25/32) (621477/1000000) (1192349/500000) (le_of_not_ge b46) b50 (le_of_not_ge b36) (by norm_num) (by norm_num) (by norm_num)
                              apply cell (12417/31250) (24917/62500) (789063/1000000) (1192349/500000) (158997/1000000) (96953/125000) (le_of_not_ge b46) b50 b49 (by norm_num) hcap <;> norm_num
                            ·
                              have hcap := cap (24917/62500) (2/5) (25/32) (77527/125000) (2383981/1000000) (le_of_not_ge b50) ju (le_of_not_ge b36) (by norm_num) (by norm_num) (by norm_num)
                              exfalso; nlinarith only [hcap,hu,(le_of_not_ge b50)]
                          ·
                            have hcap := cap (12417/31250) (2/5) (789063/1000000) (607541/1000000) (2379423/1000000) (le_of_not_ge b46) ju (le_of_not_ge b49) (by norm_num) (by norm_num) (by norm_num)
                            exfalso; nlinarith only [hcap,hu,(le_of_not_ge b46)]
                      ·
                        by_cases b51 : j≤(12417/31250)
                        ·
                          by_cases b52 : y≤(50293/62500)
                          ·
                            by_cases b53 : j≤(24751/62500)
                            ·
                              have hcap := cap (6167/15625) (24751/62500) (51/64) (148583/250000) (1186013/500000) (le_of_not_ge b40) b53 (le_of_not_ge b45) (by norm_num) (by norm_num) (by norm_num)
                              apply cell (6167/15625) (24751/62500) (50293/62500) (1186013/500000) (157907/1000000) (193603/250000) (le_of_not_ge b40) b53 b52 (by norm_num) hcap <;> norm_num
                            ·
                              have hcap := cap (24751/62500) (12417/31250) (51/64) (296577/500000) (2371367/1000000) (le_of_not_ge b53) b51 (le_of_not_ge b45) (by norm_num) (by norm_num) (by norm_num)
                              exfalso; nlinarith only [hcap,hu,(le_of_not_ge b53)]
                          ·
                            have hcap := cap (6167/15625) (12417/31250) (50293/62500) (580303/1000000) (236417/100000) (le_of_not_ge b40) b51 (le_of_not_ge b52) (by norm_num) (by norm_num) (by norm_num)
                            exfalso; nlinarith only [hcap,hu,(le_of_not_ge b40)]
                        ·
                          have hcap := cap (12417/31250) (2/5) (51/64) (148199/250000) (1185583/500000) (le_of_not_ge b51) ju (le_of_not_ge b45) (by norm_num) (by norm_num) (by norm_num)
                          exfalso; nlinarith only [hcap,hu,(le_of_not_ge b51)]
              ·
                by_cases b54 : j≤(623/1600)
                ·
                  by_cases b55 : y≤(27/32)
                  ·
                    by_cases b56 : j≤(384063/1000000)
                    ·
                      have hcap := cap (303/800) (384063/1000000) (13/16) (580733/1000000) (2364411/1000000) (le_of_not_ge b26) b56 (le_of_not_ge b32) (by norm_num) (by norm_num) (by norm_num)
                      apply cell (303/800) (384063/1000000) (27/32) (2364411/1000000) (74981/500000) (762261/1000000) (le_of_not_ge b26) b56 b55 (by norm_num) hcap <;> norm_num
                    ·
                      by_cases b57 : y≤(53/64)
                      ·
                        by_cases b58 : j≤(386719/1000000)
                        ·
                          have hcap := cap (384063/1000000) (386719/1000000) (13/16) (574379/1000000) (2360853/1000000) (le_of_not_ge b56) b58 (le_of_not_ge b32) (by norm_num) (by norm_num) (by norm_num)
                          apply cell (384063/1000000) (386719/1000000) (53/64) (2360853/1000000) (153123/1000000) (152633/200000) (le_of_not_ge b56) b58 b57 (by norm_num) hcap <;> norm_num
                        ·
                          have hcap := cap (386719/1000000) (623/1600) (13/16) (71513/125000) (2359579/1000000) (le_of_not_ge b58) b54 (le_of_not_ge b32) (by norm_num) (by norm_num) (by norm_num)
                          apply cell (386719/1000000) (623/1600) (53/64) (2359579/1000000) (77133/500000) (153581/200000) (le_of_not_ge b58) b54 b57 (by norm_num) hcap <;> norm_num
                      ·
                        by_cases b59 : j≤(386719/1000000)
                        ·
                          have hcap := cap (384063/1000000) (386719/1000000) (53/64) (543867/1000000) (1171883/500000) (le_of_not_ge b56) b59 (le_of_not_ge b57) (by norm_num) (by norm_num) (by norm_num)
                          apply cell (384063/1000000) (386719/1000000) (27/32) (1171883/500000) (30681/200000) (383453/500000) (le_of_not_ge b56) b59 b55 (by norm_num) hcap <;> norm_num
                        ·
                          by_cases b60 : y≤(417969/500000)
                          ·
                            have hcap := cap (386719/1000000) (623/1600) (53/64) (541801/1000000) (2342609/1000000) (le_of_not_ge b59) b54 (le_of_not_ge b57) (by norm_num) (by norm_num) (by norm_num)
                            apply cell (386719/1000000) (623/1600) (417969/500000) (2342609/1000000) (154961/1000000) (769761/1000000) (le_of_not_ge b59) b54 b60 (by norm_num) hcap <;> norm_num
                          ·
                            by_cases b61 : j≤(388047/1000000)
                            ·
                              have hcap := cap (386719/1000000) (388047/1000000) (417969/500000) (262907/500000) (291707/125000) (le_of_not_ge b59) b61 (le_of_not_ge b60) (by norm_num) (by norm_num) (by norm_num)
                              apply cell (386719/1000000) (388047/1000000) (27/32) (291707/125000) (31027/200000) (384621/500000) (le_of_not_ge b59) b61 b55 (by norm_num) hcap <;> norm_num
                            ·
                              have hcap := cap (388047/1000000) (623/1600) (417969/500000) (262423/500000) (1166557/500000) (le_of_not_ge b61) b54 (le_of_not_ge b60) (by norm_num) (by norm_num) (by norm_num)
                              apply cell (388047/1000000) (623/1600) (27/32) (1166557/500000) (19463/125000) (771587/1000000) (le_of_not_ge b61) b54 b55 (by norm_num) hcap <;> norm_num
                  ·
                    by_cases b62 : j≤(384063/1000000)
                    ·
                      by_cases b63 : y≤(55/64)
                      ·
                        by_cases b64 : j≤(381407/1000000)
                        ·
                          have hcap := cap (303/800) (381407/1000000) (27/32) (517147/1000000) (2328803/1000000) (le_of_not_ge b26) b64 (le_of_not_ge b55) (by norm_num) (by norm_num) (by norm_num)
                          apply cell (303/800) (381407/1000000) (55/64) (2328803/1000000) (30287/200000) (761391/1000000) (le_of_not_ge b26) b64 b63 (by norm_num) hcap <;> norm_num
                        ·
                          have hcap := cap (381407/1000000) (384063/1000000) (27/32) (515237/1000000) (2327733/1000000) (le_of_not_ge b64) b62 (le_of_not_ge b55) (by norm_num) (by norm_num) (by norm_num)
                          apply cell (381407/1000000) (384063/1000000) (55/64) (2327733/1000000) (19071/125000) (153189/200000) (le_of_not_ge b64) b62 b63 (by norm_num) hcap <;> norm_num
                      ·
                        by_cases b65 : j≤(381407/1000000)
                        ·
                          have hcap := cap (303/800) (381407/1000000) (55/64) (486207/1000000) (577869/250000) (le_of_not_ge b26) b65 (le_of_not_ge b63) (by norm_num) (by norm_num) (by norm_num)
                          apply cell (303/800) (381407/1000000) (7/8) (577869/250000) (151753/1000000) (765019/1000000) (le_of_not_ge b26) b65 b25 (by norm_num) hcap <;> norm_num
                        ·
                          by_cases b66 : y≤(216797/250000)
                          ·
                            have hcap := cap (381407/1000000) (384063/1000000) (55/64) (15141/31250) (2310527/1000000) (le_of_not_ge b65) b62 (le_of_not_ge b63) (by norm_num) (by norm_num) (by norm_num)
                            apply cell (381407/1000000) (384063/1000000) (216797/250000) (2310527/1000000) (153291/1000000) (153549/200000) (le_of_not_ge b65) b62 b66 (by norm_num) hcap <;> norm_num
                          ·
                            by_cases b67 : j≤(76547/200000)
                            ·
                              have hcap := cap (381407/1000000) (76547/200000) (216797/250000) (234151/500000) (46029/20000) (le_of_not_ge b65) b67 (le_of_not_ge b66) (by norm_num) (by norm_num) (by norm_num)
                              apply cell (381407/1000000) (76547/200000) (7/8) (46029/20000) (38371/250000) (23977/31250) (le_of_not_ge b65) b67 b25 (by norm_num) hcap <;> norm_num
                            ·
                              by_cases b68 : y≤(435547/500000)
                              ·
                                have hcap := cap (76547/200000) (384063/1000000) (216797/250000) (467521/1000000) (575253/250000) (le_of_not_ge b67) b62 (le_of_not_ge b66) (by norm_num) (by norm_num) (by norm_num)
                                apply cell (76547/200000) (384063/1000000) (435547/500000) (575253/250000) (77127/500000) (153727/200000) (le_of_not_ge b67) b62 b68 (by norm_num) hcap <;> norm_num
                              ·
                                have hcap := cap (76547/200000) (384063/1000000) (435547/500000) (229933/500000) (91869/40000) (le_of_not_ge b67) b62 (le_of_not_ge b68) (by norm_num) (by norm_num) (by norm_num)
                                apply cell (76547/200000) (384063/1000000) (7/8) (91869/40000) (30867/200000) (384759/500000) (le_of_not_ge b67) b62 b25 (by norm_num) hcap <;> norm_num
                    ·
                      by_cases b69 : y≤(55/64)
                      ·
                        by_cases b70 : j≤(386719/1000000)
                        ·
                          by_cases b71 : y≤(851563/1000000)
                          ·
                            have hcap := cap (384063/1000000) (386719/1000000) (27/32) (256677/500000) (2326679/1000000) (le_of_not_ge b62) b70 (le_of_not_ge b55) (by norm_num) (by norm_num) (by norm_num)
                            apply cell (384063/1000000) (386719/1000000) (851563/1000000) (2326679/1000000) (77057/500000) (384367/500000) (le_of_not_ge b62) b70 b71 (by norm_num) hcap <;> norm_num
                          ·
                            by_cases b72 : j≤(385391/1000000)
                            ·
                              have hcap := cap (384063/1000000) (385391/1000000) (851563/1000000) (497257/1000000) (72427/31250) (le_of_not_ge b62) b72 (le_of_not_ge b71) (by norm_num) (by norm_num) (by norm_num)
                              apply cell (384063/1000000) (385391/1000000) (55/64) (72427/31250) (77149/500000) (384117/500000) (le_of_not_ge b62) b72 b69 (by norm_num) hcap <;> norm_num
                            ·
                              by_cases b73 : y≤(855469/1000000)
                              ·
                                have hcap := cap (385391/1000000) (386719/1000000) (851563/1000000) (496381/1000000) (1158587/500000) (le_of_not_ge b72) b70 (le_of_not_ge b71) (by norm_num) (by norm_num) (by norm_num)
                                apply cell (385391/1000000) (386719/1000000) (855469/1000000) (1158587/500000) (2423/15625) (769637/1000000) (le_of_not_ge b72) b70 b73 (by norm_num) hcap <;> norm_num
                              ·
                                have hcap := cap (385391/1000000) (386719/1000000) (855469/1000000) (488779/1000000) (2312917/1000000) (le_of_not_ge b72) b70 (le_of_not_ge b73) (by norm_num) (by norm_num) (by norm_num)
                                apply cell (385391/1000000) (386719/1000000) (55/64) (2312917/1000000) (155149/1000000) (770533/1000000) (le_of_not_ge b72) b70 b69 (by norm_num) hcap <;> norm_num
                        ·
                          by_cases b74 : y≤(851563/1000000)
                          ·
                            by_cases b75 : j≤(388047/1000000)
                            ·
                              have hcap := cap (386719/1000000) (388047/1000000) (27/32) (510663/1000000) (581293/250000) (le_of_not_ge b70) b75 (le_of_not_ge b55) (by norm_num) (by norm_num) (by norm_num)
                              apply cell (386719/1000000) (388047/1000000) (851563/1000000) (581293/250000) (155281/1000000) (154211/200000) (le_of_not_ge b70) b75 b74 (by norm_num) hcap <;> norm_num
                            ·
                              have hcap := cap (388047/1000000) (623/1600) (27/32) (509747/1000000) (2324659/1000000) (le_of_not_ge b75) b54 (le_of_not_ge b55) (by norm_num) (by norm_num) (by norm_num)
                              exfalso; nlinarith only [hcap,hu,(le_of_not_ge b75)]
                          ·
                            have hcap := cap (386719/1000000) (623/1600) (851563/1000000) (99269/200000) (1158577/500000) (le_of_not_ge b70) b54 (le_of_not_ge b74) (by norm_num) (by norm_num) (by norm_num)
                            exfalso; nlinarith only [hcap,hu,(le_of_not_ge b70)]
                      ·
                        by_cases b76 : j≤(386719/1000000)
                        ·
                          by_cases b77 : y≤(216797/250000)
                          ·
                            by_cases b78 : j≤(385391/1000000)
                            ·
                              by_cases b79 : y≤(431641/500000)
                              ·
                                have hcap := cap (384063/1000000) (385391/1000000) (55/64) (241001/500000) (1154561/500000) (le_of_not_ge b62) b78 (le_of_not_ge b69) (by norm_num) (by norm_num) (by norm_num)
                                apply cell (384063/1000000) (385391/1000000) (431641/500000) (1154561/500000) (7733/50000) (769131/1000000) (le_of_not_ge b62) b78 b79 (by norm_num) hcap <;> norm_num
                              ·
                                have hcap := cap (384063/1000000) (385391/1000000) (431641/500000) (118593/250000) (2304849/1000000) (le_of_not_ge b62) b78 (le_of_not_ge b79) (by norm_num) (by norm_num) (by norm_num)
                                apply cell (384063/1000000) (385391/1000000) (216797/250000) (2304849/1000000) (154739/1000000) (770021/1000000) (le_of_not_ge b62) b78 b77 (by norm_num) hcap <;> norm_num
                            ·
                              have hcap := cap (385391/1000000) (386719/1000000) (55/64) (240589/500000) (115433/50000) (le_of_not_ge b78) b76 (le_of_not_ge b69) (by norm_num) (by norm_num) (by norm_num)
                              exfalso; nlinarith only [hcap,hu,(le_of_not_ge b78)]
                          ·
                            have hcap := cap (384063/1000000) (386719/1000000) (216797/250000) (93517/200000) (287631/125000) (le_of_not_ge b62) b76 (le_of_not_ge b77) (by norm_num) (by norm_num) (by norm_num)
                            exfalso; nlinarith only [hcap,hu,(le_of_not_ge b62)]
                        ·
                          have hcap := cap (386719/1000000) (623/1600) (55/64) (96239/200000) (230867/100000) (le_of_not_ge b76) b54 (le_of_not_ge b69) (by norm_num) (by norm_num) (by norm_num)
                          exfalso; nlinarith only [hcap,hu,(le_of_not_ge b76)]
                ·
                  by_cases b80 : y≤(27/32)
                  ·
                    by_cases b81 : j≤(6167/15625)
                    ·
                      by_cases b82 : y≤(53/64)
                      ·
                        by_cases b83 : j≤(12251/31250)
                        ·
                          by_cases b84 : y≤(820313/1000000)
                          ·
                            have hcap := cap (623/1600) (12251/31250) (13/16) (569859/1000000) (1179161/500000) (le_of_not_ge b54) b83 (le_of_not_ge b32) (by norm_num) (by norm_num) (by norm_num)
                            apply cell (623/1600) (12251/31250) (820313/1000000) (1179161/500000) (19479/125000) (770831/1000000) (le_of_not_ge b54) b83 b84 (by norm_num) hcap <;> norm_num
                          ·
                            by_cases b85 : j≤(24419/62500)
                            ·
                              have hcap := cap (623/1600) (24419/62500) (820313/1000000) (553981/1000000) (234943/100000) (le_of_not_ge b54) b85 (le_of_not_ge b84) (by norm_num) (by norm_num) (by norm_num)
                              apply cell (623/1600) (24419/62500) (53/64) (234943/100000) (38999/250000) (770291/1000000) (le_of_not_ge b54) b85 b82 (by norm_num) hcap <;> norm_num
                            ·
                              have hcap := cap (24419/62500) (12251/31250) (820313/1000000) (552923/1000000) (2348837/1000000) (le_of_not_ge b85) b83 (le_of_not_ge b84) (by norm_num) (by norm_num) (by norm_num)
                              apply cell (24419/62500) (12251/31250) (53/64) (2348837/1000000) (19571/125000) (154537/200000) (le_of_not_ge b85) b83 b82 (by norm_num) hcap <;> norm_num
                        ·
                          by_cases b86 : y≤(820313/1000000)
                          ·
                            by_cases b87 : j≤(4917/12500)
                            ·
                              have hcap := cap (12251/31250) (4917/12500) (13/16) (28341/50000) (117831/50000) (le_of_not_ge b83) b87 (le_of_not_ge b32) (by norm_num) (by norm_num) (by norm_num)
                              apply cell (12251/31250) (4917/12500) (820313/1000000) (117831/50000) (9813/62500) (773249/1000000) (le_of_not_ge b83) b87 b86 (by norm_num) hcap <;> norm_num
                            ·
                              have hcap := cap (4917/12500) (6167/15625) (13/16) (565727/1000000) (294501/125000) (le_of_not_ge b87) b81 (le_of_not_ge b32) (by norm_num) (by norm_num) (by norm_num)
                              exfalso; nlinarith only [hcap,hu,(le_of_not_ge b87)]
                          ·
                            have hcap := cap (12251/31250) (6167/15625) (820313/1000000) (69087/125000) (234871/100000) (le_of_not_ge b83) b81 (le_of_not_ge b86) (by norm_num) (by norm_num) (by norm_num)
                            exfalso; nlinarith only [hcap,hu,(le_of_not_ge b83)]
                      ·
                        by_cases b88 : j≤(12251/31250)
                        ·
                          by_cases b89 : y≤(417969/500000)
                          ·
                            by_cases b90 : j≤(24419/62500)
                            ·
                              have hcap := cap (623/1600) (24419/62500) (53/64) (269467/500000) (585251/250000) (le_of_not_ge b54) b90 (le_of_not_ge b82) (by norm_num) (by norm_num) (by norm_num)
                              apply cell (623/1600) (24419/62500) (417969/500000) (585251/250000) (156133/1000000) (772131/1000000) (le_of_not_ge b54) b90 b89 (by norm_num) hcap <;> norm_num
                            ·
                              have hcap := cap (24419/62500) (12251/31250) (53/64) (537927/1000000) (58511/25000) (le_of_not_ge b90) b88 (le_of_not_ge b82) (by norm_num) (by norm_num) (by norm_num)
                              exfalso; nlinarith only [hcap,hu,(le_of_not_ge b90)]
                          ·
                            have hcap := cap (623/1600) (12251/31250) (417969/500000) (262357/500000) (29163/12500) (le_of_not_ge b54) b88 (le_of_not_ge b89) (by norm_num) (by norm_num) (by norm_num)
                            exfalso; nlinarith only [hcap,hu,(le_of_not_ge b54)]
                        ·
                          have hcap := cap (12251/31250) (6167/15625) (53/64) (537751/1000000) (2340341/1000000) (le_of_not_ge b88) b81 (le_of_not_ge b82) (by norm_num) (by norm_num) (by norm_num)
                          exfalso; nlinarith only [hcap,hu,(le_of_not_ge b88)]
                    ·
                      have hcap := cap (6167/15625) (2/5) (13/16) (283547/500000) (2356773/1000000) (le_of_not_ge b81) ju (le_of_not_ge b32) (by norm_num) (by norm_num) (by norm_num)
                      exfalso; nlinarith only [hcap,hu,(le_of_not_ge b81)]
                  ·
                    have hcap := cap (623/1600) (2/5) (27/32) (514639/1000000) (1163699/500000) (le_of_not_ge b54) ju (le_of_not_ge b80) (by norm_num) (by norm_num) (by norm_num)
                    exfalso; nlinarith only [hcap,hu,(le_of_not_ge b54)]
          ·
            by_cases b91 : j≤(303/800)
            ·
              by_cases b92 : y≤(15/16)
              ·
                by_cases b93 : j≤(589/1600)
                ·
                  by_cases b94 : y≤(29/32)
                  ·
                    have hcap := cap (143/400) (589/1600) (7/8) (473299/1000000) (288031/125000) (le_of_not_ge b13) b93 (le_of_not_ge b25) (by norm_num) (by norm_num) (by norm_num)
                    apply cell (143/400) (589/1600) (29/32) (288031/125000) (71083/500000) (93807/125000) (le_of_not_ge b13) b93 b94 (by norm_num) hcap <;> norm_num
                  ·
                    by_cases b95 : j≤(362813/1000000)
                    ·
                      have hcap := cap (143/400) (362813/1000000) (29/32) (404129/1000000) (2265513/1000000) (le_of_not_ge b13) b95 (le_of_not_ge b94) (by norm_num) (by norm_num) (by norm_num)
                      apply cell (143/400) (362813/1000000) (15/16) (2265513/1000000) (143081/1000000) (374641/500000) (le_of_not_ge b13) b95 b92 (by norm_num) hcap <;> norm_num
                    ·
                      by_cases b96 : y≤(59/64)
                      ·
                        have hcap := cap (362813/1000000) (589/1600) (29/32) (401769/1000000) (2264191/1000000) (le_of_not_ge b95) b93 (le_of_not_ge b94) (by norm_num) (by norm_num) (by norm_num)
                        apply cell (362813/1000000) (589/1600) (59/64) (2264191/1000000) (73029/500000) (754021/1000000) (le_of_not_ge b95) b93 b96 (by norm_num) hcap <;> norm_num
                      ·
                        by_cases b97 : j≤(365469/1000000)
                        ·
                          have hcap := cap (362813/1000000) (365469/1000000) (59/64) (367691/1000000) (2245107/1000000) (le_of_not_ge b95) b97 (le_of_not_ge b96) (by norm_num) (by norm_num) (by norm_num)
                          apply cell (362813/1000000) (365469/1000000) (15/16) (2245107/1000000) (146527/1000000) (753371/1000000) (le_of_not_ge b95) b97 b92 (by norm_num) hcap <;> norm_num
                        ·
                          have hcap := cap (365469/1000000) (589/1600) (59/64) (5731/15625) (11223/5000) (le_of_not_ge b97) b93 (le_of_not_ge b96) (by norm_num) (by norm_num) (by norm_num)
                          apply cell (365469/1000000) (589/1600) (15/16) (11223/5000) (147633/1000000) (47343/62500) (le_of_not_ge b97) b93 b92 (by norm_num) hcap <;> norm_num
                ·
                  by_cases b98 : y≤(29/32)
                  ·
                    by_cases b99 : j≤(186719/500000)
                    ·
                      by_cases b100 : y≤(57/64)
                      ·
                        have hcap := cap (589/1600) (186719/500000) (7/8) (231573/500000) (1149281/500000) (le_of_not_ge b93) b99 (le_of_not_ge b25) (by norm_num) (by norm_num) (by norm_num)
                        apply cell (589/1600) (186719/500000) (57/64) (1149281/500000) (29507/200000) (377697/500000) (le_of_not_ge b93) b99 b100 (by norm_num) hcap <;> norm_num
                      ·
                        have hcap := cap (589/1600) (186719/500000) (57/64) (26957/62500) (456147/200000) (le_of_not_ge b93) b99 (le_of_not_ge b100) (by norm_num) (by norm_num) (by norm_num)
                        apply cell (589/1600) (186719/500000) (29/32) (456147/200000) (147901/1000000) (379483/500000) (le_of_not_ge b93) b99 b98 (by norm_num) hcap <;> norm_num
                    ·
                      by_cases b101 : y≤(57/64)
                      ·
                        by_cases b102 : j≤(188047/500000)
                        ·
                          have hcap := cap (186719/500000) (188047/500000) (7/8) (91657/200000) (14349/6250) (le_of_not_ge b99) b102 (le_of_not_ge b25) (by norm_num) (by norm_num) (by norm_num)
                          apply cell (186719/500000) (188047/500000) (57/64) (14349/6250) (74921/500000) (11871/15625) (le_of_not_ge b99) b102 b101 (by norm_num) hcap <;> norm_num
                        ·
                          have hcap := cap (188047/500000) (303/800) (7/8) (91353/200000) (2294989/1000000) (le_of_not_ge b102) b91 (le_of_not_ge b25) (by norm_num) (by norm_num) (by norm_num)
                          apply cell (188047/500000) (303/800) (57/64) (2294989/1000000) (37741/250000) (382063/500000) (le_of_not_ge b102) b91 b101 (by norm_num) hcap <;> norm_num
                      ·
                        by_cases b103 : j≤(188047/500000)
                        ·
                          by_cases b104 : y≤(449219/500000)
                          ·
                            have hcap := cap (186719/500000) (188047/500000) (57/64) (53363/125000) (2278267/1000000) (le_of_not_ge b99) b103 (le_of_not_ge b101) (by norm_num) (by norm_num) (by norm_num)
                            apply cell (186719/500000) (188047/500000) (449219/500000) (2278267/1000000) (150597/1000000) (380759/500000) (le_of_not_ge b99) b103 b104 (by norm_num) hcap <;> norm_num
                          ·
                            have hcap := cap (186719/500000) (188047/500000) (449219/500000) (411213/1000000) (56737/25000) (le_of_not_ge b99) b103 (le_of_not_ge b104) (by norm_num) (by norm_num) (by norm_num)
                            apply cell (186719/500000) (188047/500000) (29/32) (56737/25000) (150779/1000000) (381633/500000) (le_of_not_ge b99) b103 b98 (by norm_num) hcap <;> norm_num
                        ·
                          by_cases b105 : y≤(449219/500000)
                          ·
                            by_cases b106 : j≤(188711/500000)
                            ·
                              have hcap := cap (188047/500000) (188711/500000) (57/64) (424747/1000000) (2277059/1000000) (le_of_not_ge b103) b106 (le_of_not_ge b101) (by norm_num) (by norm_num) (by norm_num)
                              apply cell (188047/500000) (188711/500000) (449219/500000) (2277059/1000000) (37937/250000) (190923/250000) (le_of_not_ge b103) b106 b105 (by norm_num) hcap <;> norm_num
                            ·
                              have hcap := cap (188711/500000) (303/800) (57/64) (106027/250000) (2276701/1000000) (le_of_not_ge b106) b91 (le_of_not_ge b101) (by norm_num) (by norm_num) (by norm_num)
                              apply cell (188711/500000) (303/800) (449219/500000) (2276701/1000000) (38077/250000) (382937/500000) (le_of_not_ge b106) b91 b105 (by norm_num) hcap <;> norm_num
                          ·
                            by_cases b107 : j≤(188711/500000)
                            ·
                              have hcap := cap (188047/500000) (188711/500000) (449219/500000) (409167/1000000) (1134167/500000) (le_of_not_ge b103) b107 (le_of_not_ge b105) (by norm_num) (by norm_num) (by norm_num)
                              apply cell (188047/500000) (188711/500000) (29/32) (1134167/500000) (18991/125000) (765427/1000000) (le_of_not_ge b103) b107 b98 (by norm_num) hcap <;> norm_num
                            ·
                              by_cases b108 : y≤(112793/125000)
                              ·
                                have hcap := cap (188711/500000) (303/800) (449219/500000) (204291/500000) (1134003/500000) (le_of_not_ge b107) b91 (le_of_not_ge b105) (by norm_num) (by norm_num) (by norm_num)
                                apply cell (188711/500000) (303/800) (112793/125000) (1134003/500000) (152689/1000000) (383369/500000) (le_of_not_ge b107) b91 b108 (by norm_num) hcap <;> norm_num
                              ·
                                have hcap := cap (188711/500000) (303/800) (112793/125000) (20041/50000) (113183/50000) (le_of_not_ge b107) b91 (le_of_not_ge b108) (by norm_num) (by norm_num) (by norm_num)
                                exfalso; nlinarith only [hcap,hu,(le_of_not_ge b107)]
                  ·
                    by_cases b109 : j≤(186719/500000)
                    ·
                      by_cases b110 : y≤(59/64)
                      ·
                        by_cases b111 : j≤(185391/500000)
                        ·
                          have hcap := cap (589/1600) (185391/500000) (29/32) (198863/500000) (2261927/1000000) (le_of_not_ge b93) b111 (le_of_not_ge b98) (by norm_num) (by norm_num) (by norm_num)
                          apply cell (589/1600) (185391/500000) (59/64) (2261927/1000000) (29669/200000) (151643/200000) (le_of_not_ge b93) b111 b110 (by norm_num) hcap <;> norm_num
                        ·
                          by_cases b112 : y≤(914063/1000000)
                          ·
                            have hcap := cap (185391/500000) (186719/500000) (29/32) (49577/125000) (452261/200000) (le_of_not_ge b111) b109 (le_of_not_ge b98) (by norm_num) (by norm_num) (by norm_num)
                            apply cell (185391/500000) (186719/500000) (914063/1000000) (452261/200000) (149851/1000000) (760713/1000000) (le_of_not_ge b111) b109 b112 (by norm_num) hcap <;> norm_num
                          ·
                            have hcap := cap (185391/500000) (186719/500000) (914063/1000000) (95203/250000) (450491/200000) (le_of_not_ge b111) b109 (le_of_not_ge b112) (by norm_num) (by norm_num) (by norm_num)
                            apply cell (185391/500000) (186719/500000) (59/64) (450491/200000) (37511/250000) (190609/250000) (le_of_not_ge b111) b109 b110 (by norm_num) hcap <;> norm_num
                      ·
                        by_cases b113 : j≤(185391/500000)
                        ·
                          by_cases b114 : y≤(116211/125000)
                          ·
                            have hcap := cap (589/1600) (185391/500000) (59/64) (91473/250000) (22441/10000) (le_of_not_ge b93) b113 (le_of_not_ge b110) (by norm_num) (by norm_num) (by norm_num)
                            apply cell (589/1600) (185391/500000) (116211/125000) (22441/10000) (14913/100000) (759937/1000000) (le_of_not_ge b93) b113 b114 (by norm_num) hcap <;> norm_num
                          ·
                            have hcap := cap (589/1600) (185391/500000) (116211/125000) (174987/500000) (1117593/500000) (le_of_not_ge b93) b113 (le_of_not_ge b114) (by norm_num) (by norm_num) (by norm_num)
                            apply cell (589/1600) (185391/500000) (15/16) (1117593/500000) (37333/250000) (152327/200000) (le_of_not_ge b93) b113 b92 (by norm_num) hcap <;> norm_num
                        ·
                          by_cases b115 : y≤(116211/125000)
                          ·
                            by_cases b116 : j≤(37211/100000)
                            ·
                              have hcap := cap (185391/500000) (37211/100000) (59/64) (18207/50000) (2243119/1000000) (le_of_not_ge b113) b116 (le_of_not_ge b110) (by norm_num) (by norm_num) (by norm_num)
                              apply cell (185391/500000) (37211/100000) (116211/125000) (2243119/1000000) (2348/15625) (47627/62500) (le_of_not_ge b113) b116 b115 (by norm_num) hcap <;> norm_num
                            ·
                              have hcap := cap (37211/100000) (186719/500000) (59/64) (90927/250000) (2242877/1000000) (le_of_not_ge b116) b109 (le_of_not_ge b110) (by norm_num) (by norm_num) (by norm_num)
                              apply cell (37211/100000) (186719/500000) (116211/125000) (2242877/1000000) (150827/1000000) (152827/200000) (le_of_not_ge b116) b109 b115 (by norm_num) hcap <;> norm_num
                          ·
                            by_cases b117 : j≤(37211/100000)
                            ·
                              by_cases b118 : y≤(466797/500000)
                              ·
                                have hcap := cap (185391/500000) (37211/100000) (116211/125000) (348337/1000000) (2234269/1000000) (le_of_not_ge b113) b117 (le_of_not_ge b115) (by norm_num) (by norm_num) (by norm_num)
                                apply cell (185391/500000) (37211/100000) (466797/500000) (2234269/1000000) (150669/1000000) (762879/1000000) (le_of_not_ge b113) b117 b118 (by norm_num) hcap <;> norm_num
                              ·
                                have hcap := cap (185391/500000) (37211/100000) (466797/500000) (85109/250000) (445969/200000) (le_of_not_ge b113) b117 (le_of_not_ge b118) (by norm_num) (by norm_num) (by norm_num)
                                apply cell (185391/500000) (37211/100000) (15/16) (445969/200000) (15077/100000) (763719/1000000) (le_of_not_ge b113) b117 b92 (by norm_num) hcap <;> norm_num
                            ·
                              by_cases b119 : y≤(466797/500000)
                              ·
                                by_cases b120 : j≤(186387/500000)
                                ·
                                  have hcap := cap (37211/100000) (186387/500000) (116211/125000) (347527/1000000) (279227/125000) (le_of_not_ge b117) b120 (le_of_not_ge b115) (by norm_num) (by norm_num) (by norm_num)
                                  apply cell (37211/100000) (186387/500000) (466797/500000) (279227/125000) (3781/25000) (381963/500000) (le_of_not_ge b117) b120 b119 (by norm_num) hcap <;> norm_num
                                ·
                                  have hcap := cap (186387/500000) (186719/500000) (116211/125000) (347341/1000000) (2233711/1000000) (le_of_not_ge b120) b109 (le_of_not_ge b115) (by norm_num) (by norm_num) (by norm_num)
                                  exfalso; nlinarith only [hcap,hu,(le_of_not_ge b120)]
                              ·
                                have hcap := cap (37211/100000) (186719/500000) (466797/500000) (42511/125000) (44593/20000) (le_of_not_ge b117) b109 (le_of_not_ge b119) (by norm_num) (by norm_num) (by norm_num)
                                exfalso; nlinarith only [hcap,hu,(le_of_not_ge b117)]
                    ·
                      by_cases b121 : y≤(59/64)
                      ·
                        by_cases b122 : j≤(188047/500000)
                        ·
                          by_cases b123 : y≤(914063/1000000)
                          ·
                            by_cases b124 : j≤(187383/500000)
                            ·
                              have hcap := cap (186719/500000) (187383/500000) (29/32) (394659/1000000) (226021/100000) (le_of_not_ge b109) b124 (le_of_not_ge b98) (by norm_num) (by norm_num) (by norm_num)
                              apply cell (186719/500000) (187383/500000) (914063/1000000) (226021/100000) (75499/500000) (762847/1000000) (le_of_not_ge b109) b124 b123 (by norm_num) hcap <;> norm_num
                            ·
                              have hcap := cap (187383/500000) (188047/500000) (29/32) (197061/500000) (2259909/1000000) (le_of_not_ge b124) b122 (le_of_not_ge b98) (by norm_num) (by norm_num) (by norm_num)
                              apply cell (187383/500000) (188047/500000) (914063/1000000) (2259909/1000000) (30311/200000) (764989/1000000) (le_of_not_ge b124) b122 b123 (by norm_num) hcap <;> norm_num
                          ·
                            by_cases b125 : j≤(187383/500000)
                            ·
                              have hcap := cap (186719/500000) (187383/500000) (914063/1000000) (47371/125000) (2251423/1000000) (le_of_not_ge b109) b125 (le_of_not_ge b123) (by norm_num) (by norm_num) (by norm_num)
                              apply cell (186719/500000) (187383/500000) (59/64) (2251423/1000000) (37797/250000) (382279/500000) (le_of_not_ge b109) b125 b121 (by norm_num) hcap <;> norm_num
                            ·
                              by_cases b126 : y≤(917969/1000000)
                              ·
                                have hcap := cap (187383/500000) (188047/500000) (914063/1000000) (189243/500000) (2251153/1000000) (le_of_not_ge b125) b122 (le_of_not_ge b123) (by norm_num) (by norm_num) (by norm_num)
                                apply cell (187383/500000) (188047/500000) (917969/1000000) (2251153/1000000) (18993/125000) (765841/1000000) (le_of_not_ge b125) b122 b126 (by norm_num) hcap <;> norm_num
                              ·
                                have hcap := cap (187383/500000) (188047/500000) (917969/1000000) (370669/1000000) (89871/40000) (le_of_not_ge b125) b122 (le_of_not_ge b126) (by norm_num) (by norm_num) (by norm_num)
                                exfalso; nlinarith only [hcap,hu,(le_of_not_ge b125)]
                        ·
                          by_cases b127 : y≤(914063/1000000)
                          ·
                            by_cases b128 : j≤(188711/500000)
                            ·
                              by_cases b129 : y≤(910157/1000000)
                              ·
                                have hcap := cap (188047/500000) (188711/500000) (29/32) (98397/250000) (225961/100000) (le_of_not_ge b122) b128 (le_of_not_ge b98) (by norm_num) (by norm_num) (by norm_num)
                                apply cell (188047/500000) (188711/500000) (910157/1000000) (225961/100000) (152313/1000000) (383143/500000) (le_of_not_ge b122) b128 b129 (by norm_num) hcap <;> norm_num
                              ·
                                have hcap := cap (188047/500000) (188711/500000) (910157/1000000) (385797/1000000) (2255247/1000000) (le_of_not_ge b122) b128 (le_of_not_ge b129) (by norm_num) (by norm_num) (by norm_num)
                                exfalso; nlinarith only [hcap,hu,(le_of_not_ge b122)]
                            ·
                              have hcap := cap (188711/500000) (303/800) (29/32) (393059/1000000) (1129657/500000) (le_of_not_ge b128) b91 (le_of_not_ge b98) (by norm_num) (by norm_num) (by norm_num)
                              exfalso; nlinarith only [hcap,hu,(le_of_not_ge b128)]
                          ·
                            have hcap := cap (188047/500000) (303/800) (914063/1000000) (189433/500000) (450273/200000) (le_of_not_ge b122) b91 (le_of_not_ge b127) (by norm_num) (by norm_num) (by norm_num)
                            exfalso; nlinarith only [hcap,hu,(le_of_not_ge b122)]
                      ·
                        by_cases b130 : j≤(188047/500000)
                        ·
                          by_cases b131 : y≤(116211/125000)
                          ·
                            by_cases b132 : j≤(187383/500000)
                            ·
                              by_cases b133 : y≤(462891/500000)
                              ·
                                by_cases b134 : j≤(187051/500000)
                                ·
                                  have hcap := cap (186719/500000) (187051/500000) (59/64) (362847/1000000) (448479/200000) (le_of_not_ge b109) b134 (le_of_not_ge b121) (by norm_num) (by norm_num) (by norm_num)
                                  apply cell (186719/500000) (187051/500000) (462891/500000) (448479/200000) (151597/1000000) (382173/500000) (le_of_not_ge b109) b134 b133 (by norm_num) hcap <;> norm_num
                                ·
                                  have hcap := cap (187051/500000) (187383/500000) (59/64) (181317/500000) (560569/250000) (le_of_not_ge b134) b132 (le_of_not_ge b121) (by norm_num) (by norm_num) (by norm_num)
                                  exfalso; nlinarith only [hcap,hu,(le_of_not_ge b134)]
                              ·
                                have hcap := cap (186719/500000) (187383/500000) (462891/500000) (44429/125000) (1119121/500000) (le_of_not_ge b109) b132 (le_of_not_ge b133) (by norm_num) (by norm_num) (by norm_num)
                                exfalso; nlinarith only [hcap,hu,(le_of_not_ge b109)]
                            ·
                              have hcap := cap (187383/500000) (188047/500000) (59/64) (90713/250000) (1121199/500000) (le_of_not_ge b132) b130 (le_of_not_ge b121) (by norm_num) (by norm_num) (by norm_num)
                              exfalso; nlinarith only [hcap,hu,(le_of_not_ge b132)]
                          ·
                            have hcap := cap (186719/500000) (188047/500000) (116211/125000) (348451/1000000) (2234333/1000000) (le_of_not_ge b109) b130 (le_of_not_ge b131) (by norm_num) (by norm_num) (by norm_num)
                            exfalso; nlinarith only [hcap,hu,(le_of_not_ge b109)]
                        ·
                          have hcap := cap (188047/500000) (303/800) (59/64) (363287/1000000) (2242641/1000000) (le_of_not_ge b130) b91 (le_of_not_ge b121) (by norm_num) (by norm_num) (by norm_num)
                          exfalso; nlinarith only [hcap,hu,(le_of_not_ge b130)]
              ·
                by_cases b135 : j≤(589/1600)
                ·
                  by_cases b136 : y≤(31/32)
                  ·
                    by_cases b137 : j≤(362813/1000000)
                    ·
                      by_cases b138 : y≤(61/64)
                      ·
                        have hcap := cap (143/400) (362813/1000000) (15/16) (33857/100000) (1393/625) (le_of_not_ge b13) b137 (le_of_not_ge b92) (by norm_num) (by norm_num) (by norm_num)
                        apply cell (143/400) (362813/1000000) (61/64) (1393/625) (144679/1000000) (376371/500000) (le_of_not_ge b13) b137 b138 (by norm_num) hcap <;> norm_num
                      ·
                        by_cases b139 : j≤(360157/1000000)
                        ·
                          have hcap := cap (143/400) (360157/1000000) (61/64) (60797/200000) (276179/125000) (le_of_not_ge b13) b139 (le_of_not_ge b138) (by norm_num) (by norm_num) (by norm_num)
                          apply cell (143/400) (360157/1000000) (31/32) (276179/125000) (14519/100000) (150427/200000) (le_of_not_ge b13) b139 b136 (by norm_num) hcap <;> norm_num
                        ·
                          have hcap := cap (360157/1000000) (362813/1000000) (61/64) (151767/500000) (110459/50000) (le_of_not_ge b139) b137 (le_of_not_ge b138) (by norm_num) (by norm_num) (by norm_num)
                          apply cell (360157/1000000) (362813/1000000) (31/32) (110459/50000) (73143/500000) (75611/100000) (le_of_not_ge b139) b137 b136 (by norm_num) hcap <;> norm_num
                    ·
                      by_cases b140 : y≤(61/64)
                      ·
                        by_cases b141 : j≤(365469/1000000)
                        ·
                          have hcap := cap (362813/1000000) (365469/1000000) (15/16) (335391/1000000) (2227019/1000000) (le_of_not_ge b137) b141 (le_of_not_ge b92) (by norm_num) (by norm_num) (by norm_num)
                          apply cell (362813/1000000) (365469/1000000) (61/64) (2227019/1000000) (146947/1000000) (756787/1000000) (le_of_not_ge b137) b141 b140 (by norm_num) hcap <;> norm_num
                        ·
                          by_cases b142 : y≤(945313/1000000)
                          ·
                            have hcap := cap (365469/1000000) (589/1600) (15/16) (334719/1000000) (2226643/1000000) (le_of_not_ge b141) b135 (le_of_not_ge b92) (by norm_num) (by norm_num) (by norm_num)
                            apply cell (365469/1000000) (589/1600) (945313/1000000) (2226643/1000000) (29687/200000) (379593/500000) (le_of_not_ge b141) b135 b142 (by norm_num) hcap <;> norm_num
                          ·
                            by_cases b143 : j≤(366797/1000000)
                            ·
                              have hcap := cap (365469/1000000) (366797/1000000) (945313/1000000) (317803/1000000) (221717/100000) (le_of_not_ge b141) b143 (le_of_not_ge b142) (by norm_num) (by norm_num) (by norm_num)
                              apply cell (365469/1000000) (366797/1000000) (61/64) (221717/100000) (3717/25000) (37941/50000) (le_of_not_ge b141) b143 b140 (by norm_num) hcap <;> norm_num
                            ·
                              have hcap := cap (366797/1000000) (589/1600) (945313/1000000) (79383/250000) (1108509/500000) (le_of_not_ge b143) b135 (le_of_not_ge b142) (by norm_num) (by norm_num) (by norm_num)
                              apply cell (366797/1000000) (589/1600) (61/64) (1108509/500000) (149231/1000000) (38043/50000) (le_of_not_ge b143) b135 b140 (by norm_num) hcap <;> norm_num
                      ·
                        by_cases b144 : j≤(365469/1000000)
                        ·
                          by_cases b145 : y≤(480469/500000)
                          ·
                            have hcap := cap (362813/1000000) (365469/1000000) (61/64) (303091/1000000) (2208931/1000000) (le_of_not_ge b137) b144 (le_of_not_ge b140) (by norm_num) (by norm_num) (by norm_num)
                            apply cell (362813/1000000) (365469/1000000) (480469/500000) (2208931/1000000) (29553/200000) (758461/1000000) (le_of_not_ge b137) b144 b145 (by norm_num) hcap <;> norm_num
                          ·
                            by_cases b146 : j≤(364141/1000000)
                            ·
                              have hcap := cap (362813/1000000) (364141/1000000) (480469/500000) (286051/1000000) (2199389/1000000) (le_of_not_ge b137) b146 (le_of_not_ge b145) (by norm_num) (by norm_num) (by norm_num)
                              apply cell (362813/1000000) (364141/1000000) (31/32) (2199389/1000000) (148021/1000000) (189527/250000) (le_of_not_ge b137) b146 b136 (by norm_num) hcap <;> norm_num
                            ·
                              have hcap := cap (364141/1000000) (365469/1000000) (480469/500000) (142947/500000) (2199301/1000000) (le_of_not_ge b146) b144 (le_of_not_ge b145) (by norm_num) (by norm_num) (by norm_num)
                              apply cell (364141/1000000) (365469/1000000) (31/32) (2199301/1000000) (148569/1000000) (760113/1000000) (le_of_not_ge b146) b144 b136 (by norm_num) hcap <;> norm_num
                        ·
                          by_cases b147 : y≤(480469/500000)
                          ·
                            by_cases b148 : j≤(366797/1000000)
                            ·
                              have hcap := cap (365469/1000000) (366797/1000000) (61/64) (301771/1000000) (34503/15625) (le_of_not_ge b144) b148 (le_of_not_ge b140) (by norm_num) (by norm_num) (by norm_num)
                              apply cell (365469/1000000) (366797/1000000) (480469/500000) (34503/15625) (4653/31250) (190121/250000) (le_of_not_ge b144) b148 b147 (by norm_num) hcap <;> norm_num
                            ·
                              by_cases b149 : y≤(119629/125000)
                              ·
                                have hcap := cap (366797/1000000) (589/1600) (61/64) (301559/1000000) (1104037/500000) (le_of_not_ge b148) b135 (le_of_not_ge b140) (by norm_num) (by norm_num) (by norm_num)
                                apply cell (366797/1000000) (589/1600) (119629/125000) (1104037/500000) (3741/25000) (761689/1000000) (le_of_not_ge b148) b135 b149 (by norm_num) hcap <;> norm_num
                              ·
                                have hcap := cap (366797/1000000) (589/1600) (119629/125000) (29357/100000) (5509/2500) (le_of_not_ge b148) b135 (le_of_not_ge b149) (by norm_num) (by norm_num) (by norm_num)
                                apply cell (366797/1000000) (589/1600) (480469/500000) (5509/2500) (149749/1000000) (47657/62500) (le_of_not_ge b148) b135 b147 (by norm_num) hcap <;> norm_num
                          ·
                            by_cases b150 : j≤(366797/1000000)
                            ·
                              by_cases b151 : y≤(241211/250000)
                              ·
                                have hcap := cap (365469/1000000) (366797/1000000) (480469/500000) (142869/500000) (1099607/500000) (le_of_not_ge b144) b150 (le_of_not_ge b147) (by norm_num) (by norm_num) (by norm_num)
                                apply cell (365469/1000000) (366797/1000000) (241211/250000) (1099607/500000) (14931/100000) (761307/1000000) (le_of_not_ge b144) b150 b151 (by norm_num) hcap <;> norm_num
                              ·
                                exact False.elim (empty (366797/1000000) (241211/250000) b150 (le_of_not_ge b151) (by norm_num) (by norm_num) (by norm_num))
                            ·
                              have hcap := cap (366797/1000000) (589/1600) (480469/500000) (285583/1000000) (2199127/1000000) (le_of_not_ge b150) b135 (le_of_not_ge b147) (by norm_num) (by norm_num) (by norm_num)
                              exfalso; nlinarith only [hcap,hu,(le_of_not_ge b150)]
                  ·
                    exact False.elim (empty (589/1600) (31/32) b135 (le_of_not_ge b136) (by norm_num) (by norm_num) (by norm_num))
                ·
                  by_cases b152 : y≤(31/32)
                  ·
                    by_cases b153 : j≤(186719/500000)
                    ·
                      by_cases b154 : y≤(61/64)
                      ·
                        by_cases b155 : j≤(185391/500000)
                        ·
                          by_cases b156 : y≤(945313/1000000)
                          ·
                            by_cases b157 : j≤(184727/500000)
                            ·
                              have hcap := cap (589/1600) (184727/500000) (15/16) (166591/500000) (1112891/500000) (le_of_not_ge b135) b157 (le_of_not_ge b92) (by norm_num) (by norm_num) (by norm_num)
                              apply cell (589/1600) (184727/500000) (945313/1000000) (1112891/500000) (149571/1000000) (152249/200000) (le_of_not_ge b135) b157 b156 (by norm_num) hcap <;> norm_num
                            ·
                              by_cases b158 : y≤(941407/1000000)
                              ·
                                have hcap := cap (184727/500000) (185391/500000) (15/16) (332857/1000000) (1391/625) (le_of_not_ge b157) b155 (le_of_not_ge b92) (by norm_num) (by norm_num) (by norm_num)
                                apply cell (184727/500000) (185391/500000) (941407/1000000) (1391/625) (1879/12500) (190619/250000) (le_of_not_ge b157) b155 b158 (by norm_num) hcap <;> norm_num
                              ·
                                have hcap := cap (184727/500000) (185391/500000) (941407/1000000) (12997/40000) (2221159/1000000) (le_of_not_ge b157) b155 (le_of_not_ge b158) (by norm_num) (by norm_num) (by norm_num)
                                apply cell (184727/500000) (185391/500000) (945313/1000000) (2221159/1000000) (18803/125000) (763311/1000000) (le_of_not_ge b157) b155 b156 (by norm_num) hcap <;> norm_num
                          ·
                            by_cases b159 : j≤(184727/500000)
                            ·
                              by_cases b160 : y≤(949219/1000000)
                              ·
                                have hcap := cap (589/1600) (184727/500000) (945313/1000000) (19829/62500) (554217/250000) (le_of_not_ge b135) b159 (le_of_not_ge b156) (by norm_num) (by norm_num) (by norm_num)
                                apply cell (589/1600) (184727/500000) (949219/1000000) (554217/250000) (149977/1000000) (4763/6250) (le_of_not_ge b135) b159 b160 (by norm_num) hcap <;> norm_num
                              ·
                                have hcap := cap (589/1600) (184727/500000) (949219/1000000) (154653/500000) (553103/250000) (le_of_not_ge b135) b159 (le_of_not_ge b160) (by norm_num) (by norm_num) (by norm_num)
                                apply cell (589/1600) (184727/500000) (61/64) (553103/250000) (150083/1000000) (762909/1000000) (le_of_not_ge b135) b159 b154 (by norm_num) hcap <;> norm_num
                            ·
                              by_cases b161 : y≤(949219/1000000)
                              ·
                                by_cases b162 : j≤(185059/500000)
                                ·
                                  have hcap := cap (184727/500000) (185059/500000) (945313/1000000) (316559/1000000) (1108237/500000) (le_of_not_ge b159) b162 (le_of_not_ge b156) (by norm_num) (by norm_num) (by norm_num)
                                  exfalso; nlinarith only [hcap,hu,(le_of_not_ge b159)]
                                ·
                                  have hcap := cap (185059/500000) (185391/500000) (945313/1000000) (316427/1000000) (5541/2500) (le_of_not_ge b162) b155 (le_of_not_ge b156) (by norm_num) (by norm_num) (by norm_num)
                                  exfalso; nlinarith only [hcap,hu,(le_of_not_ge b162)]
                              ·
                                have hcap := cap (184727/500000) (185391/500000) (949219/1000000) (309067/1000000) (1106139/500000) (le_of_not_ge b159) b155 (le_of_not_ge b161) (by norm_num) (by norm_num) (by norm_num)
                                exfalso; nlinarith only [hcap,hu,(le_of_not_ge b159)]
                        ·
                          by_cases b163 : y≤(945313/1000000)
                          ·
                            by_cases b164 : j≤(37211/100000)
                            ·
                              by_cases b165 : y≤(941407/1000000)
                              ·
                                by_cases b166 : j≤(185723/500000)
                                ·
                                  have hcap := cap (185391/500000) (185723/500000) (15/16) (3321/10000) (2225177/1000000) (le_of_not_ge b155) b166 (le_of_not_ge b92) (by norm_num) (by norm_num) (by norm_num)
                                  apply cell (185391/500000) (185723/500000) (941407/1000000) (2225177/1000000) (150889/1000000) (381757/500000) (le_of_not_ge b155) b166 b165 (by norm_num) hcap <;> norm_num
                                ·
                                  have hcap := cap (185723/500000) (37211/100000) (15/16) (16597/50000) (2225087/1000000) (le_of_not_ge b166) b164 (le_of_not_ge b92) (by norm_num) (by norm_num) (by norm_num)
                                  exfalso; nlinarith only [hcap,hu,(le_of_not_ge b166)]
                              ·
                                have hcap := cap (185391/500000) (37211/100000) (941407/1000000) (40579/125000) (1110497/500000) (le_of_not_ge b155) b164 (le_of_not_ge b165) (by norm_num) (by norm_num) (by norm_num)
                                exfalso; nlinarith only [hcap,hu,(le_of_not_ge b155)]
                            ·
                              have hcap := cap (37211/100000) (186719/500000) (15/16) (66443/200000) (2225241/1000000) (le_of_not_ge b164) b153 (le_of_not_ge b92) (by norm_num) (by norm_num) (by norm_num)
                              exfalso; nlinarith only [hcap,hu,(le_of_not_ge b164)]
                          ·
                            have hcap := cap (185391/500000) (186719/500000) (945313/1000000) (317601/1000000) (2217057/1000000) (le_of_not_ge b155) b153 (le_of_not_ge b163) (by norm_num) (by norm_num) (by norm_num)
                            exfalso; nlinarith only [hcap,hu,(le_of_not_ge b155)]
                      ·
                        by_cases b167 : j≤(185391/500000)
                        ·
                          have hcap := cap (589/1600) (185391/500000) (61/64) (12089/40000) (2208447/1000000) (le_of_not_ge b135) b167 (le_of_not_ge b154) (by norm_num) (by norm_num) (by norm_num)
                          exfalso; nlinarith only [hcap,hu,(le_of_not_ge b135)]
                        ·
                          have hcap := cap (185391/500000) (186719/500000) (61/64) (1509/5000) (2208209/1000000) (le_of_not_ge b167) b153 (le_of_not_ge b154) (by norm_num) (by norm_num) (by norm_num)
                          exfalso; nlinarith only [hcap,hu,(le_of_not_ge b167)]
                    ·
                      have hcap := cap (186719/500000) (303/800) (15/16) (33449/100000) (445303/200000) (le_of_not_ge b153) b91 (le_of_not_ge b92) (by norm_num) (by norm_num) (by norm_num)
                      exfalso; nlinarith only [hcap,hu,(le_of_not_ge b153)]
                  ·
                    have hcap := cap (589/1600) (303/800) (31/32) (275651/1000000) (438713/200000) (le_of_not_ge b135) b91 (le_of_not_ge b152) (by norm_num) (by norm_num) (by norm_num)
                    exfalso; nlinarith only [hcap,hu,(le_of_not_ge b135)]
            ·
              by_cases b168 : y≤(15/16)
              ·
                by_cases b169 : j≤(623/1600)
                ·
                  by_cases b170 : y≤(29/32)
                  ·
                    by_cases b171 : j≤(384063/1000000)
                    ·
                      by_cases b172 : y≤(57/64)
                      ·
                        by_cases b173 : j≤(381407/1000000)
                        ·
                          by_cases b174 : y≤(882813/1000000)
                          ·
                            have hcap := cap (303/800) (381407/1000000) (7/8) (227633/500000) (2294149/1000000) (le_of_not_ge b91) b173 (le_of_not_ge b25) (by norm_num) (by norm_num) (by norm_num)
                            apply cell (303/800) (381407/1000000) (882813/1000000) (2294149/1000000) (152491/1000000) (766793/1000000) (le_of_not_ge b91) b173 b174 (by norm_num) hcap <;> norm_num
                          ·
                            by_cases b175 : j≤(380079/1000000)
                            ·
                              have hcap := cap (303/800) (380079/1000000) (882813/1000000) (438943/1000000) (2285009/1000000) (le_of_not_ge b91) b175 (le_of_not_ge b174) (by norm_num) (by norm_num) (by norm_num)
                              apply cell (303/800) (380079/1000000) (57/64) (2285009/1000000) (76347/500000) (76633/100000) (le_of_not_ge b91) b175 b172 (by norm_num) hcap <;> norm_num
                            ·
                              by_cases b176 : y≤(886719/1000000)
                              ·
                                have hcap := cap (380079/1000000) (381407/1000000) (882813/1000000) (438257/1000000) (142789/62500) (le_of_not_ge b175) b173 (le_of_not_ge b174) (by norm_num) (by norm_num) (by norm_num)
                                apply cell (380079/1000000) (381407/1000000) (886719/1000000) (142789/62500) (7673/50000) (76767/100000) (le_of_not_ge b175) b173 b176 (by norm_num) hcap <;> norm_num
                              ·
                                have hcap := cap (380079/1000000) (381407/1000000) (886719/1000000) (8611/20000) (2280309/1000000) (le_of_not_ge b175) b173 (le_of_not_ge b176) (by norm_num) (by norm_num) (by norm_num)
                                exfalso; nlinarith only [hcap,hu,(le_of_not_ge b175)]
                        ·
                          by_cases b177 : y≤(882813/1000000)
                          ·
                            by_cases b178 : j≤(76547/200000)
                            ·
                              by_cases b179 : y≤(878907/1000000)
                              ·
                                have hcap := cap (381407/1000000) (76547/200000) (7/8) (452941/1000000) (2292847/1000000) (le_of_not_ge b173) b178 (le_of_not_ge b25) (by norm_num) (by norm_num) (by norm_num)
                                apply cell (381407/1000000) (76547/200000) (878907/1000000) (2292847/1000000) (76927/500000) (192037/250000) (le_of_not_ge b173) b178 b179 (by norm_num) hcap <;> norm_num
                              ·
                                have hcap := cap (381407/1000000) (76547/200000) (878907/1000000) (222629/500000) (457709/200000) (le_of_not_ge b173) b178 (le_of_not_ge b179) (by norm_num) (by norm_num) (by norm_num)
                                apply cell (381407/1000000) (76547/200000) (882813/1000000) (457709/200000) (153937/1000000) (30761/40000) (le_of_not_ge b173) b178 b177 (by norm_num) hcap <;> norm_num
                            ·
                              have hcap := cap (76547/200000) (384063/1000000) (7/8) (113053/250000) (2292439/1000000) (le_of_not_ge b178) b171 (le_of_not_ge b25) (by norm_num) (by norm_num) (by norm_num)
                              exfalso; nlinarith only [hcap,hu,(le_of_not_ge b178)]
                          ·
                            have hcap := cap (381407/1000000) (384063/1000000) (882813/1000000) (438423/1000000) (2284717/1000000) (le_of_not_ge b173) b171 (le_of_not_ge b177) (by norm_num) (by norm_num) (by norm_num)
                            exfalso; nlinarith only [hcap,hu,(le_of_not_ge b173)]
                      ·
                        by_cases b180 : j≤(381407/1000000)
                        ·
                          by_cases b181 : y≤(449219/500000)
                          ·
                            by_cases b182 : j≤(380079/1000000)
                            ·
                              by_cases b183 : y≤(223633/250000)
                              ·
                                have hcap := cap (303/800) (380079/1000000) (57/64) (211737/500000) (1138173/500000) (le_of_not_ge b91) b182 (le_of_not_ge b172) (by norm_num) (by norm_num) (by norm_num)
                                apply cell (303/800) (380079/1000000) (223633/250000) (1138173/500000) (153071/1000000) (767201/1000000) (le_of_not_ge b91) b182 b183 (by norm_num) hcap <;> norm_num
                              ·
                                have hcap := cap (303/800) (380079/1000000) (223633/250000) (415737/1000000) (2272013/1000000) (le_of_not_ge b91) b182 (le_of_not_ge b183) (by norm_num) (by norm_num) (by norm_num)
                                exfalso; nlinarith only [hcap,hu,(le_of_not_ge b91)]
                            ·
                              have hcap := cap (380079/1000000) (381407/1000000) (57/64) (211421/500000) (284499/125000) (le_of_not_ge b182) b180 (le_of_not_ge b172) (by norm_num) (by norm_num) (by norm_num)
                              exfalso; nlinarith only [hcap,hu,(le_of_not_ge b182)]
                          ·
                            have hcap := cap (303/800) (381407/1000000) (449219/500000) (204427/500000) (2268159/1000000) (le_of_not_ge b91) b180 (le_of_not_ge b181) (by norm_num) (by norm_num) (by norm_num)
                            exfalso; nlinarith only [hcap,hu,(le_of_not_ge b91)]
                        ·
                          have hcap := cap (381407/1000000) (384063/1000000) (57/64) (211531/500000) (455223/200000) (le_of_not_ge b180) b171 (le_of_not_ge b172) (by norm_num) (by norm_num) (by norm_num)
                          exfalso; nlinarith only [hcap,hu,(le_of_not_ge b180)]
                    ·
                      have hcap := cap (384063/1000000) (623/1600) (7/8) (45401/100000) (1146723/500000) (le_of_not_ge b171) b169 (le_of_not_ge b25) (by norm_num) (by norm_num) (by norm_num)
                      exfalso; nlinarith only [hcap,hu,(le_of_not_ge b171)]
                  ·
                    have hcap := cap (303/800) (623/1600) (29/32) (398497/1000000) (2262359/1000000) (le_of_not_ge b91) b169 (le_of_not_ge b170) (by norm_num) (by norm_num) (by norm_num)
                    exfalso; nlinarith only [hcap,hu,(le_of_not_ge b91)]
                ·
                  have hcap := cap (623/1600) (2/5) (7/8) (454447/1000000) (2293691/1000000) (le_of_not_ge b169) ju (le_of_not_ge b25) (by norm_num) (by norm_num) (by norm_num)
                  exfalso; nlinarith only [hcap,hu,(le_of_not_ge b169)]
              ·
                have hcap := cap (303/800) (2/5) (15/16) (343433/1000000) (2231523/1000000) (le_of_not_ge b91) ju (le_of_not_ge b168) (by norm_num) (by norm_num) (by norm_num)
                exfalso; nlinarith only [hcap,hu,(le_of_not_ge b91)]
end Borcea
