import Mathlib.Tactic
namespace Borcea

/-- Certified drift and quadratic angle rows for the first fifth. The signed
third-moment inequality eliminates the two extreme moments occurring together. -/
theorem inner_twenty_drift_angles {j y r : ℝ}
    (hj : 23/100≤j) (ju : j≤2/5) (hy : 0≤y) (yu : y≤1)
    (hs : (1-2*j)^2+y^2≤1) (hr : 0≤r) (hu : r≤1/6) (hd : j≤12/5*r)
    (hproj : j^2≤r*((101/50)*j+(2/5)*(59/80+(111/400)*j-(3/4)*y))) :
    ∃ d v : ℝ, 0≤d ∧ d≤1 ∧ 0≤v ∧ v≤1 ∧ d*(103/96)≤r ∧
      (1-v^2)*y≤2*v*(1-2*j) ∧ (1-(11/20)*d)*v≤11/20+d := by
  have jp : 0<j := by linarith only [hj]
  have cap (l u Y T K : ℝ) (hl : l≤j) (hh : j≤u) (hY : Y≤y)
      (hT : 0≤T) (htop : 59/80+111/400*u-(3/4)*Y≤T*l)
      (hK : 12/5≤K ∨ 101/50+(2/5)*T≤K) : j≤K*r := by
    rcases hK with h | h
    · exact hd.trans (mul_le_mul_of_nonneg_right h hr)
    · have base : 59/80+(111/400)*j-(3/4)*y≤T*j := by
        nlinarith only [hh,hY,htop,mul_le_mul_of_nonneg_left hl hT]
      apply (mul_le_mul_iff_left₀ jp).mp
      nlinarith only [hproj,mul_le_mul_of_nonneg_left base hr,
        mul_le_mul_of_nonneg_right h (mul_nonneg hr jp.le)]
  have cell (l u Y K d v : ℝ) (hl : l≤j) (hh : j≤u) (hY : y≤Y) (hp : 0<K) (h : j≤K*r)
      (d0 : 0≤d) (d1 : d≤1) (v0 : 0≤v) (v1 : v≤1) (c1 : K*d*(103/96)≤l)
      (c2 : (1-v^2)*Y≤2*v*(1-2*u)) (c3 : (1-(11/20)*d)*v≤11/20+d) :
      ∃ d v : ℝ, 0≤d ∧ d≤1 ∧ 0≤v ∧ v≤1 ∧ d*(103/96)≤r ∧
        (1-v^2)*y≤2*v*(1-2*j) ∧ (1-(11/20)*d)*v≤11/20+d := by
    refine ⟨d,v,d0,d1,v0,v1,?_,?_,c3⟩
    · apply (mul_le_mul_iff_right₀ hp).mp; nlinarith only [c1,hl,h]
    · have c := pow_le_pow_left₀ v0 v1 2
      nlinarith only [c2,mul_le_mul_of_nonneg_left hY (show 0≤1-v^2 by linarith only [c]),
        mul_le_mul_of_nonneg_left hh v0]
  have empty (u Y : ℝ) (hh : j≤u) (hY : Y≤y) (h0 : 0≤Y) (h1 : 0≤1-2*u)
      (h2 : 1<(1-2*u)^2+Y^2) : False := by
    nlinarith only [hs,h2,pow_le_pow_left₀ h0 hY 2,pow_le_pow_left₀ h1
      (show 1-2*u≤1-2*j by linarith only [hh]) 2]
  by_cases b1 : y≤(1/2)
  ·
    by_cases b2 : j≤(63/200)
    ·
      have hcap := cap (23/100) (63/200) 0 (3586577/1000000) (2400001/1000000) hj b2 hy (by norm_num) (by norm_num) (by norm_num)
      apply cell (23/100) (63/200) (1/2) (2400001/1000000) (2233/25000) (672349/1000000) hj b2 b1 (by norm_num) hcap <;> norm_num
    ·
      have hcap := cap (63/200) (2/5) 0 (2693651/1000000) (2400001/1000000) (le_of_not_ge b2) ju hy (by norm_num) (by norm_num) (by norm_num)
      apply cell (63/200) (2/5) (1/2) (2400001/1000000) (12233/100000) (180207/250000) (le_of_not_ge b2) ju b1 (by norm_num) hcap <;> norm_num
  ·
    by_cases b3 : j≤(63/200)
    ·
      by_cases b4 : y≤(3/4)
      ·
        have hcap := cap (23/100) (63/200) (1/2) (978071/500000) (2400001/1000000) hj b3 (le_of_not_ge b1) (by norm_num) (by norm_num) (by norm_num)
        apply cell (23/100) (63/200) (3/4) (2400001/1000000) (2233/25000) (672349/1000000) hj b3 b4 (by norm_num) hcap <;> norm_num
      ·
        by_cases b5 : j≤(109/400)
        ·
          have hcap := cap (23/100) (109/400) (3/4) (1089647/1000000) (2400001/1000000) hj b5 (le_of_not_ge b4) (by norm_num) (by norm_num) (by norm_num)
          apply cell (23/100) (109/400) 1 (2400001/1000000) (2233/25000) (672349/1000000) hj b5 yu (by norm_num) hcap <;> norm_num
        ·
          have hcap := cap (109/400) (63/200) (3/4) (481491/500000) (2400001/1000000) (le_of_not_ge b5) b3 (le_of_not_ge b4) (by norm_num) (by norm_num) (by norm_num)
          apply cell (109/400) (63/200) 1 (2400001/1000000) (4233/40000) (139271/200000) (le_of_not_ge b5) b3 yu (by norm_num) hcap <;> norm_num
    ·
      by_cases b6 : y≤(3/4)
      ·
        by_cases b7 : j≤(143/400)
        ·
          have hcap := cap (63/200) (143/400) (1/2) (293147/200000) (2400001/1000000) (le_of_not_ge b3) b7 (le_of_not_ge b1) (by norm_num) (by norm_num) (by norm_num)
          apply cell (63/200) (143/400) (3/4) (2400001/1000000) (12233/100000) (180207/250000) (le_of_not_ge b3) b7 b6 (by norm_num) hcap <;> norm_num
        ·
          by_cases b8 : y≤(5/8)
          ·
            have hcap := cap (143/400) (2/5) (1/2) (331119/250000) (2400001/1000000) (le_of_not_ge b7) ju (le_of_not_ge b1) (by norm_num) (by norm_num) (by norm_num)
            apply cell (143/400) (2/5) (5/8) (2400001/1000000) (69417/500000) (37289/50000) (le_of_not_ge b7) ju b8 (by norm_num) hcap <;> norm_num
          ·
            by_cases b9 : j≤(303/800)
            ·
              have hcap := cap (143/400) (303/800) (5/8) (65359/62500) (2400001/1000000) (le_of_not_ge b7) b9 (le_of_not_ge b8) (by norm_num) (by norm_num) (by norm_num)
              apply cell (143/400) (303/800) (3/4) (2400001/1000000) (69417/500000) (37289/50000) (le_of_not_ge b7) b9 b6 (by norm_num) hcap <;> norm_num
            ·
              by_cases b10 : y≤(11/16)
              ·
                have hcap := cap (303/800) (2/5) (5/8) (1002641/1000000) (2400001/1000000) (le_of_not_ge b9) ju (le_of_not_ge b8) (by norm_num) (by norm_num) (by norm_num)
                apply cell (303/800) (2/5) (11/16) (2400001/1000000) (147087/1000000) (758443/1000000) (le_of_not_ge b9) ju b10 (by norm_num) hcap <;> norm_num
              ·
                by_cases b11 : j≤(623/1600)
                ·
                  have hcap := cap (303/800) (623/1600) (11/16) (435547/500000) (1184219/500000) (le_of_not_ge b9) b11 (le_of_not_ge b10) (by norm_num) (by norm_num) (by norm_num)
                  apply cell (303/800) (623/1600) (3/4) (1184219/500000) (149047/1000000) (761469/1000000) (le_of_not_ge b9) b11 b6 (by norm_num) hcap <;> norm_num
                ·
                  have hcap := cap (623/1600) (2/5) (11/16) (53431/62500) (2361959/1000000) (le_of_not_ge b11) ju (le_of_not_ge b10) (by norm_num) (by norm_num) (by norm_num)
                  apply cell (623/1600) (2/5) (3/4) (2361959/1000000) (9603/62500) (768599/1000000) (le_of_not_ge b11) ju b6 (by norm_num) hcap <;> norm_num
      ·
        by_cases b12 : j≤(143/400)
        ·
          by_cases b13 : y≤(7/8)
          ·
            by_cases b14 : j≤(269/800)
            ·
              have hcap := cap (63/200) (269/800) (3/4) (13309/15625) (2360711/1000000) (le_of_not_ge b3) b14 (le_of_not_ge b6) (by norm_num) (by norm_num) (by norm_num)
              apply cell (63/200) (269/800) (7/8) (2360711/1000000) (62183/500000) (18097/25000) (le_of_not_ge b3) b14 b13 (by norm_num) hcap <;> norm_num
            ·
              have hcap := cap (269/800) (143/400) (3/4) (203871/250000) (1173097/500000) (le_of_not_ge b14) b12 (le_of_not_ge b6) (by norm_num) (by norm_num) (by norm_num)
              apply cell (269/800) (143/400) (7/8) (1173097/500000) (133577/1000000) (737779/1000000) (le_of_not_ge b14) b12 b13 (by norm_num) hcap <;> norm_num
          ·
            by_cases b15 : j≤(269/800)
            ·
              have hcap := cap (63/200) (269/800) (7/8) (554157/1000000) (2241663/1000000) (le_of_not_ge b3) b15 (le_of_not_ge b13) (by norm_num) (by norm_num) (by norm_num)
              apply cell (63/200) (269/800) 1 (2241663/1000000) (13097/100000) (73383/100000) (le_of_not_ge b3) b15 yu (by norm_num) hcap <;> norm_num
            ·
              by_cases b16 : y≤(15/16)
              ·
                have hcap := cap (269/800) (143/400) (7/8) (536673/1000000) (223467/100000) (le_of_not_ge b15) b12 (le_of_not_ge b13) (by norm_num) (by norm_num) (by norm_num)
                apply cell (269/800) (143/400) (15/16) (223467/100000) (140243/1000000) (747933/1000000) (le_of_not_ge b15) b12 b16 (by norm_num) hcap <;> norm_num
              ·
                by_cases b17 : j≤(111/320)
                ·
                  have hcap := cap (269/800) (111/320) (15/16) (777/2000) (2175401/1000000) (le_of_not_ge b15) b17 (le_of_not_ge b16) (by norm_num) (by norm_num) (by norm_num)
                  apply cell (269/800) (111/320) 1 (2175401/1000000) (2251/15625) (75379/100000) (le_of_not_ge b15) b17 yu (by norm_num) hcap <;> norm_num
                ·
                  have hcap := cap (111/320) (143/400) (15/16) (3851/10000) (2174041/1000000) (le_of_not_ge b17) b12 (le_of_not_ge b16) (by norm_num) (by norm_num) (by norm_num)
                  apply cell (111/320) (143/400) 1 (2174041/1000000) (148709/1000000) (380473/500000) (le_of_not_ge b17) b12 yu (by norm_num) hcap <;> norm_num
        ·
          by_cases b18 : y≤(7/8)
          ·
            by_cases b19 : j≤(303/800)
            ·
              by_cases b20 : y≤(13/16)
              ·
                have hcap := cap (143/400) (303/800) (3/4) (391753/500000) (2333403/1000000) (le_of_not_ge b12) b19 (le_of_not_ge b6) (by norm_num) (by norm_num) (by norm_num)
                apply cell (143/400) (303/800) (13/16) (2333403/1000000) (142797/1000000) (150369/200000) (le_of_not_ge b12) b19 b20 (by norm_num) hcap <;> norm_num
              ·
                by_cases b21 : j≤(589/1600)
                ·
                  have hcap := cap (143/400) (589/1600) (13/16) (644139/1000000) (284707/125000) (le_of_not_ge b12) b21 (le_of_not_ge b20) (by norm_num) (by norm_num) (by norm_num)
                  apply cell (143/400) (589/1600) (7/8) (284707/125000) (36573/250000) (378609/500000) (le_of_not_ge b12) b21 b18 (by norm_num) hcap <;> norm_num
                ·
                  have hcap := cap (589/1600) (303/800) (13/16) (633557/1000000) (2273423/1000000) (le_of_not_ge b21) b19 (le_of_not_ge b20) (by norm_num) (by norm_num) (by norm_num)
                  apply cell (589/1600) (303/800) (7/8) (2273423/1000000) (3773/25000) (764367/1000000) (le_of_not_ge b21) b19 b18 (by norm_num) hcap <;> norm_num
            ·
              by_cases b22 : y≤(13/16)
              ·
                by_cases b23 : j≤(623/1600)
                ·
                  have hcap := cap (303/800) (623/1600) (3/4) (747331/1000000) (2318933/1000000) (le_of_not_ge b19) b23 (le_of_not_ge b6) (by norm_num) (by norm_num) (by norm_num)
                  apply cell (303/800) (623/1600) (13/16) (2318933/1000000) (152229/1000000) (191599/250000) (le_of_not_ge b19) b23 b22 (by norm_num) hcap <;> norm_num
                ·
                  have hcap := cap (623/1600) (2/5) (3/4) (734511/1000000) (462761/200000) (le_of_not_ge b23) ju (le_of_not_ge b6) (by norm_num) (by norm_num) (by norm_num)
                  exact False.elim (by linarith only [hcap,(le_of_not_ge b23),hu])
              ·
                by_cases b24 : j≤(623/1600)
                ·
                  have hcap := cap (303/800) (623/1600) (13/16) (623569/1000000) (567357/250000) (le_of_not_ge b19) b24 (le_of_not_ge b22) (by norm_num) (by norm_num) (by norm_num)
                  exact False.elim (by linarith only [hcap,(le_of_not_ge b19),hu])
                ·
                  have hcap := cap (623/1600) (2/5) (13/16) (307063/500000) (2265651/1000000) (le_of_not_ge b24) ju (le_of_not_ge b22) (by norm_num) (by norm_num) (by norm_num)
                  exact False.elim (by linarith only [hcap,(le_of_not_ge b24),hu])
          ·
            by_cases b25 : j≤(303/800)
            ·
              by_cases b26 : y≤(15/16)
              ·
                by_cases b27 : j≤(589/1600)
                ·
                  have hcap := cap (143/400) (589/1600) (7/8) (513021/1000000) (2225209/1000000) (le_of_not_ge b12) b27 (le_of_not_ge b18) (by norm_num) (by norm_num) (by norm_num)
                  apply cell (143/400) (589/1600) (15/16) (2225209/1000000) (7487/50000) (38127/50000) (le_of_not_ge b12) b27 b26 (by norm_num) hcap <;> norm_num
                ·
                  by_cases b28 : y≤(29/32)
                  ·
                    have hcap := cap (589/1600) (303/800) (7/8) (506223/1000000) (222249/100000) (le_of_not_ge b27) b25 (le_of_not_ge b18) (by norm_num) (by norm_num) (by norm_num)
                    apply cell (589/1600) (303/800) (29/32) (222249/100000) (154379/1000000) (96217/125000) (le_of_not_ge b27) b25 b28 (by norm_num) hcap <;> norm_num
                  ·
                    have hcap := cap (589/1600) (303/800) (29/32) (110639/250000) (2197023/1000000) (le_of_not_ge b27) b25 (le_of_not_ge b28) (by norm_num) (by norm_num) (by norm_num)
                    exact False.elim (by linarith only [hcap,(le_of_not_ge b27),hu])
              ·
                by_cases b29 : j≤(589/1600)
                ·
                  by_cases b30 : y≤(31/32)
                  ·
                    have hcap := cap (143/400) (589/1600) (15/16) (190951/500000) (2172761/1000000) (le_of_not_ge b12) b29 (le_of_not_ge b26) (by norm_num) (by norm_num) (by norm_num)
                    apply cell (143/400) (589/1600) (31/32) (2172761/1000000) (30671/200000) (48009/62500) (le_of_not_ge b12) b29 b30 (by norm_num) hcap <;> norm_num
                  ·
                    exact False.elim (empty (589/1600) (31/32) b29 (le_of_not_ge b30) (by norm_num) (by norm_num) (by norm_num))
                ·
                  have hcap := cap (589/1600) (303/800) (15/16) (47361/125000) (542889/250000) (le_of_not_ge b29) b25 (le_of_not_ge b26) (by norm_num) (by norm_num) (by norm_num)
                  exact False.elim (by linarith only [hcap,(le_of_not_ge b29),hu])
            ·
              have hcap := cap (303/800) (2/5) (7/8) (507591/1000000) (2223037/1000000) (le_of_not_ge b25) ju (le_of_not_ge b18) (by norm_num) (by norm_num) (by norm_num)
              exact False.elim (by linarith only [hcap,(le_of_not_ge b25),hu])

end Borcea
