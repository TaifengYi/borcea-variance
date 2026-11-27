import Borcea.EndpointGaussianCubicCertificate
import Borcea.EndpointGaussianCubicCell

namespace Borcea.GaussianCubic
open Set MeasureTheory
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def row390 : Row := ⟨(763/1000),(11/50),(2351/500),(3519/1000),(97/500),(633/1000)⟩

theorem receipt390 : check row390 14 ⟨0,1⟩=true := by decide +kernel

theorem mass390 (L c : ℂ) (gr : (763/1000)≤L.re) (cr : (11/50)≤c.re) (cn : ‖c‖≤1) :
    (17/20:ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  apply positive_gaussian_cubic_cell (g:=(763/1000)) (u:=(39/100)) (v:=(1999/2500)) (d:=(867/5000)) (T:=(22001/5000))
      (K:=(2351/500)) (B:=(3519/1000)) (U:=(97/500)) (E:=(633/1000)) L c gr (by norm_num) (by norm_num at *;exact cr) cn
  all_goals try norm_num
  intro t ht
  have H := on_ray _ receipt390 t ht
  norm_num [row390] at H ⊢
  exact H

def row395 : Row := ⟨(157/200),(21/100),(1161/250),(1787/500),(221/1000),(16/25)⟩

theorem receipt395 : check row395 14 ⟨0,1⟩=true := by decide +kernel

theorem mass395 (L c : ℂ) (gr : (157/200)≤L.re) (cr : (21/100)≤c.re) (cn : ‖c‖≤1) :
    (17/20:ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  apply positive_gaussian_cubic_cell (g:=(157/200)) (u:=(79/200)) (v:=(8081/10000)) (d:=(1787/10000)) (T:=(5491/1250))
      (K:=(1161/250)) (B:=(1787/500)) (U:=(221/1000)) (E:=(16/25)) L c gr (by norm_num) (by norm_num at *;exact cr) cn
  all_goals try norm_num
  intro t ht
  have H := on_ray _ receipt395 t ht
  norm_num [row395] at H ⊢
  exact H

def row398 : Row := ⟨(797/1000),(51/250),(4621/1000),(3611/1000),(119/500),(129/200)⟩

theorem receipt398 : check row398 14 ⟨0,1⟩=true := by decide +kernel

theorem mass398 (L c : ℂ) (gr : (797/1000)≤L.re) (cr : (51/250)≤c.re) (cn : ‖c‖≤1) :
    (17/20:ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  apply positive_gaussian_cubic_cell (g:=(797/1000)) (u:=(199/500)) (v:=(8131/10000)) (d:=(909/5000)) (T:=(43839/10000))
      (K:=(4621/1000)) (B:=(3611/1000)) (U:=(119/500)) (E:=(129/200)) L c gr (by norm_num) (by norm_num at *;exact cr) cn
  all_goals try norm_num
  intro t ht
  have H := on_ray _ receipt398 t ht
  norm_num [row398] at H ⊢
  exact H

def row400 : Row := ⟨(161/200),(1/5),(4607/1000),(727/200),(259/1000),(321/500)⟩

theorem receipt400 : check row400 14 ⟨0,1⟩=true := by decide +kernel

theorem mass400 (L c : ℂ) (gr : (161/200)≤L.re) (cr : (1/5)≤c.re) (cn : ‖c‖≤1) :
    (17/20:ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  apply positive_gaussian_cubic_cell (g:=(161/200)) (u:=(2/5)) (v:=(1633/2000)) (d:=(23/125)) (T:=(35/8))
      (K:=(4607/1000)) (B:=(727/200)) (U:=(259/1000)) (E:=(321/500)) L c gr (by norm_num) (by norm_num at *;exact cr) cn
  all_goals try norm_num
  intro t ht
  have H := on_ray _ receipt400 t ht
  norm_num [row400] at H ⊢
  exact H

def row405 : Row := ⟨(33/40),(19/100),(4571/1000),(462/125),(289/1000),(651/1000)⟩

theorem receipt405 : check row405 14 ⟨0,1⟩=true := by decide +kernel

theorem mass405 (L c : ℂ) (gr : (33/40)≤L.re) (cr : (19/100)≤c.re) (cn : ‖c‖≤1) :
    (17/20:ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  apply positive_gaussian_cubic_cell (g:=(33/40)) (u:=(81/200)) (v:=(8251/10000)) (d:=(1893/10000)) (T:=(43581/10000))
      (K:=(4571/1000)) (B:=(462/125)) (U:=(289/1000)) (E:=(651/1000)) L c gr (by norm_num) (by norm_num at *;exact cr) cn
  all_goals try norm_num
  intro t ht
  have H := on_ray _ receipt405 t ht
  norm_num [row405] at H ⊢
  exact H

end Borcea.GaussianCubic
