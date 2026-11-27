import Borcea.EndpointOuterPositiveData
import Borcea.EndpointOuterTwoFloor
import Borcea.EndpointBridgeLowDrift300

namespace Borcea.OuterPositive
open BorceaVariance FiniteCells

structure Stats (a W r j m N : ℝ) : Prop where
  a2 : 2≤a
  a6 : a≤6
  m0 : 299≤m
  m1 : m≤5000
  wp : 0<W
  wm : W≤m
  rp : 0≤r
  jp : 0≤j
  jm : j≤23/100
  driftLo : m≤300*r*W
  driftHi : 100*r*W≤m
  imag : a*j≤2*(1+a)*r
  moment : a*N^2≤2*m*(r*W)
  floor2 : m≤W*(a+(5/2*a-1)*r)
  floor3 : 3≤a → m≤W*(a+(2*a-1)*r-outerAngularCoefficient a*j)

theorem region_stats {a W r j m N : ℝ} (s : Stats a W r j m N)
    {b : Region} (hb : InBox b a W r j) (ba : 2≤b.a.lo) (bw : 0<b.w.lo)
    (br : 0≤b.r.lo) (bj : 0≤b.j.lo) :
    (massLo b:ℝ)≤m ∧ m≤(massHi b:ℝ) ∧ j≤(angleHi b:ℝ) := by
  obtain ⟨⟨al,au⟩,⟨wl,wu⟩,⟨rl,ru⟩,⟨jl,ju⟩⟩ := hb
  have al0 : 2≤(b.a.lo:ℝ) := by exact_mod_cast ba
  have w0 : 0<(b.w.lo:ℝ) := by exact_mod_cast bw
  have r0 : 0≤(b.r.lo:ℝ) := by exact_mod_cast br
  have j0 : 0≤(b.j.lo:ℝ) := by exact_mod_cast bj
  have lo : (massLo b:ℝ)≤m := by
    dsimp [massLo];push_cast
    exact max_le s.m0 (max_le (wl.trans s.wm) (by nlinarith only [s.driftHi,mul_le_mul wl rl r0 s.wp.le]))
  have k0 : 0≤(anglePrice b:ℝ) := by
    dsimp [anglePrice];split_ifs <;> push_cast <;> linarith only [al0]
  have β0 : 0≤(markSlope b:ℝ) := by
    dsimp [markSlope];split_ifs <;> push_cast <;> linarith only [s.a2,au]
  have floor : m ≤ W*((b.a.hi:ℝ)+(markSlope b:ℝ)*r-(anglePrice b:ℝ)*j) := by
    by_cases h : b.a.lo<3
    · have cmp : (5/2)*a-1≤5/2*(b.a.hi:ℝ)-1 := by linarith only [au]
      simp only [markSlope,anglePrice,h,ite_true,Rat.cast_zero,zero_mul,sub_zero]
      push_cast
      exact s.floor2.trans (mul_le_mul_of_nonneg_left (add_le_add au (mul_le_mul_of_nonneg_right cmp s.rp)) s.wp.le)
    · have h3 : 3≤a := (show (3:ℝ)≤(b.a.lo:ℝ) by exact_mod_cast le_of_not_gt h).trans al
      have cmp : 2*a-1≤2*(b.a.hi:ℝ)-1 := by linarith only [au]
      have k : (anglePrice b:ℝ)≤outerAngularCoefficient a := by
        simp only [anglePrice,h,ite_false]
        unfold outerAngularCoefficient
        by_cases low : b.a.lo<4
        · simp only [low,ite_true]; split_ifs <;> push_cast <;> linarith only [al,h3]
        · have hk : 4≤(b.a.lo:ℝ) := by exact_mod_cast le_of_not_gt low
          simp only [low,ite_false,if_pos (hk.trans al)];push_cast;linarith only [al]
      apply (s.floor3 h3).trans (mul_le_mul_of_nonneg_left _ s.wp.le)
      simp only [markSlope,h,ite_false];push_cast
      linarith only [au,mul_le_mul_of_nonneg_right cmp s.rp,mul_le_mul_of_nonneg_right k s.jp]
  have upper : m≤(b.w.hi:ℝ)*((b.a.hi:ℝ)+(markSlope b:ℝ)*(b.r.hi:ℝ)-(anglePrice b:ℝ)*(b.j.lo:ℝ)) := by
    have f : 0≤(b.a.hi:ℝ)+(markSlope b:ℝ)*r-(anglePrice b:ℝ)*j :=
      nonneg_of_mul_nonneg_right (show 0≤W*(_ + _ - _) by linarith only [s.m0,floor]) s.wp
    have q := sub_le_sub (add_le_add_left (mul_le_mul_of_nonneg_left ru β0) (b.a.hi:ℝ))
      (mul_le_mul_of_nonneg_left jl k0)
    exact floor.trans (mul_le_mul wu (by linarith only [q]) f (s.wp.le.trans wu))
  have hi : m≤(massHi b:ℝ) := by
    simp only [massHi,Rat.cast_min,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_add,Rat.cast_sub]
    exact le_min s.m1 (le_min (by nlinarith only [s.driftLo,mul_le_mul wu ru s.rp (s.wp.le.trans wu)]) upper)
  have ang : j≤((2+2/(b.a.lo:ℝ))*(b.r.hi:ℝ)) := by
    have aa : 0<(b.a.lo:ℝ) := by linarith only [al0]
    have H : j≤(2+2/a)*r := by
      apply (mul_le_mul_iff_right₀ (show 0<a by linarith only [s.a2])).mp
      calc
        a*j ≤ 2*(1+a)*r := s.imag
        _ = a*((2+2/a)*r) := by field_simp [show a≠0 by linarith only [s.a2]];ring
    exact H.trans (mul_le_mul (add_le_add_right (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) aa al) 2) ru s.rp (by positivity))
  have ang' : j≤((if anglePrice b=0 then (1:ℚ) else
      (b.a.hi+markSlope b*b.r.hi-massLo b/b.w.hi)/anglePrice b):ℝ) := by
    split_ifs with hz
    · norm_num;linarith only [s.jm]
    · have kp : 0<(anglePrice b:ℝ) := k0.lt_of_ne' (by exact_mod_cast hz)
      push_cast
      rw [le_div_iff₀ kp]
      have ww : 0<(b.w.hi:ℝ) := s.wp.trans_le wu
      have f0 : 0≤(b.a.hi:ℝ)+(markSlope b:ℝ)*r-(anglePrice b:ℝ)*j :=
        nonneg_of_mul_nonneg_right (by linarith only [s.m0,floor]) s.wp
      have H : (massLo b:ℝ)/(b.w.hi:ℝ)≤(b.a.hi:ℝ)+(markSlope b:ℝ)*r-(anglePrice b:ℝ)*j :=
        (div_le_iff₀ ww).mpr (by nlinarith only [lo,floor,mul_le_mul_of_nonneg_right wu f0])
      linarith only [H,mul_le_mul_of_nonneg_left ru β0]
  exact ⟨lo,hi,by simp only [angleHi,Rat.cast_min,Rat.cast_mul,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat];exact le_min ju (le_min ang (by split_ifs at * <;> push_cast at * <;> exact ang'))⟩

end Borcea.OuterPositive
