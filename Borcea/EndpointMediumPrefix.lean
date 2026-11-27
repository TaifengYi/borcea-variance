import Borcea.EndpointMediumPanelSound
import Borcea.EndpointCompactDirectCells

namespace Borcea.MediumShape
open BorceaVariance MeasureTheory Set

private theorem node_cast (N i : ℕ) : (node N i:ℝ)=((i:ℝ)/N)^2 := by
  simp [node]

private theorem round_sound (q : ℚ) : (q:ℝ)≤(roundUpper q:ℝ) := by
  have hh := Nat.le_ceil (100000000*q)
  have h : (100000000:ℝ)*(q:ℝ)≤(⌈100000000*q⌉₊:ℝ) := by exact_mod_cast hh
  unfold roundUpper;push_cast;rw [le_div_iff₀ (by norm_num)];linarith only [h]

theorem prefix_integral {m : ℕ} {q : Fin m→ℂ} {a W ρ j : ℝ}
    (h : Ray q a W ρ j) (b : Frame) (hb : b.Encloses a (a^2*W) ρ j)
    (N top : ℕ) (htop : 0<top) (hN : top≤N) :
    let H : ℝ := node N top
    (a*H)^2*(∫t in (0:ℝ)..1,t*directMajorant q (a*H) t) ≤ (integralPrice b N top:ℝ) := by
  intro H
  let x (k : ℕ) : ℝ := node N k
  let U (k : ℕ) : ℝ := roundUpper (deleted b (node N k) (node N (k+1)))
  have Np : (0:ℝ)<N := by exact_mod_cast htop.trans_le hN
  have non (k : ℕ) : 0≤x k := by dsimp only [x];rw [node_cast];positivity
  have ord (k : ℕ) : x k≤x (k+1) := by
    simp only [x,node_cast];apply pow_le_pow_left₀ (by positivity);exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) Np.le
  have lim {k : ℕ} (hk : k≤N) : x k≤1 := by
    rw [show x k=((k:ℝ)/N)^2 by exact node_cast _ _]
    exact (pow_le_pow_left₀ (by positivity : (0:ℝ)≤k/N) ((div_le_one Np).mpr (by exact_mod_cast hk)) 2).trans (by norm_num)
  have hZ : 0≤(b.Z:ℝ) := hb.mass_nonneg.trans (hb.low.trans hb.high)
  have hW : 0≤W := h.mass ▸ Finset.sum_nonneg fun _ _=>sq_nonneg _
  let F (t : ℝ) := t*(a^2*directMajorant q a t)
  have cont : Continuous F := by dsimp [F,directMajorant];fun_prop
  have sums := intervalIntegral.sum_integral_adjacent_intervals (μ:=volume) (a:=x) (n:=top)
    (fun k _=>cont.intervalIntegrable (x k) (x (k+1)))
  have h0 : x 0=0 := by simp [x,node]
  rw [h0] at sums
  have hquad : (∫t in (0:ℝ)..H,F t)≤(integralPrice b N top:ℝ) := by
    change (∫t in (0:ℝ)..x top,F t)≤_
    rw [←sums]
    unfold integralPrice;push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have ks : k<top := Finset.mem_range.mp hk
    have kpos : 0<x (k+1) := by dsimp only [x];rw [node_cast];positivity
    have bnd (t : ℝ) (ht : t∈Icc (x k) (x (k+1))) : a^2*directMajorant q a t≤(b.Z:ℝ)*U k := by
      have hd := (panel_encloses h b hb (node N k) (node N (k+1)) (non k) ht.1 ht.2 kpos (lim (by omega))).2
      have hr := round_sound (deleted b (node N k) (node N (k+1)))
      have u0 : 0≤U k := by dsimp only [U,roundUpper];push_cast;positivity
      have d := hd.trans (mul_le_mul_of_nonneg_left hr hW)
      nlinarith only [mul_le_mul_of_nonneg_left d (sq_nonneg a),mul_le_mul_of_nonneg_right hb.high u0]
    have hi := intervalIntegral.integral_mono_on (μ:=volume) (ord k)
      (cont.intervalIntegrable _ _) ((continuous_id.mul_const ((b.Z:ℝ)*U k)).intervalIntegrable _ _)
      (fun t ht=>mul_le_mul_of_nonneg_left (bnd t ht) ((non k).trans ht.1))
    simp only [intervalIntegral.integral_mul_const,id_eq,integral_id] at hi
    exact hi.trans_eq (by dsimp only [x,U];ring)
  have hs := intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=1)
    (fun t:ℝ=>t*directMajorant q a t) H
  simp only [smul_eq_mul,mul_one,mul_zero,mul_assoc,intervalIntegral.integral_const_mul] at hs
  have hD (t : ℝ) : directMajorant q (a*H) t=directMajorant q a (H*t) := by
    simp only [directMajorant,Complex.ofReal_mul,mul_assoc]
  apply le_trans _ hquad
  apply le_of_eq
  dsimp only [F];simp_rw [show ∀t:ℝ,t*(a^2*directMajorant q a t)=a^2*(t*directMajorant q a t) by intro t;ring]
  rw [intervalIntegral.integral_const_mul,←hs]
  simp only [hD];ring

end Borcea.MediumShape
