import Borcea.EndpointInnerDiagonalImaginary
import Borcea.EndpointInnerGapOuterStats

namespace Borcea.InnerLowWindowCell
open BorceaVariance

def diagonalPrice (w : InnerLowWindowCell) : ℚ :=
  (1/17+w.n/w.k)*w.u*((272/100)/(1+w.l+w.l^2/2))

def DiagonalValid (w : InnerLowWindowCell) : Prop :=
  w.GapValid w.diagonalPrice 299 ∧ 3/20≤w.l ∧ w.u≤29/100 ∧
  0≤w.t ∧ w.t≤1 ∧ w.u*w.t≤1 ∧ w.u/100<(1-w.t)*(1-w.u*w.t) ∧ 1≤w.k*w.t^2 ∧
  (w.k^2≤50*w.l*w.n^2 ∨ w.k*(1/100+(101/100)*w.u)≤w.n)
instance (w : InnerLowWindowCell) : Decidable w.DiagonalValid := by unfold DiagonalValid; infer_instance

theorem excludesDiagonal (w : InnerLowWindowCell) (hw : w.DiagonalValid) {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hlo : 1/300≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤1/100)
    (hal : (w.l:ℝ)≤a) (hau : a≤(w.u:ℝ)) : False := by
  let q := reciprocalFamily a ζ
  let W := ∑j,‖q j‖^2
  let M := ∑j,q j
  let μ := mean q
  have hm0 : 0<m := by omega
  have hmR : (299:ℝ)≤m := by exact_mod_cast hm
  have mp : 0<(m:ℝ) := by positivity
  obtain ⟨good,l,u,t,t1,ut,ut',kt,sz⟩ := hw
  have cast_le {x y : ℚ} (a : x≤y) : (x:ℝ)≤(y:ℝ) := Rat.cast_le.mpr a
  have cast_lt {x y : ℚ} (a : x<y) : (x:ℝ)<(y:ℝ) := Rat.cast_lt.mpr a
  have l' := cast_le l
  have u' := cast_le u
  have ut'' := cast_lt ut'
  push_cast at l' u' ut''
  have t0 : 0≤(w.t:ℝ) := by exact_mod_cast t
  have t1' : (w.t:ℝ)≤1 := by exact_mod_cast t1
  have ul : (w.u:ℝ)*(w.t:ℝ)≤1 := by exact_mod_cast ut
  have Kt : 1≤(w.k:ℝ)*(w.t:ℝ)^2 := by exact_mod_cast kt
  have hl : 0<(w.l:ℝ) := by exact_mod_cast good.1
  have hk : 0<(w.k:ℝ) := by exact_mod_cast good.2.1
  have hn : 0≤(w.n:ℝ) := by exact_mod_cast good.2.2.2.2.2.2.1
  have hF := v.compact_slack_floor hm0 ζ hζ (d:=1/100) (c:=w.t) (K:=w.k) t0 t1'
    ((mul_le_mul_of_nonneg_right hau t0).trans ul) hk.le (by
      nlinarith only [ut'',hau,mul_le_mul_of_nonneg_right hau (mul_nonneg (sub_nonneg.mpr t1') t0)]) Kt hhi
  change (m:ℝ)≤(w.k:ℝ)*W at hF
  have H := v.gaussian_reciprocal_moments hm0 ζ hζ
  have hnm : ‖M‖≤(w.n:ℝ)/(w.k:ℝ)*(m:ℝ) := by
    rcases sz with N|N
    · apply window_norm_of_small_mean hm0 v ζ hζ hhi hl hal (div_nonneg hn hk.le)
      rw [div_pow,←mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hk)]
      have H' := cast_le N;push_cast at H';linarith only [H']
    · have N' := cast_le N
      push_cast at N'
      have mh := v.diagonal_imaginary_drift hm (l'.trans hal) (hau.trans u') ζ hζ hhi
      change |μ.im|≤101/100*a at mh
      have msum : M=(m:ℂ)*μ := sum_eq_card_mul_mean hm0 q
      have r0 := H.2.2.1
      change 0≤M.re at r0
      rw [msum] at r0
      simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at r0
      have m0 := (mul_nonneg_iff_of_pos_left mp).mp r0
      have price := Complex.norm_le_abs_re_add_abs_im μ
      rw [abs_of_nonneg m0] at price
      change μ.re≤1/100 at hhi
      have mnorm : ‖μ‖≤(w.n:ℝ)/(w.k:ℝ) := by
        apply (le_div_iff₀ hk).mpr
        nlinarith only [mul_le_mul_of_nonneg_right
          (show ‖μ‖≤1/100+(101/100)*(w.u:ℝ) by linarith only [price,hhi,mh,hau]) hk.le,N']
      rw [msum,norm_mul,Complex.norm_natCast]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right mnorm mp.le
  have ns : ‖M‖≤(w.n:ℝ)*W := hnm.trans ((mul_le_mul_of_nonneg_left hF (div_nonneg hn hk.le)).trans_eq (by field_simp))
  have sw : Real.sqrt W≤(m:ℝ)/17 := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    have Hwm : W≤(m:ℝ) := H.1
    nlinarith only [Hwm,mul_le_mul_of_nonneg_right hmR mp.le]
  have price : (Real.sqrt W+‖M‖)/((m:ℝ)+1)≤1/17+(w.n:ℝ)/(w.k:ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [sw,hnm,div_nonneg hn hk.le]
  apply w.excludesGap good hm hm v ζ hζ hlo hhi hal hau hF ns
  have el := Real.quadratic_le_exp_of_nonneg hl.le
  have lo : 1+(w.l:ℝ)+(w.l:ℝ)^2/2≤Real.exp a := by
    apply (show _ ≤ Real.exp (w.l:ℝ) by linarith only [el]).trans (Real.exp_le_exp.mpr hal)
  have ex : Real.exp (1-a)≤(272/100)/(1+(w.l:ℝ)+(w.l:ℝ)^2/2) := by
    rw [Real.exp_sub]
    exact div_le_div₀ (by norm_num) (by linarith only [Real.exp_one_lt_d9]) (by positivity) lo
  have ab := mul_le_mul hau ex (Real.exp_pos _).le (v.radius_pos.le.trans hau)
  have total := mul_le_mul price ab (mul_nonneg v.radius_pos.le (Real.exp_pos _).le) (by positivity)
  dsimp only [diagonalPrice];push_cast
  change (Real.sqrt W+‖M‖)/((m:ℝ)+1)*(a*Real.exp (1-a))≤_
  exact total.trans_eq (by ring)

end Borcea.InnerLowWindowCell

