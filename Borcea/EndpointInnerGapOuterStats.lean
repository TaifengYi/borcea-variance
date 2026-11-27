import Borcea.EndpointInnerGapReplay

namespace Borcea
open BorceaVariance

theorem window_norm_of_small_mean {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hhi : (mean (reciprocalFamily a ζ)).re≤1/100) {l n : ℝ}
    (hl : 0<l) (hal : l≤a) (hn : 0≤n) (hb : 1≤50*l*n^2) :
    ‖∑j,reciprocalFamily a ζ j‖≤n*(m:ℝ) := by
  let q := reciprocalFamily a ζ
  let M := ∑j,q j
  have mp : 0<(m:ℝ) := by exact_mod_cast hm
  have H := (v.gaussian_reciprocal_moments hm ζ hζ).2.2.2.2.2.2
  change a*‖M‖^2≤2*(m:ℝ)*M.re at H
  change (∑j,(q j).re)/(m:ℝ)≤1/100 at hhi
  rw [←Complex.re_sum,div_le_iff₀ mp] at hhi
  change M.re≤_ at hhi
  apply (pow_le_pow_iff_left₀ (norm_nonneg M) (mul_nonneg hn mp.le) (by decide : (2:ℕ)≠0)).mp
  apply (mul_le_mul_iff_right₀ hl).mp
  nlinarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg (m:ℝ)),mul_le_mul_of_nonneg_right hal (sq_nonneg ‖M‖),
    H,mul_le_mul_of_nonneg_left hhi mp.le]

namespace InnerLowWindowCell

def outerPrice (w : InnerLowWindowCell) : ℚ :=
  (1/17+w.n/w.k)*w.u*SmallMassGrid.negExp (w.l-1)

def OuterGapValid (w : InnerLowWindowCell) : Prop :=
  w.GapValid w.outerPrice 299 ∧ 1≤w.l ∧ 1≤w.t ∧
  0≤w.t-(w.t+1)/w.l-(1/w.l)^2 ∧ w.u≤w.k*(1-((w.t+1)*w.u-1)/100) ∧
  w.k^2≤50*w.l*w.n^2
instance (w : InnerLowWindowCell) : Decidable w.OuterGapValid := by unfold OuterGapValid; infer_instance

theorem excludesOuterGap (w : InnerLowWindowCell) (hw : w.OuterGapValid) {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hlo : 1/300≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤1/100)
    (hal : (w.l:ℝ)≤a) (hau : a≤(w.u:ℝ)) : False := by
  let q := reciprocalFamily a ζ
  let W := ∑j,‖q j‖^2
  let M := ∑j,q j
  have hm0 : 0<m := by omega
  have hmR : (299:ℝ)≤m := by exact_mod_cast hm
  have mp : 0<(m:ℝ) := by positivity
  obtain ⟨hgood,hr,ht,shape,K,N⟩ := hw
  have cast_le {x y : ℚ} (a : x≤y) : (x:ℝ)≤(y:ℝ) := Rat.cast_le.mpr a
  have hl : 0<(w.l:ℝ) := by exact_mod_cast hgood.1
  have hk : 0<(w.k:ℝ) := by exact_mod_cast hgood.2.1
  have hn : 0≤(w.n:ℝ) := by exact_mod_cast hgood.2.2.2.2.2.2.1
  have hs : 1≤(1/(w.l:ℝ))*a := by rw [one_div,←div_eq_inv_mul]; exact (one_le_div hl).mpr hal
  have shape' := cast_le shape
  push_cast at shape'
  have hshape : 0≤(w.t:ℝ)-((w.t:ℝ)+1)*(1/(w.l:ℝ))-(1/(w.l:ℝ))^2 := by linarith only [shape',show ((w.t:ℝ)+1)*(1/(w.l:ℝ))=((w.t:ℝ)+1)/(w.l:ℝ) by ring]
  have H := v.inner_annulus_linear_floor hm0 ζ hζ (by exact_mod_cast ht : 1≤(w.t:ℝ)) (by positivity : 0≤1/(w.l:ℝ)) hs hshape
  change (m:ℝ)≤a*W+(((w.t:ℝ)+1)*a-1)*(∑j,(q j).re) at H
  rw [←Complex.re_sum] at H
  change (m:ℝ)≤a*W+(((w.t:ℝ)+1)*a-1)*M.re at H
  have hW0 : 0≤W := Finset.sum_nonneg fun j _=>sq_nonneg _
  have Hm := v.gaussian_reciprocal_moments hm0 ζ hζ
  have Hrn : 0≤M.re := Hm.2.2.1
  have hmu := hhi
  change (∑j,(q j).re)/(m:ℝ)≤1/100 at hmu
  rw [←Complex.re_sum,div_le_iff₀ mp] at hmu
  change M.re≤_ at hmu
  have ht' : 1≤(w.t:ℝ) := by exact_mod_cast ht
  have hr' : 1≤(w.l:ℝ) := by exact_mod_cast hr
  have hu' : 1≤(w.u:ℝ) := hr'.trans (hal.trans hau)
  have ub : 0≤((w.t:ℝ)+1)*(w.u:ℝ)-1 := by nlinarith only [mul_le_mul ht' hu' (by norm_num : (0:ℝ)≤1) (by linarith only [ht'] : 0≤(w.t:ℝ)),hu']
  have P : (m:ℝ)≤(w.u:ℝ)*W+(((w.t:ℝ)+1)*(w.u:ℝ)-1)*((m:ℝ)/100) := by
    nlinarith only [H,mul_le_mul_of_nonneg_right hau hW0,mul_le_mul_of_nonneg_right hau
      (mul_nonneg (show 0≤(w.t:ℝ)+1 by linarith only [ht']) Hrn),mul_le_mul_of_nonneg_left hmu ub]
  have K' := cast_le K
  push_cast at K'
  have hF : (m:ℝ)≤(w.k:ℝ)*W := by
    apply (mul_le_mul_iff_right₀ (show 0<(w.u:ℝ) by linarith only [hu'])).mp
    nlinarith only [mul_le_mul_of_nonneg_left P hk.le,mul_le_mul_of_nonneg_right K' mp.le]
  have hnm := window_norm_of_small_mean hm0 v ζ hζ hhi hl hal (div_nonneg hn hk.le) (n:= (w.n:ℝ)/(w.k:ℝ)) (by
    rw [div_pow,←mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hk)]
    have H' := cast_le N; push_cast at H'; linarith only [H'])
  change ‖M‖≤(w.n:ℝ)/(w.k:ℝ)*(m:ℝ) at hnm
  have ns : ‖M‖≤(w.n:ℝ)*W := hnm.trans ((mul_le_mul_of_nonneg_left hF (div_nonneg hn hk.le)).trans_eq (by field_simp))
  have sw : Real.sqrt W≤(m:ℝ)/17 := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    have Hwm : W≤(m:ℝ) := Hm.1
    nlinarith only [Hwm,mul_le_mul_of_nonneg_right hmR mp.le]
  have price : (Real.sqrt W+‖M‖)/((m:ℝ)+1) ≤ 1/17+(w.n:ℝ)/(w.k:ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [sw,hnm,div_nonneg hn hk.le]
  apply w.excludesGap hgood hm hm v ζ hζ hlo hhi hal hau hF ns
  have E := SmallMassGrid.negExp_sound (w.l-1) (sub_nonneg.mpr hr)
  push_cast at E
  have Ea := (Real.exp_le_exp.mpr (by linarith only [hal] : 1-a≤ -((w.l:ℝ)-1))).trans E
  have ab := mul_le_mul hau Ea (Real.exp_pos _).le (by linarith only [hu'] : 0≤(w.u:ℝ))
  have total := mul_le_mul price ab (mul_nonneg v.radius_pos.le (Real.exp_pos _).le) (by positivity)
  dsimp only [outerPrice];push_cast
  change (Real.sqrt W+‖M‖)/((m:ℝ)+1)*(a*Real.exp (1-a))≤_
  exact total.trans_eq (by ring)

end InnerLowWindowCell
end Borcea

