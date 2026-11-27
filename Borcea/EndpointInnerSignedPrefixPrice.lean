import Borcea.EndpointInnerSignedHighIntegral
import Borcea.EndpointBridgeRadialTraceProbe

namespace Borcea.InnerSignedAnnulus
open BorceaVariance MeasureTheory Set FiniteCells InnerRatioGrid High CompactFock

def prefixAmount (b : Row) (S L : ℚ) (N J : ℕ) : ℕ :=
  ∑j∈Finset.range J,weighted b S L N j

theorem prefix_price {m : ℕ} (hm : 0<m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)}
    {a : ℝ} (v : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (b : Row) {S L : ℚ} {N J : ℕ} {r Y : ℝ}
    (hn : 0<N) (hj : J≤N) (hb : b.radius.Contains a) (hA : (b.radius.hi:ℝ)<1)
    (hr : b.ratio.Contains r) (hy : b.mass.Contains Y) (hY0 : 0<(b.mass.lo:ℝ))
    (hr0 : 0<(b.ratio.lo:ℝ)) (hs : 0<(S:ℝ))
    (hS : (S:ℝ)≤secondMoment (reciprocalFamily a ζ))
    (hYe : Y=a^2*((m:ℝ)*secondMoment (reciprocalFamily a ζ)))
    (hR : (mean (reciprocalFamily a ζ)).re=r*a*secondMoment (reciprocalFamily a ζ))
    (hlog : Real.log ‖originProduct (reciprocalFamily a ζ) a 1‖≤-(L:ℝ)) :
    let q := reciprocalFamily a ζ
    let D := ∏j,‖(a:ℂ)-ζ j‖
    1≤signedTerm z a (mean q) (node N J)/D+(prefixAmount b S L N J:ℝ)/1000000 := by
  let q := reciprocalFamily a ζ
  let P (j : ℕ) : ℝ := node N j
  let B (j : ℕ) : ℝ := (b.mass.hi:ℝ)*(cell b S L (node N j) (node N (j+1)):ℝ)
  let F (t : ℝ) := t*(a^2*directMajorant q a t)
  have hF : Continuous F := by unfold F directMajorant;fun_prop
  have hnR : 0<(N:ℝ) := by exact_mod_cast hn
  have hYP := hY0.trans_le hy.1
  have hnode j : P j=(j:ℝ)/(N:ℝ) := by simp [P,node]
  have hn0 j : 0≤P j := by rw [hnode];positivity
  have hinc j : P j≤P (j+1) := by simp only [hnode,Nat.cast_add,Nat.cast_one];gcongr;linarith
  have hstep (j : ℕ) (hj' : j<J) : (∫t in P j..P (j+1),F t)≤(weighted b S L N j:ℝ)/1000000 := by
    have h := intervalIntegral.integral_mono_on (μ:=volume) (hinc j) (hF.intervalIntegrable _ _)
      ((continuous_id.mul_const (B j)).intervalIntegrable _ _) (fun t ht=>by
        have hh : P (j+1)≤1 := by rw [hnode];exact (div_le_one hnR).mpr (by exact_mod_cast (show j+1≤N by omega))
        have h' := cell_sound hm v ζ hζ b S L (node N j) (node N (j+1)) hb hA hr hy hY0 hr0 hs hS hYe hR hlog (hn0 j) ht hh
        have hnn : 0≤a^2*directMajorant q a t := by
          apply mul_nonneg (sq_nonneg _);unfold directMajorant
          exact Finset.sum_nonneg fun _ _=>mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _=>norm_nonneg _)
        exact mul_le_mul_of_nonneg_left (h'.trans (mul_le_mul_of_nonneg_right hy.2
          (nonneg_of_mul_nonneg_right (hnn.trans h') hYP))) ((hn0 j).trans ht.1))
    simp only [intervalIntegral.integral_mul_const,id_eq,integral_id] at h
    apply h.trans ((le_div_iff₀ (by norm_num)).mpr _)
    let u := 1000000*((node N (j+1))^2-(node N j)^2)/2*b.mass.hi*cell b S L (node N j) (node N (j+1))
    have hh := (Rat.cast_le (K:=ℝ)).mpr (Nat.le_ceil u)
    dsimp only [u] at hh
    dsimp only [P,B,weighted]
    push_cast at hh ⊢
    nlinarith only [hh]
  have hq := intervalIntegral.sum_integral_adjacent_intervals (a:=P) (n:=J) (fun j _=>hF.intervalIntegrable (P j) (P (j+1)) (μ:=volume))
  rw [show P 0=0 by simp [hnode]] at hq
  have hsum : (∫t in (0:ℝ)..P J,F t)≤(prefixAmount b S L N J:ℝ)/1000000 := by
    rw [←hq];simp only [prefixAmount,Nat.cast_sum,Finset.sum_div]
    exact Finset.sum_le_sum fun j h=>hstep j (Finset.mem_range.mp h)
  have hp := v.shifted_primitive_signed_exact hm ζ hζ (a*P J)
  dsimp only at hp ⊢
  rw [show a-a*P J=a*(1-P J) by ring, fock_marked_derivative v ζ hζ] at hp
  have hD (t : ℝ) : directMajorant q (a*P J) t=directMajorant q a (P J*t) := by simp only [directMajorant,Complex.ofReal_mul,mul_assoc]
  have H := intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=1)
    (fun t:ℝ=>t*directMajorant q a t) (P J)
  simp only [smul_eq_mul,mul_one,mul_zero,mul_assoc,intervalIntegral.integral_const_mul] at H
  have hed : (a*P J)^2*(∫t in (0:ℝ)..1,t*directMajorant q (a*P J) t)=∫t in (0:ℝ)..P J,F t := by
    simp only [hD,F]
    simp_rw [show ∀t:ℝ,t*(a^2*directMajorant q a t)=a^2*(t*directMajorant q a t) by intro t;ring]
    rw [intervalIntegral.integral_const_mul,←H]
    ring
  change 1≤signedTerm z a (mean q) (P J)/(∏j,‖(a:ℂ)-ζ j‖)+_
  rw [←div_div,hed] at hp
  exact hp.trans (add_le_add le_rfl hsum)

end Borcea.InnerSignedAnnulus
