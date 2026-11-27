import Borcea.EndpointInnerSignedHighCell

namespace Borcea.InnerSignedAnnulus.High
open BorceaVariance MeasureTheory Set InnerRatioGrid FiniteCells

theorem integral_sound {m : ℕ} (hm : 0<m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)}
    {a : ℝ} (v : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (b : Row) {S L K : ℚ} {N : ℕ} {r Y : ℝ}
    (ha : b.radius.Contains a) (ha1 : (b.radius.hi:ℝ)<1)
    (hr : b.ratio.Contains r) (hy : b.mass.Contains Y) (hv : Good b S L K N)
    (hS : (S:ℝ)≤secondMoment (reciprocalFamily a ζ))
    (hYe : Y=a^2*((m:ℝ)*secondMoment (reciprocalFamily a ζ)))
    (hR : (mean (reciprocalFamily a ζ)).re=r*a*secondMoment (reciprocalFamily a ζ))
    (hlog : Real.log ‖originProduct (reciprocalFamily a ζ) a 1‖≤-(L:ℝ)) :
    a^2*(∫t in (0:ℝ)..1,t*directMajorant (reciprocalFamily a ζ) a t)<(K:ℝ) := by
  obtain ⟨hn,hY0,hr0,hs,_,budget⟩ := hv
  let q := reciprocalFamily a ζ
  let P (j : ℕ) : ℝ := node N j
  let B (j : ℕ) : ℝ := (b.mass.hi:ℝ)*(cell b S L (node N j) (node N (j+1)):ℝ)
  have hnR : 0<(N:ℝ) := by exact_mod_cast hn
  have hYP : 0<Y := (Rat.cast_pos.mpr hY0).trans_le hy.1
  have hnode j : P j=(j:ℝ)/(N:ℝ) := by simp [P,node]
  have h₀ j : 0≤P j := by rw [hnode];positivity
  have hinc j : P j≤P (j+1) := by simp only [hnode,Nat.cast_add,Nat.cast_one];gcongr;linarith
  have H := middle_direct_quadrature (fun t : ℝ=>a^2*directMajorant q a t) (by unfold directMajorant;fun_prop)
    P B (L:=N) (by simp [hnode]) (by simp [hnode,hnR.ne']) (fun j _=>h₀ j) (fun j _=>hinc j) (by
      intro j hj t ht
      have hh : P (j+1)≤1 := by rw [hnode];exact (div_le_one hnR).mpr (by exact_mod_cast (show j+1≤N by omega))
      have hh' := cell_sound hm v ζ hζ b S L (node N j) (node N (j+1)) ha ha1 hr hy
        (Rat.cast_pos.mpr hY0) (Rat.cast_pos.mpr hr0) (Rat.cast_pos.mpr hs) hS hYe hR hlog (h₀ j) ht hh
      have hn₀ : 0≤a^2*directMajorant q a t := by
        apply mul_nonneg (sq_nonneg _)
        unfold directMajorant
        exact Finset.sum_nonneg fun _ _=>mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _=>norm_nonneg _)
      exact hh'.trans (mul_le_mul_of_nonneg_right hy.2 (nonneg_of_mul_nonneg_right (hn₀.trans hh') hYP)))
  have he : (∫t in (0:ℝ)..1,t*(a^2*directMajorant q a t))=a^2*(∫t in (0:ℝ)..1,t*directMajorant q a t) := by
    rw [←intervalIntegral.integral_const_mul];apply intervalIntegral.integral_congr;intro t _;ring
  rw [he] at H
  have hsum : (∑j∈Finset.range N,(P (j+1)^2-P j^2)/2*B j)≤(amount b S L N:ℝ)/1000000 := by
    simp only [amount,Nat.cast_sum,Finset.sum_div]
    apply Finset.sum_le_sum
    intro j _
    apply (le_div_iff₀ (by norm_num)).mpr
    let u := 1000000*((node N (j+1))^2-(node N j)^2)/2*b.mass.hi*
      cell b S L (node N j) (node N (j+1))
    have h := (Rat.cast_le (K:=ℝ)).mpr (Nat.le_ceil u)
    dsimp only [u] at h
    dsimp only [P,B,weighted]
    push_cast at h ⊢
    nlinarith only [h]
  have hz := (Rat.cast_lt (K:=ℝ)).mpr budget
  push_cast at hz
  exact (H.trans hsum).trans_lt hz

end Borcea.InnerSignedAnnulus.High
