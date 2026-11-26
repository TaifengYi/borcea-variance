import Borcea.ConditionalVariance
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Quadratic upper envelopes for the q-moment of nonnegative coordinates. -/

namespace Borcea

private noncomputable def taylorWeight (q l x s : ℝ) :=
  (1-s)*q*(q-1)*(l+s*(x-l))^(q-2)

private theorem continuous_taylorWeight {q : ℝ} (hq : 2 < q) (l x : ℝ) :
    Continuous (taylorWeight q l x) := by
  have hc : Continuous (fun s : ℝ => (l+s*(x-l))^(q-2)) :=
    (Real.continuous_rpow_const (by linarith : 0 ≤ q-2)).comp (by fun_prop)
  unfold taylorWeight
  exact Continuous.mul (by fun_prop) hc

private theorem rpow_second_order {q : ℝ} (hq : 2 < q) (l x : ℝ) :
    x^q = l^q + q*l^(q-1)*(x-l) +
      (x-l)^2 * (∫ s : ℝ in 0..1, taylorWeight q l x s) := by
  let A (s : ℝ) := l+s*(x-l)
  let f (s : ℝ) := (A s)^q + (1-s)*(q*(x-l))*(A s)^(q-1)
  have hd (s : ℝ) : HasDerivAt f ((x-l)^2*taylorWeight q l x s) s := by
    have hA : HasDerivAt A (x-l) s := by
      simpa [A] using (((hasDerivAt_id s).mul_const (x-l)).const_add l)
    have hB : HasDerivAt (fun t : ℝ => 1-t) (-1) s := by
      simpa [Pi.sub_def] using (hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id s)
    have hh := (hA.rpow_const (Or.inr (by linarith : 1 ≤ q))).add
      ((hB.mul_const (q*(x-l))).mul (hA.rpow_const (Or.inr (by linarith : 1 ≤ q-1))))
    convert! hh using 1
    simp [taylorWeight,A,show q-1-1=q-2 by ring]
    ring
  have hc : Continuous (fun s : ℝ => (x-l)^2*taylorWeight q l x s) :=
    continuous_const.mul (continuous_taylorWeight hq l x)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun s _ => hd s) (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at h
  simp only [f,A,one_mul,add_sub_cancel,sub_self,zero_mul,add_zero,sub_zero] at h
  linarith

/-- A quadratic tangent at `l`, exact at `h`, majorizes `x^q` for every
nonnegative `x≤h`. This is the Hermite interpolation inequality in the
form needed for the real extremal pattern. -/
theorem conditional_rpow_quadratic {q l h : ℝ} (hq : 2 < q) (hl : 0 ≤ l) :
    ∃ A B C : ℝ, (∀ x : ℝ, 0 ≤ x → x ≤ h → x^q ≤ A*x^2+B*x+C) ∧
      l^q = A*l^2+B*l+C ∧ h^q = A*h^2+B*h+C := by
  let K := ∫ s : ℝ in 0..1, taylorWeight q l h s
  refine ⟨K, q*l^(q-1) - 2*K*l, l^q-q*l^(q-1)*l+K*l^2, ?_, ?_, ?_⟩
  · intro x hx hxh
    have hle : (∫ s : ℝ in 0..1, taylorWeight q l x s) ≤ K := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        ((continuous_taylorWeight hq l x).intervalIntegrable _ _)
        ((continuous_taylorWeight hq l h).intervalIntegrable _ _)
      intro s hs
      apply mul_le_mul_of_nonneg_left
      · apply Real.rpow_le_rpow _ _ (by linarith)
        · nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) hl, mul_nonneg hs.1 hx]
        · nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hxh)]
      · exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) (by linarith)) (by linarith)
    have hh := mul_le_mul_of_nonneg_left hle (sq_nonneg (x-l))
    linarith only [rpow_second_order hq l x, hh, show
      l^q + q*l^(q-1)*(x-l) + (x-l)^2*K =
        K*x^2+(q*l^(q-1)-2*K*l)*x+(l^q-q*l^(q-1)*l+K*l^2) by ring]
  · ring
  · calc
      _ = _ := rpow_second_order hq l h
      _ = _ := by dsimp [K]; ring

/-- On a nonnegative finite list, the q-moment at fixed sum and sum of
squares is maximized by one high coordinate and equal remaining coordinates. -/
theorem nonnegative_moment_one_high {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hm : 2 ≤ s.card) (hx : ∀ j ∈ s, 0 ≤ x j) {q : ℝ} (hq : 2 < q) :
    ∃ l h : ℝ, 0 ≤ l ∧ l ≤ h ∧
      (s.card-1:ℝ)*l+h = ∑ j ∈ s, x j ∧
      (s.card-1:ℝ)*l^2+h^2 = ∑ j ∈ s, x j^2 ∧
      (∑ j ∈ s, (x j)^q) ≤ (s.card-1:ℝ)*l^q+h^q := by
  classical
  let m := (s.card : ℝ)
  let S := ∑ j ∈ s, x j
  let E := ∑ j ∈ s, x j^2
  have hm' : (2:ℝ) ≤ m := by dsimp only [m]; exact_mod_cast hm
  have hm0 : m ≠ 0 := by linarith
  have hm1 : 0 < m-1 := by linarith
  have hCS : S^2 ≤ m*E := sq_sum_le_card_mul_sum_sq
  have hSpos : 0 ≤ S := Finset.sum_nonneg hx
  have hES : E ≤ S^2 := by
    calc
      _ ≤ ∑ j ∈ s, x j * S := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hx hj) (hx j hj)
      _ = _ := by rw [← Finset.sum_mul]; change S*S=S^2; ring
  let d := Real.sqrt ((m*E-S^2)/(m-1))
  have hdpos : 0 ≤ d := Real.sqrt_nonneg _
  have hd : d^2*(m-1) = m*E-S^2 :=
    (eq_div_iff hm1.ne').mp (Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hCS) hm1.le))
  have hdS : d ≤ S := by
    by_contra! h
    have hs := mul_pos (sub_pos.mpr h) (by linarith : 0 < d + S)
    have h' := mul_pos hm1 hs
    nlinarith only [hd,h',mul_nonneg (by linarith : 0 ≤ m) (sub_nonneg.mpr hES)]
  let l := (S-d)/m
  let h := (S+(m-1)*d)/m
  have hl : 0 ≤ l := div_nonneg (sub_nonneg.mpr hdS) (by linarith)
  have horder : l ≤ h := by
    apply div_le_div_of_nonneg_right _ (by linarith)
    nlinarith [mul_nonneg hm1.le hdpos]
  have hsum : (m-1)*l+h = S := by dsimp [l,h]; field_simp; ring
  have hquad : (m-1)*l^2+h^2 = E := by
    dsimp [l,h]; field_simp
    linear_combination m*hd
  have hmax (j : ι) (hj : j ∈ s) : x j ≤ h := by
    have hcard : ((s.erase j).card : ℝ) = m-1 := by
      rw [Finset.card_erase_of_mem hj,Nat.cast_sub (by omega),Nat.cast_one]
    have hc : (∑ k ∈ s.erase j, x k)^2 ≤ ((s.erase j).card:ℝ)*(∑ k ∈ s.erase j, x k^2) :=
      sq_sum_le_card_mul_sum_sq
    have hs : (∑ k ∈ s.erase j, x k) = S-x j := by linarith only [s.sum_erase_add x hj]
    have he : (∑ k ∈ s.erase j, x k^2) = E-(x j)^2 := by
      linarith only [s.sum_erase_add (fun k => x k^2) hj]
    rw [hcard,hs,he] at hc
    apply (le_div_iff₀ (by linarith : 0 < m)).mpr
    by_contra! hfail
    have hgap : 0 < (m*x j-S - (m-1)*d) * (m*x j-S + (m-1)*d) :=
      mul_pos (by linarith only [hfail, mul_comm m (x j)])
        (by linarith only [hfail, mul_comm m (x j),mul_nonneg hm1.le hdpos])
    nlinarith only [hgap,mul_nonneg (by linarith : 0 ≤ m) (sub_nonneg.mpr hc),
      congrArg (fun z => (m-1)*z) hd]
  obtain ⟨A,B,C,hup,hleq,hheq⟩ := conditional_rpow_quadratic (h:=h) hq hl
  refine ⟨l,h,hl,horder,hsum,hquad,?_⟩
  calc
    _ ≤ ∑ j ∈ s, (A*(x j)^2+B*x j+C) := Finset.sum_le_sum fun j hj => hup _ (hx j hj) (hmax j hj)
    _ = A*E+B*S+m*C := by simp [E,S,m,Finset.sum_add_distrib,Finset.mul_sum,nsmul_eq_mul]
    _ = _ := by rw [← hquad,← hsum,hleq,hheq]; dsimp [m]; ring

end Borcea
