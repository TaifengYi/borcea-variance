import Borcea.EndpointTenthCells
import Borcea.EndpointSmallMassSound

set_option maxRecDepth 10000
namespace Borcea.TenthCells
open MeasureTheory Set
open SmallMassGrid (negExp posExp negExp_sound posExp_sound)

def Box.Contains (b : Box) (X I : ℝ) : Prop :=
  (b.l:ℝ)≤X ∧ X≤(b.u:ℝ) ∧ (b.il:ℝ)≤I ∧ I≤(b.iu:ℝ)

theorem Tree.locate {X I : ℝ} (tr : Tree) (b : Box) (hb : b.Contains X I)
    (hc : tr.check b = true) : ∃ (b' : Box) (p : Probe), b'.Contains X I ∧ Good b' p := by
  induction tr generalizing b with
  | leaf p => exact ⟨b,p,hb,of_decide_eq_true hc⟩
  | x t a c ha hcInd =>
    obtain ⟨hlo,hup,hil,hiu⟩ := hb
    obtain ⟨ha',hc'⟩ := Bool.and_eq_true_iff.mp hc
    by_cases h : X≤(t:ℝ)
    · exact ha {b with u:=t} ⟨hlo,h,hil,hiu⟩ ha'
    · exact hcInd {b with l:=t} ⟨(le_of_not_ge h),hup,hil,hiu⟩ hc'
  | i t a c ha hcInd =>
    obtain ⟨hlo,hup,hil,hiu⟩ := hb
    obtain ⟨ha',hc'⟩ := Bool.and_eq_true_iff.mp hc
    by_cases h : I≤(t:ℝ)
    · exact ha {b with iu:=t} ⟨hlo,hup,hil,h⟩ ha'
    · exact hcInd {b with il:=t} ⟨hlo,hup,le_of_not_ge h,hiu⟩ hc'

@[simp] private theorem cast_node (j : ℕ) : (node j:ℝ)=(j:ℝ)/256 := by simp [node]

/-- The quadrature with a separately supplied bound for the ordinary-root term. -/
def boundAtFee (b : Box) (p : Probe) (F : ℚ) : ℚ :=
  negExp (b.l*G b p (node p.k) (node p.k)) + F*posExp (argument b p) +
    b.u/(1-p.R)*(∑ j ∈ Finset.range p.k, step b p j)

theorem grid_sound_at_fee {X I : ℝ} {b : Box} {p : Probe} (hb : b.Contains X I)
    (hg : Good b p) {f : ℝ→ℝ} (hf : Continuous f) (hf0 : ∀ t, 0≤f t)
    (he : ∀ t ∈ Icc (0:ℝ) 1, f t ≤ Real.exp (-(X*((p.e:ℝ)*I*t*(1-t)))))
    (hs : ∀ t ∈ Icc (0:ℝ) 1, f t ≤ Real.exp (-(X*((p.d:ℝ)*I*t+((p.c:ℝ)-I)*t^2))))
    {F : ℚ} (hF : 0 ≤ F) (hprice : boundAtFee b p F < 1) :
    ∃ H ∈ Icc (0:ℝ) 1, f H+(F:ℝ)*Real.exp (X*(1-H)^2/2)+
      X/(1-(p.R:ℝ))*(∫ t in (0:ℝ)..H, t*f t) < 1 := by
  obtain ⟨hXl,hXu,hIl,hIu⟩ := hb
  obtain ⟨hL,hIlQ,hR,hR1,_,_,hcQ,heQ,_,_,_,hK,hP,hB⟩ := hg
  have hl : 0≤(b.l:ℝ) := by exact_mod_cast hL
  have hi : 0≤(b.il:ℝ) := by exact_mod_cast hIlQ
  have hI0 := hi.trans hIl
  have hE : 0≤(p.e:ℝ) := by exact_mod_cast heQ
  have hC : 0≤(p.c:ℝ) := by exact_mod_cast hcQ
  have hup := (hl.trans hXl).trans hXu
  have hden : 0≤1-(p.R:ℝ) := by
    have hh : (p.R:ℝ)≤1/10 := by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hR1
    linarith
  have hfee : 0≤(F:ℝ) := Rat.cast_nonneg.mpr hF
  have pt (x y : ℚ) (t : ℝ) (hx : 0≤(x:ℝ)) (hxt : (x:ℝ)≤t)
      (hty : t≤(y:ℝ)) (hy : (y:ℝ)≤1) : f t≤(negExp (b.l*G b p x y):ℝ) := by
    have ht := hx.trans hxt
    have hlow := mul_le_mul hIl hxt hx hI0
    have hhigh := mul_le_mul hIu hty ht (hI0.trans hIu)
    have hch : (p.e:ℝ)*b.il*x*(1-y)≤(p.e:ℝ)*I*t*(1-t) := by
      nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul hlow (sub_le_sub_left hty 1)
        (sub_nonneg.mpr hy) (mul_nonneg hI0 ht)) hE]
    have hsg0 : min ((b.il:ℝ)*x*(p.d-y)) ((b.iu:ℝ)*y*(p.d-y))≤I*t*((p.d:ℝ)-y) := by
      by_cases hh : 0≤(p.d:ℝ)-y
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hlow hh)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hhigh (le_of_not_ge hh))
    have hsg : (p.c:ℝ)*x^2+min ((b.il:ℝ)*x*(p.d-y)) ((b.iu:ℝ)*y*(p.d-y))≤
        (p.d:ℝ)*I*t+((p.c:ℝ)-I)*t^2 := by
      nlinarith only [hsg0,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxt 2) hC,
        mul_le_mul_of_nonneg_left (sub_le_sub_left hty (p.d:ℝ)) (mul_nonneg hI0 ht)]
    have hG0 : 0≤(G b p x y:ℝ) := by
      simp only [G,Rat.cast_max,Rat.cast_mul,Rat.cast_sub,Rat.cast_one]
      exact (mul_nonneg (mul_nonneg (mul_nonneg hE hi) hx) (sub_nonneg.mpr hy)).trans (le_max_left _ _)
    have hle : (G b p x y:ℝ)≤max ((p.e:ℝ)*I*t*(1-t)) ((p.d:ℝ)*I*t+((p.c:ℝ)-I)*t^2) := by
      simp only [G,Rat.cast_max,Rat.cast_min,Rat.cast_add,Rat.cast_sub,Rat.cast_one,Rat.cast_pow,Rat.cast_mul]
      exact max_le_max hch hsg
    have hf' : f t ≤ Real.exp (-(X*max ((p.e:ℝ)*I*t*(1-t)) ((p.d:ℝ)*I*t+((p.c:ℝ)-I)*t^2))) := by
      rcases le_total ((p.e:ℝ)*I*t*(1-t)) ((p.d:ℝ)*I*t+((p.c:ℝ)-I)*t^2) with h|h
      · rw [max_eq_right h]; exact hs t ⟨ht,hty.trans hy⟩
      · rw [max_eq_left h]; exact he t ⟨ht,hty.trans hy⟩
    apply hf'.trans ((Real.exp_le_exp.mpr _).trans (negExp_sound _ (mul_nonneg hL (by exact_mod_cast hG0))))
    push_cast
    exact neg_le_neg (mul_le_mul hXl hle hG0 (hl.trans hXl))
  let K := p.k
  let P (j : ℕ) := (node j:ℝ)
  have h0 j : 0 ≤ P j := by simp [P]; positivity
  have hp j : P j ≤ P (j+1) := by simp [P]; push_cast; linarith
  have h1 j (hj : j≤256) : P j ≤ 1 := by
    have : (j:ℝ)≤256 := by exact_mod_cast hj
    simp only [P,cast_node]; linarith
  have endpoint := pt (node K) (node K) (P K) (h0 K) le_rfl le_rfl (h1 _ hK)
  have cellU (j : ℕ) (hj : j<K) (t : ℝ) (ht : t∈Icc (P j) (P (j+1))) :=
    pt (node j) (node (j+1)) t (h0 j) ht.1 ht.2 (h1 _ (by change j<p.k at hj; omega))
  have cF : Continuous (fun t => t*f t) := continuous_id.mul hf
  have S := intervalIntegral.sum_integral_adjacent_intervals (a:=P) (n:=K)
    (fun j _ => cF.intervalIntegrable (P j) (P (j+1)) (μ:=volume))
  have Z : P 0=0 := by norm_num [P]
  rw [Z] at S
  have hsum : (∫ t in (0:ℝ)..P K,t*f t) ≤ ((∑ j ∈ Finset.range K, step b p j : ℚ):ℝ) := by
    rw [← S,Rat.cast_sum]
    apply Finset.sum_le_sum
    intro j hj
    let U := (negExp (b.l*G b p (node j) (node (j+1))):ℝ)
    have H := intervalIntegral.integral_mono_on (μ:=volume) (hp j) (cF.intervalIntegrable _ _)
      ((show Continuous (fun t : ℝ => t*U) by fun_prop).intervalIntegrable _ _)
      (fun t ht => mul_le_mul_of_nonneg_left (cellU j (Finset.mem_range.mp hj) t ht) ((h0 j).trans ht.1))
    rw [intervalIntegral.integral_mul_const,integral_id] at H
    apply H.trans_eq
    dsimp only [P,U,step,node]; push_cast; ring
  have hcost := posExp_sound (argument b p) hP
  have hprobe : X*(1-P K)^2/2 ≤ (argument b p:ℝ) := by
    simp only [argument,Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,Rat.cast_one,Rat.cast_sub,Rat.cast_pow,Rat.cast_ofNat]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hXu (sq_nonneg _)) (by norm_num)
  have hpos : 0 ≤ ∫ t in (0:ℝ)..P K,t*f t :=
    intervalIntegral.integral_nonneg (h0 K) fun t ht => mul_nonneg ht.1 (hf0 t)
  have hR := mul_le_mul (div_le_div_of_nonneg_right hXu (hden)) hsum hpos
    (div_nonneg hup (hden))
  refine ⟨P K,⟨h0 K,h1 K hK⟩,?_⟩
  have hbound : (boundAtFee b p F:ℝ)<1 := by exact_mod_cast hprice
  dsimp only [boundAtFee] at hbound
  push_cast only [Rat.cast_add,Rat.cast_div,Rat.cast_natCast,Rat.cast_mul,Rat.cast_one,Rat.cast_sub,Rat.cast_ofNat] at hbound
  linarith only [endpoint,hR,hbound,mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hprobe).trans hcost) hfee]

theorem grid_sound {X I : ℝ} {b : Box} {p : Probe} (hb : b.Contains X I)
    (hg : Good b p) {f : ℝ→ℝ} (hf : Continuous f) (hf0 : ∀ t, 0≤f t)
    (he : ∀ t ∈ Icc (0:ℝ) 1, f t ≤ Real.exp (-(X*((p.e:ℝ)*I*t*(1-t)))))
    (hs : ∀ t ∈ Icc (0:ℝ) 1, f t ≤ Real.exp (-(X*((p.d:ℝ)*I*t+((p.c:ℝ)-I)*t^2)))) :
    ∃ H ∈ Icc (0:ℝ) 1, f H+(fee b p:ℝ)*Real.exp (X*(1-H)^2/2)+
      X/(1-(p.R:ℝ))*(∫ t in (0:ℝ)..H, t*f t) < 1 := by
  obtain ⟨hL,_,_,_,_,_,_,_,_,_,_,_,_,hB⟩ := show Good b p from hg
  have hu : 0 ≤ b.u := Rat.cast_nonneg.mp ((Rat.cast_nonneg.mpr hL).trans (hb.1.trans hb.2.1))
  apply grid_sound_at_fee hb hg hf hf0 he hs _ hB
  exact mul_nonneg (by norm_num) (le_min (sq_nonneg _) (div_nonneg hu (by norm_num)))


end Borcea.TenthCells




