import Borcea.EndpointBridgeRadialTraceProbe
import Borcea.EndpointSignedCoreDriftGap

namespace Borcea
open BorceaVariance
open scoped ComplexConjugate

/-- With real reciprocal drift at most half the mark, the ordinary radial
defect controls the entire signed core uniformly in the marked radius. -/
theorem EndpointViolation.affine_mark_core {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {η : ℝ} (hη : 0≤η) (hμ : 2*(mean (reciprocalFamily a ζ)).re-a≤η) :
    let q := reciprocalFamily a ζ
    ‖(a:ℂ)*mean q*jointProduct (fun j=>z (i.succAbove j)) q‖ ≤
      η+1/Real.sqrt ((m:ℝ)+1)+1/(m:ℝ) := by
  let q := reciprocalFamily a ζ
  let μ := mean q
  let D := ∏j,‖(a:ℂ)-ζ j‖
  let M := ∏j,‖z j‖
  let n := (m:ℝ)+1
  let ω := (∑j,|‖z j‖-1|)/n
  let R := Real.sqrt n
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hn : 0<n := by dsimp [n];positivity
  have r0 : 0<R := Real.sqrt_pos.mpr hn
  have r2 : R^2=n := Real.sq_sqrt hn.le
  have hω : 0≤ω := div_nonneg (Finset.sum_nonneg fun _ _=>abs_nonneg _) hn.le
  have hD : 1≤D := by
    apply Finset.one_le_prod;intro j _
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    simpa only [v.mark_eq,dist_eq_norm] using (v.outside _ (Polynomial.isRoot_of_mem_roots hj)).le
  have dp := zero_lt_one.trans_le hD
  have m0 : 0≤M := Finset.prod_nonneg fun _ _=>norm_nonneg _
  change 2*μ.re-a≤η at hμ
  have shift : ‖μ‖≤‖(a:ℂ)-conj μ‖+η := by
    by_cases hmid : μ.re≤a/2
    · apply le_trans _ (le_add_of_nonneg_right hη)
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
        Complex.ofReal_im,Complex.conj_re,Complex.conj_im,zero_sub,neg_neg]
      nlinarith only [mul_le_mul_of_nonneg_left hmid v.radius_pos.le]
    · have eq : μ-((a:ℂ)-conj μ)=((2*μ.re-a:ℝ):ℂ) := by
        apply Complex.ext <;> simp <;>ring
      have H := norm_sub_norm_le μ ((a:ℂ)-conj μ)
      rw [eq,Complex.norm_of_nonneg (by linarith only [le_of_not_ge hmid])] at H
      linarith only [H,hμ]
  have h := v.reciprocal_drift_radial_deviation hm ζ hζ
  change max 0 (‖(a:ℂ)-conj μ‖-(D-D⁻¹)/(m:ℝ))≤ω at h
  have hμ' : ‖μ‖≤(η+ω)+D/(m:ℝ) := by
    have h' := (le_max_right _ _).trans h
    have H := div_le_div_of_nonneg_right (sub_le_self D (inv_nonneg.mpr dp.le)) hmR.le
    linarith only [h',H,shift]
  have hr := radial_product_exponential (by omega : 0<m+1) (fun j=>‖z j‖)
    (fun _=>norm_nonneg _) v.total
  push_cast at hr
  change M^2≤Real.exp (-n*ω^2/2) at hr
  have expM : M≤Real.exp (-(n*ω^2/4)) := by
    apply (sq_le_sq₀ m0 (Real.exp_pos _).le).mp
    rw [←Real.exp_nat_mul];apply hr.trans_eq;congr 1;push_cast;ring
  have hM1 : M≤1 := expM.trans (Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hn.le (sq_nonneg ω)]))
  have hlin := Real.add_one_le_exp (n*ω^2/4)
  rw [Real.exp_neg,←one_div,le_div_iff₀ (Real.exp_pos _)] at expM
  have h1 : M*(1+n*ω^2/4)≤1 := (mul_le_mul_of_nonneg_left (by linarith only [hlin]) m0).trans expM
  have bound : R*ω≤1+n*ω^2/4 := by
    nlinarith only [sq_nonneg (R*ω/2-1),congrArg (fun x=>x*ω^2) r2]
  have hωM : M*ω≤1/R := (le_div_iff₀ r0).mpr (by nlinarith only [mul_le_mul_of_nonneg_left bound m0,h1])
  have hinv : ∏j,‖q j‖=D⁻¹ := by simp [q,D,reciprocalFamily,Finset.prod_inv_distrib]
  have heq : ‖(a:ℂ)*mean q*jointProduct (fun k=>z (i.succAbove k)) q‖=M*(‖μ‖/D) := by
    rw [div_eq_mul_inv,←hinv]
    dsimp only [M,μ]
    rw [Fin.prod_univ_succAbove (fun j=>‖z j‖) i,v.mark_eq]
    simp only [jointProduct,norm_mul,norm_prod];ring
  change ‖(a:ℂ)*mean q*jointProduct (fun k=>z (i.succAbove k)) q‖≤η+1/R+1/(m:ℝ)
  rw [heq]
  calc
    M*(‖μ‖/D) ≤ M*(((η+ω)+D/(m:ℝ))/D) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hμ' dp.le) m0
    _ = (M*η/D+M*ω/D)+M/(m:ℝ) := by field_simp <;> ring
    _ ≤ η+1/R+1/(m:ℝ) := add_le_add (add_le_add
      ((div_le_self (mul_nonneg m0 hη) hD).trans (mul_le_of_le_one_left hη hM1))
      ((div_le_self (mul_nonneg m0 hω) hD).trans hωM)) (div_le_div_of_nonneg_right hM1 hmR.le)

theorem EndpointViolation.half_mark_core {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hμ : (mean (reciprocalFamily a ζ)).re≤a/2) :
    let q := reciprocalFamily a ζ
    ‖(a:ℂ)*mean q*jointProduct (fun j=>z (i.succAbove j)) q‖ ≤
      1/Real.sqrt ((m:ℝ)+1)+1/(m:ℝ) := by
  simpa only [zero_add] using v.affine_mark_core hm ζ hζ (η:=0) (by norm_num) (by linarith only [hμ])

end Borcea
