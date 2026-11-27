import Borcea.EndpointOuterPadeMoments
import Borcea.EndpointOuterPadeTail

namespace Borcea.OuterPade
open BorceaVariance MeasureTheory

private theorem unscale {p : ℕ} {S ρ a I W P C : ℝ} (sp : 0<S) (rp : 0<ρ)
    (rs : ρ*S=a) (wp : 0<W) (In : 0≤I) (budget : S^(p+1)*I/W≤P)
    (coefficient : ρ^(p+1)*W≤C) : a^(p+1)*I≤C*P := by
  have pn := (div_nonneg (mul_nonneg (pow_nonneg sp.le _) In) wp.le).trans budget
  have H := (div_le_iff₀ wp).mp budget
  calc
    _ = ρ^(p+1)*(S^(p+1)*I) := by rw [←rs,mul_pow];ring
    _ ≤ ρ^(p+1)*(P*W) := mul_le_mul_of_nonneg_left H (pow_nonneg rp.le _)
    _ = (ρ^(p+1)*W)*P := by ring
    _ ≤ C*P := mul_le_mul_of_nonneg_right coefficient pn

/-- Combined early Gaussian grid and exponential terminal budgets for the
direct integral or the Gaussian-weighted cubic integral. -/
theorem total_moment {m : ℕ} (hm : 299≤m) (mhi : m≤10000) {z : Fin (m+1)→ℂ}
    {i : Fin (m+1)} {a : ℝ} (V : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 7/2≤a) (hA : a≤6) (b : Box) (v : Constants) {S ρ k R : ℝ}
    (f : Scaled (reciprocalFamily a ζ) a b v S ρ k R)
    (p : ℕ) (G : ℝ→ℝ) (contG : Continuous G) (Gn : ∀t,0≤G t)
    (Z : ℕ→ℚ) (zn : ∀j,0≤Z j) {C A U : ℝ}
    (gc : ∀j<130,∀x:ℝ,(node j:ℝ)≤x → x≤(node (j+1):ℝ) → x≤S*(1/4) →
      G (x/S)≤Z j) (gu : ∀t∈Set.Icc (1/4:ℝ) 1,G t≤U)
    (coef : ρ^(p+1)*(∑j,‖reciprocalFamily a ζ j‖^2)≤C)
    (cap : a^(p+1)*secondMoment (reciprocalFamily a ζ)≤A) :
    let q := reciprocalFamily a ζ
    a^(p+1)*(∫t in (0:ℝ)..1,t^p*(directMajorant q a t*G t))≤
      C*((∑j∈Finset.range 130,area p j*(step b v j*Z j):ℚ):ℝ)+A*(3/1000)*(EndpointShape.midLate p:ℝ)*U := by
  intro q
  let F (t : ℝ) := t^p*(directMajorant q a t*G t)
  let D (t : ℝ) := t^p*directMajorant q a t
  have ap := V.radius_pos
  have cont : Continuous F := by dsimp only [F];unfold directMajorant;fun_prop
  have cD : Continuous D := by dsimp only [D];unfold directMajorant;fun_prop
  have d0 {t : ℝ} (ht : 0≤t) : 0≤D t := mul_nonneg (pow_nonneg ht _) (by unfold directMajorant;positivity)
  have In : 0≤∫t in (0:ℝ)..1/4,F t := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro t ht
    dsimp only [F]
    exact mul_nonneg (pow_nonneg ht.1 _) (mul_nonneg (by unfold directMajorant;positivity) (Gn t))
  have early := unscale f.Sp f.ρp f.ρS f.wp In (scaled_budget (by omega) mhi V ζ hζ ha hA b v f
     p G contG Z zn gc) coef
  have late := EndpointShape.late_budget_sharp hm V ζ hζ ha hA p cap
  have I := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (1/4:ℝ)≤1)
    (cont.intervalIntegrable _ _) ((cD.mul_const U).intervalIntegrable _ _) (by
      intro t ht
      change F t≤D t*U
      have H := mul_le_mul_of_nonneg_left (gu t ht) (d0 (by linarith only [ht.1]))
      dsimp only [D,F] at H ⊢
      linarith only [H])
  simp only [intervalIntegral.integral_mul_const] at I
  have un : 0≤U := (Gn 1).trans (gu 1 ⟨by norm_num,le_rfl⟩)
  have scaled := mul_le_mul_of_nonneg_left I (pow_nonneg ap.le (p+1))
  change a^(p+1)*(∫t in (1/4:ℝ)..1,D t)≤_ at late
  have L := mul_le_mul_of_nonneg_right late un
  change a^(p+1)*(∫t in (0:ℝ)..1,F t)≤_
  rw [←intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable (μ:=volume) 0 (1/4))
    (cont.intervalIntegrable (1/4) 1),mul_add]
  unfold EndpointShape.midLate
  push_cast at early ⊢
  nlinarith only [early,L,scaled]

end Borcea.OuterPade
