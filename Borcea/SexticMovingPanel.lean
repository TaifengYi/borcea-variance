import Borcea.LowDegreeQuadratureBounds

namespace Borcea.LowDegreeCover.SexticQuadrature
open BorceaVariance Certificate ProjectedQuadrature MeasureTheory

structure Quadratic where
  c : ℚ
  b : ℚ
  a : ℚ

noncomputable def Quadratic.value (p : Quadratic) (x : ℝ) : ℝ := p.c+p.b*x+p.a*x^2

def Quadratic.integral (p : Quadratic) (l u : ℚ) : ℚ :=
  let J := fun j : ℕ => (u^j-l^j)/(j:ℚ)
  p.c^2*J 2+2*p.c*p.b*J 3+(p.b^2+2*p.c*p.a)*J 4+2*p.b*p.a*J 5+p.a^2*J 6

theorem Quadratic.integral_eq (p : Quadratic) (l u : ℚ) :
    (∫ t in (l:ℝ)..(u:ℝ), t*(p.value t)^2)=(p.integral l u:ℝ) := by
  let c := (p.c:ℝ)
  let b := (p.b:ℝ)
  let a := (p.a:ℝ)
  let F := fun t : ℝ => c^2/2*t^2+2*c*b/3*t^3+(b^2+2*c*a)/4*t^4+2*b*a/5*t^5+a^2/6*t^6
  have der (t : ℝ) : HasDerivAt F (t*(p.value t)^2) t := by
    have hh := (((((hasDerivAt_pow 2 t).const_mul (c^2/2)).add ((hasDerivAt_pow 3 t).const_mul (2*c*b/3))).add
      ((hasDerivAt_pow 4 t).const_mul ((b^2+2*c*a)/4))).add ((hasDerivAt_pow 5 t).const_mul (2*b*a/5))).add
      ((hasDerivAt_pow 6 t).const_mul (a^2/6))
    exact hh.congr_deriv (by dsimp [c,b,a,Quadratic.value]; ring)
  have cont : Continuous (fun t : ℝ => t*(p.value t)^2) := by unfold Quadratic.value; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t) (cont.intervalIntegrable _ _)]
  dsimp [F,c,b,a,Quadratic.integral]; push_cast; ring

def squareLine (c b : ℚ) : Quadratic := ⟨c^2,2*c*b,b^2⟩

theorem squareLine_value (c b : ℚ) (x : ℝ) : (squareLine c b).value x=((c:ℝ)+(b:ℝ)*x)^2 := by
  unfold squareLine Quadratic.value; push_cast; ring

structure Curves where
  beta : Quadratic
  linear : Quadratic
  retainedBeta : Bool → Quadratic
  retainedLinear : Bool → Quadratic

def curves (H A K ah : ℚ) : Curves :=
  let B := -H-A
  let E := K-1
  ⟨⟨1,B,A⟩, squareLine 1 E,
    fun before => if before then ⟨1,(5*B+2*ah)/4,(5*A-ah^2)/4⟩ else ⟨5/4,5*B/4,5*A/4⟩,
    fun before => if before then squareLine 1 ((5*E+ah)/4) else squareLine (5/4) (5*E/4)⟩

theorem curves_values (H A K ah : ℚ) (t : ℝ) :
    let cs := curves H A K ah
    let b := quadraticEnvelope H A t
    let e := linearEnvelope K t
    cs.beta.value t=b ∧ cs.linear.value t=e^2 ∧
    (cs.retainedBeta true).value t=(5*b-(1-(ah:ℝ)*t)^2)/4 ∧
    (cs.retainedBeta false).value t=5*b/4 ∧
    (cs.retainedLinear true).value t=((5*e-(1-(ah:ℝ)*t))/4)^2 ∧
    (cs.retainedLinear false).value t=(5*e/4)^2 := by
  dsimp [curves,squareLine,Quadratic.value,quadraticEnvelope,linearEnvelope]
  push_cast
  exact ⟨by ring,by ring,by ring,by ring,by ring,by ring⟩

theorem integral_bound (q : Fin 5 → ℂ) (a : ℝ) (p : Quadratic) {C l u : ℚ}
    (hl : 0≤l) (hlu : l≤u) (h : ∀t∈Set.Icc (l:ℝ) (u:ℝ), directMajorant q a t≤(C:ℝ)*(p.value t)^2) :
    (∫ t in (l:ℝ)..(u:ℝ), t*directMajorant q a t) ≤ ((C*p.integral l u:ℚ):ℝ) := by
  have fp : Continuous (fun t : ℝ => t*(p.value t)^2) := by unfold Quadratic.value; fun_prop
  have F : Continuous (fun t : ℝ => t*directMajorant q a t) := by unfold directMajorant; fun_prop
  have step : (∫ t in (l:ℝ)..(u:ℝ), t*directMajorant q a t) ≤
      ∫ t in (l:ℝ)..(u:ℝ), (C:ℝ)*(t*(p.value t)^2) := by
    apply intervalIntegral.integral_mono_on (by exact_mod_cast hlu) (F.intervalIntegrable _ _)
      ((fp.const_mul (C:ℝ)).intervalIntegrable _ _)
    intro x hx
    exact (mul_le_mul_of_nonneg_left (h x hx) ((by exact_mod_cast hl : 0≤(l:ℝ)).trans hx.1)).trans_eq (by ring)
  rw [Rat.cast_mul]
  rwa [intervalIntegral.integral_const_mul,p.integral_eq] at step

theorem retained_at {q : Fin 5 → ℂ} (hq : ∀j, ‖q j‖≤1) {a t : ℝ} {ah s H A K : ℚ}
    (ha : 0≤a) (hu : a≤(ah:ℝ)) (ht : 0≤t) (hs : secondMoment q≤(s:ℝ))
    (hb : beta a (mean q) (secondMoment q) t≤quadraticEnvelope H A t)
    (he : factorMean q a t≤linearEnvelope K t) (before : Bool)
    (hd : max 0 (1-(ah:ℝ)*t) = if before then 1-(ah:ℝ)*t else 0) :
    let C := curves H A K ah
    directMajorant q a t ≤ (5:ℝ)*s*((C.retainedBeta before).value t)^2 ∧
    directMajorant q a t ≤ (5:ℝ)*s*((C.retainedLinear before).value t)^2 := by
  have retained := direct_retained_bound (by decide : 2≤5) q hq ha hu ht (le_refl t) hb he
  dsimp only at retained
  rw [hd] at retained
  norm_num only [Nat.reduceSub,Nat.cast_ofNat,show (4:ℝ)/2=2 by norm_num,Real.rpow_two] at retained
  have maxpow (x : ℝ) (k : ℕ) : (max 0 x)^(2*k)≤x^(2*k) := by
    rcases le_total 0 x with hx|hx
    · simp [max_eq_right hx]
    · rw [max_eq_left hx,pow_mul,pow_mul]; apply pow_le_pow_left₀ (sq_nonneg _)
      simpa using sq_nonneg x
  have ⟨_,_,bT,bF,eT,eF⟩ := curves_values H A K ah t
  have hcoeff := mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ)≤5)
  have coeff0 : 0≤(5:ℝ)*secondMoment q := mul_nonneg (by norm_num) (QuadraticTangZhang.secondMoment_nonneg q)
  have ch := fun (x y : ℝ) (h : directMajorant q a t ≤ 5*secondMoment q*min ((max 0 x)^2) ((max 0 y)^4)) =>
    And.intro ((h.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) coeff0)).trans
      (mul_le_mul hcoeff (maxpow x 1) (sq_nonneg _) (coeff0.trans hcoeff)))
      ((h.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) coeff0)).trans
      (mul_le_mul hcoeff (maxpow y 2) (pow_nonneg (le_max_left _ _) _) (coeff0.trans hcoeff)))
  cases before
  · norm_num only [Bool.false_eq_true,ite_false,show (0:ℝ)^2=0 by norm_num,sub_zero] at retained
    have res := ch _ _ retained
    simpa only [bF,eF,← pow_mul,show 2*1=2 by decide,show (0:ℝ)^2=0 by norm_num,sub_zero] using res
  · simp only [ite_true] at retained
    have res := ch _ _ retained
    simpa only [bT,eT,← pow_mul] using res

end Borcea.LowDegreeCover.SexticQuadrature
