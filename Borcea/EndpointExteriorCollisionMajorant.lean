import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic

namespace Borcea.CollisionMajorant
open PowerSeries

private noncomputable def geom (a : ℝ) : PowerSeries ℝ := PowerSeries.mk (fun k => a^k)

/-- Coefficients of (1+at)/((1-at)(1-bt)), the absolute row majorant. -/
noncomputable def major (a b : ℝ) : PowerSeries ℝ := (geom a+geom a-1)*geom b

@[simp] theorem coeff_zero (a b : ℝ) : PowerSeries.coeff 0 (major a b)=1 := by
  simp [major,geom]

private theorem coeff_shift (f : PowerSeries ℝ) (k : ℕ) :
    coeff (k+1) (f*X) = coeff k f := by
  simpa only [pow_one] using coeff_mul_X_pow f 1 k

theorem coeff_succ (a b : ℝ) (k : ℕ) :
    coeff (k+1) (major a b) = b*coeff k (major a b)+2*a^(k+1) := by
  have hgeo : geom b*(1-C b*X)=1 := by
    rw [mul_sub,mul_one,←mul_assoc]
    ext n
    cases n with
    | zero => simp [geom]
    | succ n =>
      rw [map_sub,coeff_shift,coeff_mul_C]
      simp [geom,coeff_one,pow_succ]
  have h : major a b-major a b*C b*X = geom a+geom a-1 := by
    rw [mul_assoc,←mul_one_sub,major,mul_assoc,hgeo,mul_one]
  have hh := congrArg (coeff (k+1)) h
  simp only [map_sub,coeff_shift,coeff_mul_C,map_add,coeff_mk,geom,coeff_one,Nat.add_one_ne_zero,
    ite_false,sub_zero] at hh
  linarith only [hh]

def Sums (P : PowerSeries ℝ) (x s : ℝ) : Prop := HasSum (fun k => coeff k P*x^k) s

private theorem sums_sub {P Q : PowerSeries ℝ} {x y z : ℝ} (hp : Sums P x y) (hq : Sums Q x z) :
    Sums (P-Q) x (y-z) := by
  change HasSum _ _ at hp hq ⊢
  simpa only [map_sub,sub_mul] using hp.sub hq

private theorem sums_add {P Q : PowerSeries ℝ} {x y z : ℝ} (hp : Sums P x y) (hq : Sums Q x z) :
    Sums (P+Q) x (y+z) := by
  change HasSum _ _ at hp hq ⊢
  simpa only [map_add,add_mul] using hp.add hq

private theorem sums_mul {P Q : PowerSeries ℝ} {x y z : ℝ} (hp : Sums P x y) (hq : Sums Q x z) :
    Sums (P*Q) x (y*z) := by
  change HasSum _ _ at hp hq ⊢
  have hs := hasSum_sum_range_mul_of_summable_norm'
    hp.summable.norm hp.summable hq.summable.norm hq.summable
  rw [hp.tsum_eq,hq.tsum_eq] at hs
  convert! hs using 1
  funext n
  rw [coeff_mul,Finset.sum_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j+(n-j)=n := by have := Finset.mem_range.mp hj; omega
  symm
  calc
    _ = (coeff j P*coeff (n-j) Q)*(x^j*x^(n-j)) := by ring
    _ = _ := by rw [←pow_add,hjn]

private theorem sums_one (x : ℝ) : Sums 1 x 1 := by
  change HasSum _ _
  convert! (hasSum_ite_eq (0:ℕ) (1:ℝ)) using 1
  funext k; by_cases hk : k=0 <;> simp [coeff_one,hk]

private theorem sums_geom {a x : ℝ} (h0 : 0≤a*x) (h1 : a*x<1) :
    Sums (geom a) x (1/(1-a*x)) ∧
    Sums (derivative ℝ (geom a)) x (a/(1-a*x)^2) ∧
    Sums (derivative ℝ (derivative ℝ (geom a))) x (2*a^2/(1-a*x)^3) := by
  have hn : ‖a*x‖<1 := by rwa [Real.norm_eq_abs,abs_of_nonneg h0]
  constructor
  · change HasSum _ _
    simpa only [geom,coeff_mk,←mul_pow,one_div] using hasSum_geometric_of_lt_one h0 h1
  constructor
  · change HasSum _ _
    convert! (hasSum_choose_mul_geometric_of_norm_lt_one 1 hn).mul_left a using 1
    · funext k; simp [PowerSeries.coeff_derivative,geom,pow_succ,mul_pow]; ring
    · ring
  · change HasSum _ _
    convert! (hasSum_choose_mul_geometric_of_norm_lt_one 2 hn).mul_left (2*a^2) using 1
    · funext k
      have hc : ((k+2).choose 2:ℝ)*2=((k:ℝ)+1)*((k:ℝ)+2) := by
        simpa [mul_comm,add_assoc] using congrArg (fun t : ℕ => (t:ℝ)) (Nat.add_one_mul_choose_eq (k+1) 1).symm
      simp only [coeff_derivative,geom,coeff_mk,mul_pow,Nat.cast_add,Nat.cast_one,pow_succ a]
      linear_combination - (a^2*a^k*x^k)*hc
    · ring

/-- Closed values of the majorant and one half of its second derivative. -/
theorem sums {a b x : ℝ} (ha : 0≤a*x) (hb : 0≤b*x) (ha1 : a*x<1) (hb1 : b*x<1) :
    let A := 1-a*x
    let B := 1-b*x
    HasSum (fun k => coeff k (major a b)*x^k) ((2/A-1)/B) ∧
    HasSum (fun k : ℕ => (((k:ℝ)+1)*((k:ℝ)+2)/2)*x^k*coeff (k+2) (major a b))
      (2*a^2/(A^3*B) + 2*a*b/(A^2*B^2) + (2/A-1)*b^2/B^3) := by
  intro A B
  let P := geom a+geom a-1
  let Q := geom b
  let D := derivative ℝ
  obtain ⟨pa,pa',pa''⟩ := sums_geom ha ha1
  obtain ⟨qb,qb',qb''⟩ := sums_geom hb hb1
  have p0 : Sums P x (2/A-1) := by
    convert sums_sub (sums_add pa pa) (sums_one x) using 1 <;> dsimp [A] <;> ring
  have p1 : Sums (D P) x (2*a/A^2) := by
    dsimp only [D,P]; rw [map_sub,map_add,Derivation.map_one_eq_zero,sub_zero]
    convert sums_add pa' pa' using 1 <;> dsimp [A] <;> ring
  have p2 : Sums (D (D P)) x (4*a^2/A^3) := by
    dsimp only [D,P]; rw [map_sub,map_add,Derivation.map_one_eq_zero,sub_zero,map_add]
    convert sums_add pa'' pa'' using 1 <;> dsimp [A] <;> ring
  constructor
  · change Sums (P*geom b) x ((2/A-1)/B)
    rw [div_eq_mul_inv]
    exact sums_mul p0 (by simpa only [one_div] using qb)
  have hD : D (D (P*Q)) = D (D P)*Q+D P*D Q+D P*D Q+P*D (D Q) := by
    rw [D.leibniz,map_add]; simp only [smul_eq_mul,D.leibniz]
    ring
  have hd := sums_add (sums_add (sums_add (sums_mul p2 qb) (sums_mul p1 qb')) (sums_mul p1 qb')) (sums_mul p0 qb'')
  rw [←hD] at hd
  change HasSum _ _ at hd
  convert! hd.mul_left (1/2) using 1
  · funext k; dsimp only [D]; rw [coeff_derivative,coeff_derivative]
    push_cast; dsimp only [P,Q,major]
    ring
  · dsimp only [A,B]
    field_simp [ne_of_gt (sub_pos.mpr ha1),ne_of_gt (sub_pos.mpr hb1)]
    <;> ring

end Borcea.CollisionMajorant
