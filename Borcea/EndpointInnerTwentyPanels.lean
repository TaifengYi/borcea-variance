import Borcea.EndpointSmallMassSound
import Borcea.EndpointGaussianExponentialDifference
namespace Borcea.InnerTwentyPanels
open MeasureTheory Set

structure Row where
  al : ℚ
  au : ℚ
  xl : ℚ
  xu : ℚ
  rootBound : ℚ
  deriving DecidableEq

def node (i : ℕ) : ℚ := i/128
def remainder (b : Row) (h : ℚ) : ℚ := b.xu*b.au*h^3/(3*(1-b.au*h))
def phase (b : Row) (l : ℚ) : ℚ :=
  b.xl * min (l^2/2) (l/6+(1/2-(1+b.au)/3)*l^2)
def ceil6 (x : ℚ) := (⌈1000000*x⌉₊:ℚ)/1000000
def deficit (s : ℚ) := min 1 (ceil6 (1-(1-s/16)^16))
def panel (b : Row) (i : ℕ) : ℚ :=
  let s := remainder b (node (i+1))
  SmallMassGrid.negExp (max 0 (phase b (node i)-s))*deficit s
def cost (b : Row) : ℚ :=
  (11/10+b.rootBound-1/b.xu)*
    (b.au^2*(68/25)/(1+b.al)+(b.xu/128)*(∑ i∈Finset.range 128,panel b i)+
      SmallMassGrid.negExp ((1-b.au)/3*b.xl)/(1/2-2*b.au/3))

private theorem deficit_sound {S C : ℝ} {c : ℚ} (hs : 0≤S) (h : S≤C) (hc : C=(c:ℝ)) (hu : C≤16) :
    1-Real.exp (-S)≤(deficit c:ℝ) := by
  have e := pow_le_pow_left₀ (show 0≤1-C/16 by linarith only [hu])
    (show 1-C/16≤Real.exp (-C/16) by linarith only [Real.add_one_le_exp (-C/16)]) 16
  rw [←Real.exp_nat_mul] at e
  norm_num only [Nat.cast_ofNat] at e
  rw [show (16:ℝ)*(-C/16)= -C by ring] at e
  have d := e.trans (Real.exp_le_exp.mpr (neg_le_neg h))
  have hi := Nat.le_ceil (1000000*(1-(1-c/16)^16))
  have hi' : (1000000:ℝ)*(1-(1-(c:ℝ)/16)^16)≤(⌈1000000*(1-(1-c/16)^16)⌉₊:ℝ) := by exact_mod_cast hi
  rw [deficit,Rat.cast_min,Rat.cast_one]
  apply le_min (sub_le_self _ (Real.exp_nonneg _))
  rw [ceil6,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,le_div_iff₀ (by norm_num)]
  rw [hc] at d
  linarith only [d,hi']

/-- A single time panel bounds the error by the exact exponential
difference in the Taylor remainder. The phase retains the positive drift. -/
theorem panel_bound (b : Row) {a X ρ j t l h : ℝ} {i : ℕ}
    (hl : l=(node i:ℝ)) (hh : h=(node (i+1):ℝ))
    (ha : 0≤a) (hA : a≤b.au) (hA0 : (b.au:ℝ)≤1/5)
    (hx : 0≤(b.xl:ℝ)) (hxl : (b.xl:ℝ)≤X) (hxu : X≤b.xu) (hxU : (b.xu:ℝ)≤46)
    (hr : 0≤ρ) (hr1 : ρ≤1/6) (hj : j≤2*(1+a)*ρ)
    (ht0 : 0≤l) (ht : l≤t) (ht' : t≤h) (hh1 : h≤1) :
    let S := X*a*t^3/(3*(1-a*t))
    let E := X*(ρ*t+(1/2-j)*t^2)
    Real.exp (-E)*(Real.exp S-1)≤(panel b i:ℝ) := by
  intro S E
  have x0 := hx.trans hxl
  have xhu := x0.trans hxu
  have A0 := ha.trans hA
  have hu0 := ht0.trans ht
  have h0 := hu0.trans ht'
  have t1 := ht'.trans hh1
  have u0 : 0≤a*t := mul_nonneg ha hu0
  have uA : a*t≤1/5 := (mul_le_of_le_one_right ha t1).trans (hA.trans hA0)
  have Au : (b.au:ℝ)*h≤1/5 := (mul_le_of_le_one_right A0 hh1).trans hA0
  have uc := mul_le_mul hA ht' hu0 A0
  let U : ℝ := (b.xu:ℝ)*(b.au:ℝ)*h^3/(3*(1-(b.au:ℝ)*h))
  have ueq : U=(remainder b (node (i+1)):ℝ) := by dsimp only [U,remainder]; push_cast; rw [hh]
  have su : S≤U := by
    dsimp only [S,U]; apply div_le_div₀ (by positivity)
      (mul_le_mul (mul_le_mul hxu hA ha (x0.trans hxu)) (pow_le_pow_left₀ hu0 ht' 3) (pow_nonneg hu0 3) (by positivity))
      (by linarith only [Au]) (by linarith only [uc])
  have s0 : 0≤S := by dsimp only [S]; exact div_nonneg (by positivity) (by linarith only [uA])
  have hu16 : U≤16 := by
    dsimp only [U]; rw [div_le_iff₀ (by linarith only [Au])]
    have h3 := pow_le_pow_left₀ h0 hh1 3
    norm_num at h3
    have hnum := mul_le_mul (mul_le_mul hxU hA0 A0 (by norm_num)) h3 (pow_nonneg h0 3) (by norm_num : (0:ℝ)≤46*(1/5))
    linarith only [hnum,Au]
  have J : j≤2*(1+(b.au:ℝ))*ρ := by nlinarith only [hj,mul_le_mul_of_nonneg_right hA hr]
  have j4 : j≤2/5 := by nlinarith only [hj,mul_le_mul_of_nonneg_right (hA.trans hA0) hr,hr1]
  have coeff : 0≤1/2-(1+(b.au:ℝ))/3 := by linarith only [hA0]
  let z := min (l^2/2) (l/6+(1/2-(1+(b.au:ℝ))/3)*l^2)
  have z0 : 0≤z := le_min (by positivity) (by positivity)
  have zz : z≤ρ*t+(1/2-j)*t^2 := by
    have hlt := pow_le_pow_left₀ ht0 ht 2
    by_cases k : 0≤t-2*(1+(b.au:ℝ))*t^2
    · apply (min_le_left _ _).trans
      nlinarith only [mul_le_mul_of_nonneg_right J (sq_nonneg t),mul_nonneg hr k,hlt]
    · apply (min_le_right _ _).trans
      nlinarith only [mul_le_mul_of_nonneg_right J (sq_nonneg t),mul_nonneg (sub_nonneg.mpr hr1) (neg_nonneg.mpr (lt_of_not_ge k).le),
        ht,mul_le_mul_of_nonneg_left hlt coeff]
  have low : (phase b (node i):ℝ)≤E := by
    dsimp only [phase,E]; push_cast; rw [←hl]
    exact mul_le_mul hxl zz z0 x0
  have sE : S≤E := by
    have cap : S≤X*t^2/10 := by
      dsimp only [S]; rw [div_le_iff₀ (by linarith only [uA])]
      nlinarith only [mul_le_mul_of_nonneg_right uA (mul_nonneg x0 (sq_nonneg t)),mul_nonneg x0 (sq_nonneg t)]
    apply cap.trans; dsimp only [E]
    nlinarith only [mul_le_mul_of_nonneg_right j4 (mul_nonneg x0 (sq_nonneg t)),mul_nonneg x0 (mul_nonneg hr hu0)]
  have price := max_le (sub_nonneg.mpr sE) (sub_le_sub low su)
  rw [ueq] at price
  have ep := (Real.exp_le_exp.mpr (neg_le_neg price)).trans
    (show Real.exp (-max 0 ((phase b (node i):ℝ)-(remainder b (node (i+1)):ℝ)))≤
      (SmallMassGrid.negExp (max 0 (phase b (node i)-remainder b (node (i+1)))):ℝ) by
      simpa only [Rat.cast_max,Rat.cast_zero,Rat.cast_sub] using
        SmallMassGrid.negExp_sound (max 0 (phase b (node i)-remainder b (node (i+1)))) (le_max_left _ _))
  have ds := deficit_sound s0 su ueq hu16
  have eq : Real.exp (-E)*(Real.exp S-1)=Real.exp (-(E-S))*(1-Real.exp (-S)) := by
    rw [neg_sub,show S-E=S+ -E by ring,Real.exp_add,Real.exp_neg S]
    field_simp <;> ring
  rw [eq,panel,Rat.cast_mul]
  exact mul_le_mul ep ds (by linarith only [(Real.exp_le_one_iff.mpr (neg_nonpos.mpr s0))]) ((Real.exp_pos _).le.trans ep)

end Borcea.InnerTwentyPanels
