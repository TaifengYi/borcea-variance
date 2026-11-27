import Borcea.EndpointTwentyEightPanelArithmetic
import Borcea.EndpointQuarterPanels
import Borcea.EndpointQuarterSignedDifference
namespace Borcea.TwentyEightPanels
open MeasureTheory Set
theorem panel_bound (b : Row) (high : Bool) {a X r j t l h F : ℝ} {i : ℕ}
    (hl : l=(node i:ℝ)) (hh : h=(node (i+1):ℝ))
    (ha : 0≤a) (hA : a≤b.au) (hA0 : (b.au:ℝ)≤7/25) (hAl : 1/4≤(b.au:ℝ))
    (hx : 0≤(b.xl:ℝ)) (hxl : (b.xl:ℝ)≤X) (hxu : X≤b.xu)
    (hr : 0≤r) (hj : j≤2*(1+a)*r) (jl : (lower high:ℝ)≤j) (ju : j≤(upper high:ℝ)) (jr : 3/10≤j → j≤(1219/500)*r)
    (ht0 : 0≤l) (ht : l≤t) (ht' : t≤h) (hh1 : h≤1)
    (prod : let S := X*a*t^3/(3*(1-a*t)); let E := X*(r*t+(1/2-j)*t^2)
      F≤Real.exp (-E)*(if high then S else Real.exp S-1)) : F≤(panel b high i:ℝ) := by
  let S := X*a*t^3/(3*(1-a*t))
  let E := X*(r*t+(1/2-j)*t^2)
  have x0 := hx.trans hxl
  have xhu := x0.trans hxu
  have A0 := ha.trans hA
  have hu0 := ht0.trans ht
  have h0 := hu0.trans ht'
  have t1 := ht'.trans hh1
  have u0 : 0≤a*t := mul_nonneg ha hu0
  have uA : a*t≤7/25 := (mul_le_of_le_one_right ha t1).trans (hA.trans hA0)
  have Au : (b.au:ℝ)*h≤7/25 := (mul_le_of_le_one_right A0 hh1).trans hA0
  have uc := mul_le_mul hA ht' hu0 A0
  let U : ℝ := (b.xu:ℝ)*(b.au:ℝ)*h^3/(3*(1-(b.au:ℝ)*h))
  have ueq : U=(remainder b (node (i+1)):ℝ) := by dsimp only [U,remainder]; push_cast; rw [hh]
  have su : S≤U := by
    dsimp only [S,U]; apply div_le_div₀ (by positivity)
      (mul_le_mul (mul_le_mul hxu hA ha (x0.trans hxu)) (pow_le_pow_left₀ hu0 ht' 3) (pow_nonneg hu0 3) (by positivity))
      (by linarith only [Au]) (by linarith only [uc])
  have s0 : 0≤S := by dsimp only [S]; exact div_nonneg (by positivity) (by linarith only [uA])
  have jlo : 0≤(lower high:ℝ) := by cases high <;> norm_num [lower]
  have jhi : (upper high:ℝ)≤2/5 := by cases high <;> norm_num [upper]
  have jlhi : (lower high:ℝ)≤(upper high:ℝ) := jl.trans ju
  have J : j≤2*(1+(b.au:ℝ))*r := by nlinarith only [hj,mul_le_mul_of_nonneg_right hA hr]
  have phase0 : 0≤(phase b high (node i):ℝ) := by
    cases high <;> norm_num [phase,early,coeff,lower,upper] <;> rw [←hl] <;> positivity
  have low : (phase b high (node i):ℝ)≤E := by
    have Kb : 1≤2*(1+(b.au:ℝ)) := by linarith only [A0]
    have bl : 1≤(1219/500:ℝ) := by norm_num
    have tlo := ht0.trans ht
    have mass (P : ℝ) (p0 : 0≤P) (up : P≤r*t+(1/2-j)*t^2) : (b.xl:ℝ)*P≤E :=
      mul_le_mul hxl up p0 x0
    cases high with
    | true =>
      simp only [phase,if_pos rfl,coeff]
      push_cast; rw [←hl]
      have zz := QuarterPanels.sector_phase Kb jlo (show (upper true:ℝ)≤1/2 by linarith only [jhi]) jl ju J ht0 ht
      exact mul_le_mul hxl zz (le_min
        (add_nonneg (mul_nonneg (div_nonneg jlo (by positivity)) ht0) (mul_nonneg (by linarith only [jlhi,jhi]) (sq_nonneg l)))
        (add_nonneg (mul_nonneg (div_nonneg (jlo.trans jlhi) (by positivity)) ht0) (mul_nonneg (by linarith only [jhi]) (sq_nonneg l)))) x0
    | false =>
      dsimp only [phase,early,coeff]; push_cast; rw [←hl]
      apply mass _ (le_min (by positivity) (le_min (by positivity) (by positivity)))
      by_cases small : j≤3/10
      · have zz := QuarterPanels.sector_phase Kb (by norm_num : (0:ℝ)≤0) (by norm_num : (3/10:ℝ)≤1/2)
          (show 0≤j by simpa [lower] using jl) small J ht0 ht
        apply le_trans _ zz
        apply le_min
        · convert (min_le_left (l^2/2) _) using 1 <;> ring
        · exact le_trans (min_le_right _ _) (min_le_left _ _)
      have uu : j≤29/80 := by simpa [upper] using ju
      have zz := QuarterPanels.sector_phase bl (by norm_num : (0:ℝ)≤3/10) (by norm_num : (29/80:ℝ)≤1/2)
        (le_of_not_ge small) uu (jr (le_of_not_ge small)) ht0 ht
      apply (min_le_right _ _).trans (le_trans _ zz)
      apply le_min
      · apply (min_le_left _ _).trans
        have Kt : 1219/500≤2*(1+(b.au:ℝ)) := by linarith only [hAl]
        exact add_le_add (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤3/10) (by norm_num) Kt) ht0) le_rfl
      · exact min_le_right _ _
  have negBound {u : ℝ} {v : ℚ} (h : (v:ℝ)≤u) (p : 0≤(v:ℝ)) : Real.exp (-u)≤(SmallMassGrid.negExp v:ℝ) :=
    (Real.exp_le_exp.mpr (neg_le_neg h)).trans (SmallMassGrid.negExp_sound v ((Rat.cast_nonneg (K:=ℝ)).mp p))
  change F≤Real.exp (-E)*(if high then S else Real.exp S-1) at prod
  cases high with
  | true =>
    change F≤Real.exp (-E)*S at prod
    rw [panel,if_pos rfl,Rat.cast_mul]
    let u := remainder b (node (i+1))
    have hceil : (u:ℝ)≤(InnerTwentyPanels.ceil6 u:ℝ) := by
      have h := Nat.le_ceil (1000000*u)
      have v : (1000000:ℝ)*(u:ℝ)≤(⌈1000000*u⌉₊:ℝ) := by exact_mod_cast h
      rw [InnerTwentyPanels.ceil6,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast]
      linarith only [v]
    exact prod.trans (mul_le_mul (negBound low phase0) ((su.trans_eq ueq).trans hceil) s0 ((Real.exp_pos _).le.trans (negBound low phase0)))
  | false =>
    change F≤Real.exp (-E)*(Real.exp S-1) at prod
    have sE : S≤E := by
      have cap : S≤(2/15)*X*t^2 := by
        dsimp only [S]; rw [div_le_iff₀ (by linarith only [uA])]
        nlinarith only [mul_le_mul_of_nonneg_right uA (mul_nonneg x0 (sq_nonneg t)),mul_nonneg x0 (sq_nonneg t)]
      apply cap.trans; dsimp only [E]
      have jg : j≤29/80 := by simpa [upper] using ju
      nlinarith only [mul_le_mul_of_nonneg_right jg (mul_nonneg x0 (sq_nonneg t)),mul_nonneg x0 (mul_nonneg hr hu0),mul_nonneg x0 (sq_nonneg t)]
    have price := max_le (sub_nonneg.mpr sE) (sub_le_sub low su)
    rw [ueq] at price
    let c : ℚ := max 0 (phase b false (node i)-remainder b (node (i+1)))
    have pc : 0≤c := le_max_left _ _
    have cp : (c:ℝ)≤E-S := by
      dsimp only [c]; simpa only [Rat.cast_max,Rat.cast_zero,Rat.cast_sub] using price
    have ep := negBound cp ((Rat.cast_nonneg (K:=ℝ)).mpr pc)
    have ds : 1-Real.exp (-S)≤(deficit (remainder b (node (i+1))):ℝ) := by
      unfold deficit; split_ifs with h
      · simpa using sub_le_self (1:ℝ) (Real.exp_nonneg (-S))
      · apply QuarterPanels.quarter_deficit_sound s0 su ueq
        rw [ueq]; exact_mod_cast (le_of_not_ge h)
    have eq : Real.exp (-E)*(Real.exp S-1)=Real.exp (-(E-S))*(1-Real.exp (-S)) := by
      rw [neg_sub,show S-E=S+ -E by ring,Real.exp_add,Real.exp_neg S]; field_simp <;> ring
    rw [eq] at prod
    rw [panel,if_neg (by decide),Rat.cast_mul]
    exact prod.trans (mul_le_mul ep ds (by linarith only [(Real.exp_le_one_iff.mpr (neg_nonpos.mpr s0))]) ((Real.exp_pos _).le.trans ep))

end Borcea.TwentyEightPanels
