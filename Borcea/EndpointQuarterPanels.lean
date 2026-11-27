import Borcea.EndpointQuarterPanelArithmetic
import Borcea.EndpointQuarterSignedDifference
namespace Borcea.QuarterPanels
open MeasureTheory Set
theorem sector_phase {l t j r L U K : ℝ} (kl : 1≤K) (jL : 0≤L) (jU : U≤1/2) (jl : L≤j) (ju : j≤U)
    (jr : j≤K*r) (l0 : 0≤l) (tl : l≤t) :
    min (L/K*l+(1/2-L)*l^2) (U/K*l+(1/2-U)*l^2)≤r*t+(1/2-j)*t^2 := by
  have kp : 0<K := by linarith only [kl]
  have t0 := l0.trans tl
  have rt := (div_le_iff₀ kp).mpr (by linarith only [jr] : j≤r*K)
  have lift (v : ℝ) (v0 : 0≤v) (v1 : v≤1/2) :
      v/K*l+(1/2-v)*l^2≤v/K*t+(1/2-v)*t^2 := add_le_add
        (mul_le_mul_of_nonneg_left tl (div_nonneg v0 kp.le))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l0 tl 2) (sub_nonneg.mpr v1))
  have f (v : ℝ) : v/K*t+(1/2-v)*t^2=t^2/2+v*(t/K-t^2) := by ring
  have d := mul_le_mul_of_nonneg_right rt t0
  by_cases h : 0≤t/K-t^2
  · apply (min_le_left _ _).trans ((lift L jL (jl.trans (ju.trans jU))).trans _)
    rw [f]; have hj := mul_le_mul_of_nonneg_right jl h
    nlinarith only [hj,d,f j]
  · apply (min_le_right _ _).trans ((lift U (jL.trans (jl.trans ju)) jU).trans _)
    rw [f]; have hj := mul_le_mul_of_nonpos_right ju (le_of_not_ge h)
    nlinarith only [hj,d,f j]

theorem quarter_deficit_sound {S C : ℝ} {c : ℚ} (hs : 0≤S) (h : S≤C) (hc : C=(c:ℝ)) (hu : C≤16) :
    1-Real.exp (-S)≤(InnerTwentyPanels.deficit c:ℝ) := by
  have e := pow_le_pow_left₀ (show 0≤1-C/16 by linarith only [hu])
    (show 1-C/16≤Real.exp (-C/16) by linarith only [Real.add_one_le_exp (-C/16)]) 16
  rw [←Real.exp_nat_mul] at e
  norm_num only [Nat.cast_ofNat] at e
  rw [show (16:ℝ)*(-C/16)= -C by ring] at e
  have d := e.trans (Real.exp_le_exp.mpr (neg_le_neg h))
  have hi := Nat.le_ceil (1000000*(1-(1-c/16)^16))
  have hi' : (1000000:ℝ)*(1-(1-(c:ℝ)/16)^16)≤(⌈1000000*(1-(1-c/16)^16)⌉₊:ℝ) := by exact_mod_cast hi
  rw [InnerTwentyPanels.deficit,Rat.cast_min,Rat.cast_one]
  apply le_min (sub_le_self _ (Real.exp_nonneg _))
  rw [InnerTwentyPanels.ceil6,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,le_div_iff₀ (by norm_num)]
  rw [hc] at d
  linarith only [d,hi']


theorem panel_bound (b : Row) (high : Bool) {a X r j t l h F : ℝ} {i : ℕ}
    (hl : l=(node i:ℝ)) (hh : h=(node (i+1):ℝ))
    (ha : 0≤a) (hA : a≤b.au) (hA0 : (b.au:ℝ)≤1/4)
    (hx : 0≤(b.xl:ℝ)) (hxl : (b.xl:ℝ)≤X) (hxu : X≤b.xu)
    (hr : 0≤r) (hj : j≤2*(1+a)*r) (jl : (lower high:ℝ)≤j) (ju : j≤(upper high:ℝ))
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
  have uA : a*t≤1/4 := (mul_le_of_le_one_right ha t1).trans (hA.trans hA0)
  have Au : (b.au:ℝ)*h≤1/4 := (mul_le_of_le_one_right A0 hh1).trans hA0
  have uc := mul_le_mul hA ht' hu0 A0
  let U : ℝ := (b.xu:ℝ)*(b.au:ℝ)*h^3/(3*(1-(b.au:ℝ)*h))
  have ueq : U=(remainder b (node (i+1)):ℝ) := by dsimp only [U,remainder]; push_cast; rw [hh]
  have su : S≤U := by
    dsimp only [S,U]; apply div_le_div₀ (by positivity)
      (mul_le_mul (mul_le_mul hxu hA ha (x0.trans hxu)) (pow_le_pow_left₀ hu0 ht' 3) (pow_nonneg hu0 3) (by positivity))
      (by linarith only [Au]) (by linarith only [uc])
  have s0 : 0≤S := by dsimp only [S]; exact div_nonneg (by positivity) (by linarith only [uA])
  have jlo : 0≤(lower high:ℝ) := by cases high <;> norm_num [lower]
  have jhi : (upper high:ℝ)≤393/1000 := by cases high <;> norm_num [upper]
  have jlhi : (lower high:ℝ)≤(upper high:ℝ) := jl.trans ju
  have J : j≤2*(1+(b.au:ℝ))*r := by nlinarith only [hj,mul_le_mul_of_nonneg_right hA hr]
  have phase0 : 0≤(phase b high (node i):ℝ) := by
    unfold phase coeff; push_cast; rw [←hl]
    apply mul_nonneg hx (le_min _ _)
    · exact add_nonneg (mul_nonneg (div_nonneg jlo (by positivity)) ht0)
        (mul_nonneg (by linarith only [jlhi,jhi]) (sq_nonneg l))
    · exact add_nonneg (mul_nonneg (div_nonneg (jlo.trans jlhi) (by positivity)) ht0)
        (mul_nonneg (by linarith only [jhi]) (sq_nonneg l))
  have low : (phase b high (node i):ℝ)≤E := by
    unfold phase coeff; push_cast; rw [←hl]
    have Kb : 1≤2*(1+(b.au:ℝ)) := by linarith only [A0]
    have zz := sector_phase Kb jlo (show (upper high:ℝ)≤1/2 by linarith only [jhi]) jl ju J ht0 ht
    exact mul_le_mul hxl zz (le_min
      (add_nonneg (mul_nonneg (div_nonneg jlo (by positivity)) ht0) (mul_nonneg (by linarith only [jlhi,jhi]) (sq_nonneg l)))
      (add_nonneg (mul_nonneg (div_nonneg (jlo.trans jlhi) (by positivity)) ht0) (mul_nonneg (by linarith only [jhi]) (sq_nonneg l)))) x0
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
      have cap : S≤X*t^2/8 := by
        dsimp only [S]; rw [div_le_iff₀ (by linarith only [uA])]
        nlinarith only [mul_le_mul_of_nonneg_right uA (mul_nonneg x0 (sq_nonneg t)),mul_nonneg x0 (sq_nonneg t)]
      apply cap.trans; dsimp only [E]
      have jg : j≤71/200 := by simpa [upper] using ju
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
      · apply quarter_deficit_sound s0 su ueq
        rw [ueq]; exact_mod_cast (le_of_not_ge h)
    have eq : Real.exp (-E)*(Real.exp S-1)=Real.exp (-(E-S))*(1-Real.exp (-S)) := by
      rw [neg_sub,show S-E=S+ -E by ring,Real.exp_add,Real.exp_neg S]; field_simp <;> ring
    rw [eq] at prod
    rw [panel,if_neg (by decide),Rat.cast_mul]
    exact prod.trans (mul_le_mul ep ds (by linarith only [(Real.exp_le_one_iff.mpr (neg_nonpos.mpr s0))]) ((Real.exp_pos _).le.trans ep))

end Borcea.QuarterPanels
