import Borcea.EndpointModerateFifteenCost
namespace Borcea.ModerateSixteen
open MeasureTheory Set

noncomputable def moment (k X : ℝ) := (1-(1+k*X)*Real.exp (-k*X))/(2*k^2)

theorem moment_mono {k X Y : ℝ} (hk : 0<k) (hx : 0≤X) (hy : X≤Y) :
    moment k X≤moment k Y := by
  have h := Real.add_one_le_exp (k*(Y-X))
  have hh : 1+k*Y≤(1+k*X)*Real.exp (k*(Y-X)) := by
    nlinarith only [h,mul_le_mul_of_nonneg_left (Real.one_le_exp (mul_nonneg hk.le (sub_nonneg.mpr hy))) (mul_nonneg hk.le hx)]
  have he := mul_le_mul_of_nonneg_right hh (Real.exp_nonneg (-k*Y))
  rw [mul_assoc,←Real.exp_add,show k*(Y-X)+ -k*Y= -k*X by ring] at he
  exact div_le_div_of_nonneg_right (sub_le_sub_left he _) (by positivity)

private theorem exp128 {x : ℝ} (h : 0≤1+x/128) : (1+x/128)^128≤Real.exp x := by
  have p := pow_le_pow_left₀ h (by linarith only [Real.add_one_le_exp (x/128)] :
    1+x/128≤Real.exp (x/128)) 128
  rw [←Real.exp_nat_mul] at p
  norm_num only [Nat.cast_ofNat] at p
  rwa [show (128:ℝ)*(x/128)=x by ring] at p

def upper {F : Type*} [Field F] (k X : F) := (1-(1+k*X)*(1-k*X/128)^128)/(2*k^2)
def lower {F : Type*} [Field F] (k X : F) := (1-(1+k*X)/(1+k*X/128)^128)/(2*k^2)
def tail {F : Type*} [Field F] (L : F) := (100/39)/(1+(7/25)*L/128)^128

theorem exp_neg_bound {k L X : ℝ} (hk : 0<k) (hl : 0≤L) (h : L≤X) :
    Real.exp (-k*X) ≤ 1/(1+k*L/128)^128 := by
  rw [neg_mul,Real.exp_neg,←one_div]
  exact one_div_le_one_div_of_le (by positivity) ((exp128 (x:=k*L) (by positivity)).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hk.le)))

theorem upper_bound {k X U : ℝ} (hk : 0<k) (hx : 0≤X) (hu : X≤U) (h : k*U≤128) :
    moment k X ≤ upper k U := by
  apply (moment_mono hk hx hu).trans
  have he := exp128 (x:=-k*U) (by linarith only [h])
  rw [show 1+ -k*U/128=1-k*U/128 by ring] at he
  exact div_le_div_of_nonneg_right (sub_le_sub_left (mul_le_mul_of_nonneg_left he
    (show 0≤1+k*U by linarith only [mul_nonneg hk.le (hx.trans hu)])) _) (by positivity)

theorem lower_bound {k L X : ℝ} (hk : 0<k) (hl : 0≤L) (h : L≤X) :
    lower k L ≤ moment k X := by
  apply le_trans _ (moment_mono hk hl h)
  have e := exp_neg_bound hk hl (le_refl L)
  dsimp only [lower,moment]
  rw [←mul_one_div (1+k*L)]
  exact div_le_div_of_nonneg_right (sub_le_sub_left (mul_le_mul_of_nonneg_left e (by positivity)) _) (by positivity)

theorem full_bound {k X : ℝ} (hk : 0<k) (hx : 0≤X) : moment k X≤1/(2*k^2) := by
  dsimp [moment]; exact div_le_div_of_nonneg_right (sub_le_self _ (mul_nonneg (by positivity) (Real.exp_nonneg _))) (by positivity)

def cost {F : Type*} [Field F] (U V D T : F) := 48/625+(8/125)*(U+V-D)+T

def rowPrice {F : Type*} [Field F] (L U d : F) := (1+d)*cost
  (upper (3/10) (49/100*U)) (upper (27/125) U) (lower (27/125) (49/100*L)) (tail L)

def lastPrice {F : Type*} [Field F] (L d : F) := (1+d)*cost
  (1/(2*(3/10)^2)) (1/(2*(27/125)^2)) (lower (27/125) (49/100*L)) (tail L)

private theorem row_cast (L U d : ℚ) (h : rowPrice L U d<85/100) : rowPrice (L:ℝ) (U:ℝ) (d:ℝ)<85/100 := by
  dsimp [rowPrice,cost,upper,lower,tail] at *
  simpa only [Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_add,Rat.cast_sub,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_lt (K:=ℝ)).mpr h

private theorem last_cast (L d : ℚ) (h : lastPrice L d<85/100) : lastPrice (L:ℝ) (d:ℝ)<85/100 := by
  dsimp [lastPrice,cost,upper,lower,tail] at *
  simpa only [Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_add,Rat.cast_sub,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_lt (K:=ℝ)).mpr h

theorem scalar_cost {X b : ℝ} (hX : 113/10≤X) (_hb : 0≤b)
    (hsize : ∀d : ℝ, 0≤d → 1≤d^2*X → b≤1+d) :
    b*cost (moment (3/10) (49/100*X)) (moment (27/125) X) (moment (27/125) (49/100*X))
      ((100/39)*Real.exp (-(7/25)*X))<85/100 := by
  have hx : 0≤X := by linarith only [hX]
  have x0 : 0≤49/100*X := by positivity
  have pos : 0≤moment (3/10) (49/100*X) := by
    have h := moment_mono (by norm_num : 0<(3/10:ℝ)) (le_refl 0) x0
    simpa [moment] using h
  have sub := moment_mono (by norm_num : 0<(27/125:ℝ)) x0 (show 49/100*X≤X by linarith only [hx])
  have price0 : 0≤cost (moment (3/10) (49/100*X)) (moment (27/125) X) (moment (27/125) (49/100*X)) ((100/39)*Real.exp (-(7/25)*X)) := by
    dsimp [cost]; linarith only [pos,sub,Real.exp_nonneg (-(7/25)*X)]
  have bounds (L d A B : ℝ) (hl : L≤X) (hl0 : 0≤L) (hd : 0≤d) (h1 : 1≤d^2*L)
      (ua : moment (3/10) (49/100*X)≤A) (ub : moment (27/125) X≤B)
      (test : (1+d)*cost A B (lower (27/125) (49/100*L)) (tail L)<85/100) := by
    have ll := lower_bound (k:=27/125) (by norm_num) (show 0≤49/100*L by positivity)
      (show 49/100*L≤49/100*X by linarith only [hl])
    have ep := mul_le_mul_of_nonneg_left (exp_neg_bound (by norm_num : 0<(7/25:ℝ)) hl0 hl) (by norm_num : 0≤(100/39:ℝ))
    rw [mul_one_div] at ep
    have eq : (100/39)*Real.exp (-(7/25)*X)≤tail L := ep
    exact (mul_le_mul (hsize d hd (h1.trans (mul_le_mul_of_nonneg_left hl (sq_nonneg d))))
      (show cost (moment (3/10) (49/100*X)) (moment (27/125) X) (moment (27/125) (49/100*X))
         ((100/39)*Real.exp (-(7/25)*X))≤cost A B (lower (27/125) (49/100*L)) (tail L) by
         dsimp only [cost]; linarith only [ua,ub,ll,eq]) price0 (by positivity)).trans_lt test
  have row (L U d : ℝ) (hl : L≤X) (hu : X≤U) (hl0 : 0≤L) (hd : 0≤d) (h1 : 1≤d^2*L)
      (hu1 : 3/10*(49/100*U)≤128) (hu2 : (27/125)*U≤128) (test : rowPrice L U d<85/100) :=
    bounds L d _ _ hl hl0 hd h1
      (upper_bound (by norm_num) x0 (by linarith only [hu] : 49/100*X≤49/100*U) hu1)
      (upper_bound (by norm_num) hx hu hu2) test
  by_cases h0 : X≤(11900/1000)
  · apply row (11300/1000) (11900/1000) (298/1000) (by linarith only [hX]) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simpa only [Rat.cast_div,Rat.cast_ofNat] using row_cast (11300/1000) (11900/1000) (298/1000) (by decide +kernel)
  by_cases h1 : X≤(12700/1000)
  · apply row (11900/1000) (12700/1000) (290/1000) (le_of_not_ge h0) h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simpa only [Rat.cast_div,Rat.cast_ofNat] using row_cast (11900/1000) (12700/1000) (290/1000) (by decide +kernel)
  by_cases h2 : X≤(13800/1000)
  · apply row (12700/1000) (13800/1000) (281/1000) (le_of_not_ge h1) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simpa only [Rat.cast_div,Rat.cast_ofNat] using row_cast (12700/1000) (13800/1000) (281/1000) (by decide +kernel)
  by_cases h3 : X≤(15400/1000)
  · apply row (13800/1000) (15400/1000) (270/1000) (le_of_not_ge h2) h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simpa only [Rat.cast_div,Rat.cast_ofNat] using row_cast (13800/1000) (15400/1000) (270/1000) (by decide +kernel)
  by_cases h4 : X≤(18100/1000)
  · apply row (15400/1000) (18100/1000) (255/1000) (le_of_not_ge h3) h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simpa only [Rat.cast_div,Rat.cast_ofNat] using row_cast (15400/1000) (18100/1000) (255/1000) (by decide +kernel)
  by_cases h5 : X≤(24300/1000)
  · apply row (18100/1000) (24300/1000) (236/1000) (le_of_not_ge h4) h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simpa only [Rat.cast_div,Rat.cast_ofNat] using row_cast (18100/1000) (24300/1000) (236/1000) (by decide +kernel)
  apply bounds (24300/1000) (203/1000) _ _ (le_of_not_ge h5) (by norm_num) (by norm_num) (by norm_num) (full_bound (by norm_num) x0) (full_bound (by norm_num) hx)
  simpa only [lastPrice,Rat.cast_div,Rat.cast_ofNat] using last_cast (24300/1000) (203/1000) (by decide +kernel)
end Borcea.ModerateSixteen
