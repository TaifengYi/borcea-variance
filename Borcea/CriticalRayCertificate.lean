import Borcea.CriticalFractionalRay

namespace Borcea.FiniteExclusions.CriticalRayCertificate

/-- One signed critical lower-support row from the finite degree replay. -/
structure Row where
  A : ℚ
  B : ℚ
  num : ℕ
  den : ℕ
  C : ℚ
  c₁ : ℚ
  c₂ : ℚ
  L : ℚ
  h : ℚ
  deriving DecidableEq, Repr

def exponent (r : Row) : ℚ := r.num/r.den
def distance (r : Row) (y : ℚ) := max 0 (max (r.A-y) (y-r.B))
def direction (r : Row) (y : ℚ) : ℚ := if r.B<y then 1 else if y<r.A then -1 else 0

private def logSeries (x : ℚ) := 2*∑ i ∈ Finset.range 18, x^(2*i+1)/(2*(i:ℚ)+1)

private theorem logSeries_le {x : ℚ} (h₀ : 0≤x) (h₁ : x<1) :
    (logSeries x:ℝ) ≤ Real.log ((1+(x:ℝ))/(1-(x:ℝ))) := by
  have hx := Real.sum_range_le_log_div (by exact_mod_cast h₀ : (0:ℝ)≤x)
    (by exact_mod_cast h₁) 18
  dsimp [logSeries]; push_cast
  linarith only [hx]

private def logTwo : ℚ := 693147180559945309/1000000000000000000

private theorem logTwo_le : (logTwo:ℝ) ≤ Real.log 2 := by
  have hv : logTwo ≤ logSeries (1/3) := by decide +kernel
  have h := logSeries_le (by norm_num : (0:ℚ)≤1/3) (by norm_num)
  norm_num only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,show (1+(1/3:ℝ))/(1-1/3)=2 by norm_num] at h
  exact ((Rat.cast_le (K:=ℝ)).mpr hv).trans h

def logLower (b : ℚ) (e : ℕ) := (e:ℚ)*logTwo+logSeries ((b-2^e)/(b+2^e))

private theorem logLower_le {b : ℚ} {e : ℕ} (hb : 2^e≤b) : (logLower b e:ℝ) ≤ Real.log (b:ℝ) := by
  let u : ℚ := (b-2^e)/(b+2^e)
  have hbp : 0<b := (pow_pos (by norm_num) e).trans_le hb
  have hu : 0≤u := div_nonneg (sub_nonneg.mpr hb) (by positivity)
  have hu1 : u<1 := (div_lt_one (by positivity)).mpr (by linarith [pow_pos (by norm_num : (0:ℚ)<2) e])
  have h := logSeries_le hu hu1
  have he : (1+(u:ℝ))/(1-(u:ℝ))=(b:ℝ)/2^e := by
    have h₁ : (1+(u:ℝ))/(1-(u:ℝ))=((1+u)/(1-u):ℚ) := by push_cast; rfl
    have hq : (1+u)/(1-u)=b/(2:ℚ)^e := by dsimp [u]; field_simp; ring
    rw [h₁,hq]; push_cast; rfl
  rw [he,Real.log_div (by exact_mod_cast hbp.ne') (by positivity),Real.log_pow] at h
  change (((e:ℚ)*logTwo+logSeries u:ℚ):ℝ) ≤ _
  push_cast
  linarith only [h,mul_le_mul_of_nonneg_left logTwo_le (Nat.cast_nonneg (α:=ℝ) e)]

def powerLow (w : ℕ) : ℚ := w/4611686018427387904
def powerHigh (w : ℕ) : ℚ := (w+1)/4611686018427387904

private theorem pow_bounds (r : Row) {y : ℚ} (hy : 0≤y) {w : ℕ} (hd : 0<r.den)
    (hl : (powerLow w)^r.den≤y^r.num) (hu : y^r.num≤(powerHigh w)^r.den) :
    (powerLow w:ℝ) ≤ (y:ℝ)^(exponent r:ℝ) ∧ (y:ℝ)^(exponent r:ℝ) ≤ (powerHigh w:ℝ) := by
  have hy' : (0:ℝ) ≤ y := by exact_mod_cast hy
  have hd' : (r.den:ℝ)≠0 := by exact_mod_cast hd.ne'
  have he : ((y:ℝ)^(exponent r:ℝ))^r.den=(y:ℝ)^r.num := by
    rw [← Real.rpow_mul_natCast hy']; simp [exponent,hd']
  constructor
  · apply le_of_pow_le_pow_left₀ hd.ne' (Real.rpow_nonneg hy' _)
    rw [he]; exact_mod_cast hl
  · apply le_of_pow_le_pow_left₀ hd.ne' (by simp [powerHigh]; positivity)
    rw [he]; exact_mod_cast hu

private theorem min_weight {t p l h : ℝ} (hl : l≤p) (hh : p≤h) :
    min (t*l) (t*h) ≤ t*p := by
  rcases le_total 0 t with ht|ht
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hl ht)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hh ht)

def lower (r : Row) (sg b d : ℚ) (e w : ℕ) : ℚ :=
  let k := sg/b
  let l := -r.c₂/b^2
  let R := distance r (sg*b)
  let v := r.L*exponent r/R*direction r (sg*b)*sg*b
  let P := -k-2*l+r.h-r.c₁*sg*b+min (v*powerLow w) (v*powerHigh w)
  k-r.c₁*sg*b+l+r.L*powerLow w+r.h*logLower b e+min 0 (P*d-(|k|+3*|l|+r.h/2)*d^2)

private theorem lower_le_bin {r : Row} {b d sg : ℚ} {w e : ℕ}
    (hdn : 0<r.den) (hL : 0≤r.L) (hh : 0≤r.h) (hd : 0≤d) (hb : 2^e≤b)
    (hl : (powerLow w)^r.den≤(distance r (sg*b))^r.num)
    (hu : (distance r (sg*b))^r.num≤(powerHigh w)^r.den) :
    (lower r sg b d e w:ℝ) ≤
      criticalRayBin r.A r.B (exponent r) r.c₁ r.c₂ r.L r.h sg b d := by
  let v : ℝ := (r.L:ℝ)*(exponent r)/(distance r (sg*b):ℝ)*(direction r (sg*b):ℝ)*(sg:ℝ)*(b:ℝ)
  let p : ℝ := (distance r (sg*b):ℝ)^(exponent r:ℝ)
  obtain ⟨hl',hu'⟩ := pow_bounds r (show 0≤distance r (sg*b) from le_max_left _ _) hdn hl hu
  have hlog := mul_le_mul_of_nonneg_left (logLower_le hb) (by exact_mod_cast hh : (0:ℝ)≤r.h)
  have hpow := mul_le_mul_of_nonneg_left hl' (by exact_mod_cast hL : (0:ℝ)≤r.L)
  have hP := min_weight (t:=v) hl' hu'
  have he : (distance r (sg*b):ℝ)=rayDistance r.A r.B ((sg:ℝ)*(b:ℝ)) := by
    simp [distance,rayDistance]
  have he' : (direction r (sg*b):ℝ)=rayDirection r.A r.B ((sg:ℝ)*(b:ℝ)) := by
    simp only [direction,rayDirection]; push_cast; norm_cast
  dsimp only [lower,criticalRayBin,criticalRay]
  push_cast
  rw [← he,← he']
  apply add_le_add _ (min_le_min_left 0 ?_)
  · linear_combination hlog + hpow
  · dsimp only [v] at hP
    have hcomp : (r.L:ℝ)*(exponent r)/(distance r (sg*b):ℝ)*(direction r (sg*b):ℝ)*sg*b*
        (distance r (sg*b):ℝ)^(exponent r:ℝ) =
        (r.L:ℝ)*(exponent r)*((distance r (sg*b):ℝ)^(exponent r:ℝ)/(distance r (sg*b):ℝ))*
          (direction r (sg*b):ℝ)*sg*b := by ring
    rw [hcomp] at hP
    linarith only [mul_le_mul_of_nonneg_right hP (by exact_mod_cast hd : (0:ℝ)≤d)]

inductive Cover
  | leaf (e w : ℕ)
  | fork (left right : Cover)
  deriving Repr

def Cover.valid (r : Row) (sg b c : ℚ) : Cover → Bool
  | .leaf e w =>
    let y := distance r (sg*b)
    decide (2^e≤b ∧ (powerLow w)^r.den≤y^r.num ∧ y^r.num≤(powerHigh w)^r.den ∧
      r.C≤lower r sg b ((c-b)/b) e w)
  | .fork l q => l.valid r sg b ((b+c)/2) && q.valid r sg ((b+c)/2) c

theorem Cover.sound (r : Row) (hAB : r.A≤r.B) (ht : 1≤exponent r) (hden : 0<r.den)
    (hL : 0≤r.L) (hh : 0≤r.h) (sg : ℚ) (tree : Cover) :
    ∀ {b c : ℚ}, 0<b → b≤c → tree.valid r sg b c=true → ∀ x ∈ Set.Icc (b:ℝ) (c:ℝ),
      (r.C:ℝ)≤criticalRay r.A r.B (exponent r) r.c₁ r.c₂ r.L r.h sg x := by
  induction tree with
  | leaf e w =>
    intro b c hb hbc hv x hx
    obtain ⟨heb,hlo,hhi,hc⟩ := of_decide_eq_true hv
    have hd : 0≤(c-b)/b := div_nonneg (sub_nonneg.mpr hbc) hb.le
    have hi := lower_le_bin hden hL hh hd heb hlo hhi
    apply (((Rat.cast_le (K:=ℝ)).mpr hc).trans hi).trans
    apply critical_ray_bin_le (by exact_mod_cast hAB) (by exact_mod_cast ht) (by exact_mod_cast hL)
      (by exact_mod_cast hh) (by exact_mod_cast hb) hx.1
    have he : (b:ℝ)*(1+(((c-b)/b:ℚ):ℝ))=c := by push_cast; field_simp; ring
    rw [he]; exact hx.2
  | fork l q il iq =>
    intro b c hb hbc hv x hx
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hv
    by_cases h : x ≤ (((b+c)/2:ℚ):ℝ)
    · exact il hb (by linarith) hl x ⟨hx.1,h⟩
    · exact iq (by linarith) (by linarith) hr x ⟨le_of_not_ge h,hx.2⟩

structure Witness where
  literalId : ℕ
  row : Row
  positive : Cover
  negative : Cover
  deriving Repr

def Witness.valid (w : Witness) : Bool :=
  decide (w.row.A≤w.row.B ∧ 1≤exponent w.row ∧ 0<w.row.den ∧ 0≤w.row.L ∧ 0≤w.row.h) &&
    w.positive.valid w.row 1 1 44 && w.negative.valid w.row (-1) 1 44

theorem Witness.sound (w : Witness) (hv : w.valid=true) {x sg : ℝ} (hx : x ∈ Set.Icc 1 44)
    (hsg : sg=1 ∨ sg= -1) : (w.row.C:ℝ) ≤
      criticalRay w.row.A w.row.B (exponent w.row) w.row.c₁ w.row.c₂ w.row.L w.row.h sg x := by
  obtain ⟨h₁,hm⟩ := Bool.and_eq_true_iff.mp hv
  obtain ⟨hd,hp⟩ := Bool.and_eq_true_iff.mp h₁
  obtain ⟨hAB,ht,hden,hL,hh⟩ := of_decide_eq_true hd
  rcases hsg with rfl|rfl
  · simpa using w.positive.sound w.row hAB ht hden hL hh 1 (b:=1) (c:=44)
      (by norm_num) (by norm_num) hp x (by simpa using hx)
  · simpa using w.negative.sound w.row hAB ht hden hL hh (-1) (b:=1) (c:=44)
      (by norm_num) (by norm_num) hm x (by simpa using hx)

end Borcea.FiniteExclusions.CriticalRayCertificate
