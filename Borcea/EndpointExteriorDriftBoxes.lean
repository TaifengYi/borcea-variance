import Borcea.EndpointExteriorDriftEnvelope
import Borcea.EndpointSmallMassSound

namespace Borcea.ExteriorDriftBoxes
open MeasureTheory Set

structure Box where
  kl : ℕ
  ku : ℕ
  wl : ℕ
  wu : ℕ
  cap : ℕ
  deriving DecidableEq, Repr

def node (j : ℕ) : ℚ := (j:ℚ)/128
def kLo (i : Box) : ℚ := (i.kl-1:ℕ)
def wLo (i : Box) : ℚ := i.wl
def wHi (i : Box) : ℚ := min (i.wu:ℚ) ((4/3)*(i.ku:ℚ))
def level (i : Box) : ℕ := max 2 (max i.cap (6*(i.wl-i.ku)))

def radial (i : Box) (j : ℕ) : ℚ := kLo i*(6/7)*(node j)^2/(2+(4/3)*node (j+1))
def phase (i : Box) (j : ℕ) : ℚ :=
  let h := node (j+1)
  if j<51 then (1-(7/3)*h)*node j*(level i)+(1/2-h/(3*(1-h)))*(node j)^2*wLo i-h/(1-h) else 0
def linear (i : Box) (j : ℕ) : ℚ := ((level i:ℚ)-1)*node j-(node (j+1))^2*wHi i/2
def score (i : Box) (j : ℕ) : ℚ := max (radial i j) (max (phase i j) (linear i j))
def quant (x : ℚ) := (⌊64*x⌋₊:ℚ)/64
def step (i : Box) (j : ℕ) : ℚ := ((2*j+1:ℕ):ℚ)/(2*128^2)*(21/20)*SmallMassGrid.negExp (quant (score i j))
def good (i : Box) : Bool := decide (wHi i < wLo i ∨
  wHi i*(∑ j ∈ Finset.range 192,step i j) ≤ 189/200)


private theorem grid_cell {K W : ℝ} (i : Box) (j : ℕ)
    (hk : (kLo i:ℝ) ≤ K) (hw : (wLo i:ℝ) ≤ W) (hwu : W ≤ (wHi i:ℝ))
    (hj : j<192) {t F : ℝ} (ht : t∈Icc (node j:ℝ) (node (j+1):ℝ))
    (hr : F ≤ (21/20)*Real.exp (-(K*(6/7)*(t-Real.log (1+t)))))
    (hp : ∀ h : ℝ, t≤h → h≤2/5 →
      F ≤ Real.exp (-((1-7/3*h)*t*(level i:ℝ)+(1/2-h/(3*(1-h)))*t^2*W-h/(1-h))))
    (hl : F ≤ Real.exp (-(((level i:ℝ)-1)*t-t^2*W/2))) :
    F ≤ (21/20)*(SmallMassGrid.negExp (quant (score i j)):ℝ) := by
  let x := (node j:ℝ)
  let h := (node (j+1):ℝ)
  have hx0 : 0≤x := by dsimp [x,node]; push_cast; positivity
  have hh0 : 0≤h := by dsimp [h,node]; push_cast; positivity
  have ht0 : 0≤t := hx0.trans ht.1
  have hK0 : 0≤(kLo i:ℝ) := by dsimp [kLo]; positivity
  have hkpos := hK0.trans hk
  have hW0 : 0≤(wLo i:ℝ) := by dsimp [wLo]; push_cast; positivity
  have hWhi : 0 ≤ (wHi i:ℝ) := hW0.trans (hw.trans hwu)
  have hsrad : (radial i j:ℝ) ≤ K*(6/7)*(t-Real.log (1+t)) := by
    calc
      _ = (kLo i:ℝ)*(6/7)*(x^2/(2+4/3*h)) := by dsimp only [x,h,radial]; push_cast; ring
      _ ≤ K*(6/7)*(t^2/(2+4/3*t)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hk (by norm_num)) _ (by positivity) (by positivity)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        exact mul_le_mul (pow_le_pow_left₀ hx0 ht.1 _) (by linarith only [ht.2] : 2+4/3*t ≤ 2+4/3*h)
          (by positivity) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (exterior_log_pade ht0) (by positivity)
  have hrad := hr.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hsrad)) (by norm_num : (0:ℝ)≤21/20))
  have hr0 : (0:ℝ)≤(radial i j:ℝ) := by dsimp [radial,node,kLo]; push_cast; positivity
  have weaken {v : ℝ} (hv : F ≤ Real.exp (-v)) : F ≤ (21/20)*Real.exp (-v) :=
    hv.trans (by linarith [Real.exp_pos (-v)])
  have hLin : F ≤ (21/20)*Real.exp (-(linear i j:ℝ)) := by
    apply weaken (hl.trans (Real.exp_le_exp.mpr (neg_le_neg _)))
    have hs := mul_le_mul (pow_le_pow_left₀ ht0 ht.2 2) hwu (hW0.trans hw) (by positivity : 0≤h^2)
    dsimp only [linear]; push_cast
    have hL : 0 ≤ (level i:ℝ)-1 := by
      have h : 1≤level i := by dsimp [level]; omega
      exact sub_nonneg.mpr (by exact_mod_cast h)
    nlinarith only [mul_le_mul_of_nonneg_left (show x≤t from ht.1) hL,hs]
  have hPh : F ≤ (21/20)*Real.exp (-(phase i j:ℝ)) := by
    by_cases h25 : j<51
    · have hh : h≤2/5 := by
        have h' : (j:ℝ)+1 ≤ 51 := by exact_mod_cast (show j+1≤51 by omega)
        dsimp [h,node]; push_cast; linarith
      have hcoeff : 0≤1/2-h/(3*(1-h)) := by
        apply sub_nonneg.mpr ((div_le_iff₀ (by positivity [show 0<1-h by linarith])).mpr (by linarith))
      have h1 := mul_le_mul_of_nonneg_left (show x≤t from ht.1) (show 0≤1-7/3*h by linarith)
      have h2 := mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_pow_left₀ hx0 ht.1 2) hw hW0 (sq_nonneg _)) hcoeff
      apply weaken ((hp h ht.2 hh).trans (Real.exp_le_exp.mpr (neg_le_neg _)))
      simp only [phase,if_pos h25,Rat.cast_sub,Rat.cast_one,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,
        Rat.cast_add,Rat.cast_pow]
      change (1-7/3*h)*x*(level i:ℝ)+(1/2-h/(3*(1-h)))*x^2*(wLo i:ℝ)-h/(1-h) ≤ _
      nlinarith only [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α:=ℝ) (level i)),h2]
    · simp only [phase,if_neg h25,Rat.cast_zero,neg_zero,Real.exp_zero,mul_one]
      exact hrad.trans (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr0)])
  have hscore : F ≤ (21/20)*Real.exp (-(score i j:ℝ)) := by
    dsimp only [score]
    rcases le_total (phase i j) (linear i j) with h|h
    · rw [max_eq_right h]
      rcases le_total (radial i j) (linear i j) with hh|hh
      · rw [max_eq_right hh]; exact hLin
      · rw [max_eq_left hh]; exact hrad
    · rw [max_eq_left h]
      rcases le_total (radial i j) (phase i j) with hh|hh
      · rw [max_eq_right hh]; exact hPh
      · rw [max_eq_left hh]; exact hrad
  have hs0 : 0≤score i j := (show (0:ℚ)≤radial i j by exact_mod_cast hr0).trans (le_max_left _ _)
  have hq : quant (score i j) ≤ score i j := by
    dsimp [quant]; rw [div_le_iff₀ (by norm_num)]
    linarith only [Nat.floor_le (mul_nonneg (by norm_num : (0:ℚ)≤64) hs0)]
  have hq0 : 0≤quant (score i j) := by dsimp [quant]; positivity
  apply hscore.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (Real.exp_le_exp.mpr (neg_le_neg (by exact_mod_cast hq))).trans (SmallMassGrid.negExp_sound _ hq0)

theorem drift_grid_sound_bounded {K W : ℝ} (i : Box) (hg : good i=true)
    (hk : (kLo i:ℝ) ≤ K) (hw : (wLo i:ℝ) ≤ W) (hwu : W ≤ (wHi i:ℝ))
    (f : ℝ → ℂ) (hf : Continuous f)
    (hr : ∀ t∈Icc (0:ℝ) (3/2), ‖f t‖ ≤ (21/20)*Real.exp (-(K*(6/7)*(t-Real.log (1+t)))))
    (hp : ∀ t h : ℝ, 0≤t → t≤h → h≤2/5 →
      ‖f t‖ ≤ Real.exp (-((1-7/3*h)*t*(level i:ℝ)+(1/2-h/(3*(1-h)))*t^2*W-h/(1-h))))
    (hl : ∀ t : ℝ, 0≤t → t≤3/2 → ‖f t‖ ≤ Real.exp (-(((level i:ℝ)-1)*t-t^2*W/2))) :
    W*‖∫ t : ℝ in 0..(3/2), (t:ℂ)*f t‖ ≤ 189/200 := by
  let p (j : ℕ) := (node j:ℝ)
  let g (t : ℝ) := (t:ℂ)*f t
  have hc : Continuous g := Complex.continuous_ofReal.mul hf
  have S := intervalIntegral.sum_integral_adjacent_intervals (a:=p) (n:=192) (fun j _ => hc.intervalIntegrable _ _ (μ:=volume))
  have hnode (j : ℕ) : p j = (j:ℝ)/128 := by simp [p,node]
  have hzero : p 0=0 := by norm_num [hnode]
  have hend : p 192=3/2 := by norm_num [hnode]
  rw [hzero,hend] at S
  have hI : ‖∫ t : ℝ in 0..(3/2),g t‖ ≤ ((∑ j ∈ Finset.range 192,step i j : ℚ):ℝ) := by
    rw [← S,Rat.cast_sum]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j hj
    let U := (21/20:ℝ)*(SmallMassGrid.negExp (quant (score i j)):ℝ)
    have hle : p j ≤ p (j+1)  := by simp [hnode] <;> linarith
    have hj0 : 0≤p j := by rw [hnode]; positivity
    have hj1 : p (j+1) ≤ 3/2 := by
      have h1 : (j:ℝ)+1≤192 := by exact_mod_cast (show j+1≤192 by simpa using hj)
      rw [hnode]; push_cast; linarith
    have h := intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) (f:=g) (g:=fun t : ℝ => t*U) hle
      (Filter.Eventually.of_forall (fun t ht => by
        have ht0 := hj0.trans ht.1.le
        dsimp [g]; rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht0]
        exact mul_le_mul_of_nonneg_left (grid_cell i j hk hw hwu (Finset.mem_range.mp hj) ⟨ht.1.le,ht.2⟩
          (hr t ⟨ht0,ht.2.trans hj1⟩) (fun h hh => hp t h ht0 hh) (hl t ht0 (ht.2.trans hj1))) ht0))
      ((continuous_id.mul (continuous_const (y:=U))).intervalIntegrable _ _)
    rw [intervalIntegral.integral_mul_const,integral_id] at h
    apply h.trans_eq
    dsimp only [step,U,node,p]; push_cast; ring
  have hgood := of_decide_eq_true hg
  rcases hgood with h|h
  · have h' : (wHi i:ℝ)<(wLo i:ℝ) := by exact_mod_cast h
    linarith
  · have h' : (wHi i:ℝ)*((∑ j ∈ Finset.range 192,step i j : ℚ):ℝ) ≤ 189/200 := by
      have hc := Rat.cast_le (K:=ℝ) |>.mpr h
      push_cast at hc
      simpa only [Rat.cast_sum] using hc
    change W*‖∫ t : ℝ in 0..(3/2),g t‖ ≤ _
    exact (mul_le_mul hwu hI (norm_nonneg _) ((show 0≤(wLo i:ℝ) by dsimp [wLo]; push_cast; positivity).trans (hw.trans hwu))).trans h'

inductive Split where
  | leaf
  | ratio (mid : ℕ) (left right : Split)
  | mass (mid : ℕ) (left right : Split)
  deriving Repr

def passes (i : Box) : Split → Bool
  | .leaf => good i
  | .ratio m l r => passes {i with ku:=m} l && passes {i with kl:=m} r
  | .mass m l r => passes {i with wu:=m} l && passes {i with wl:=m} r

/-- A checked bisection tree furnishes a quadrature leaf enclosing the
actual ratio and second moment. -/
theorem passes_leaf (i : Box) (tree : Split) (h : passes i tree=true)
    (K W : ℝ) (hk : i.kl ≤ K) (hku : K ≤ i.ku) (hw : i.wl ≤ W) (hwu : W ≤ i.wu) :
    ∃ j : Box, good j=true ∧ j.cap=i.cap ∧ j.kl≤K ∧ K≤j.ku ∧ j.wl≤W ∧ W≤j.wu := by
  induction tree generalizing i with
  | leaf => exact ⟨i,h,rfl,hk,hku,hw,hwu⟩
  | ratio m l r ihl ihr =>
    have hh := Bool.and_eq_true_iff.mp h
    rcases le_total K (m:ℝ) with hl|hr
    · exact ihl {i with ku:=m} hh.1 hk hl hw hwu
    · exact ihr {i with kl:=m} hh.2 hr hku hw hwu
  | mass m l r ihl ihr =>
    have hh := Bool.and_eq_true_iff.mp h
    rcases le_total W (m:ℝ) with hl|hr
    · exact ihl {i with wu:=m} hh.1 hk hku hw hl
    · exact ihr {i with wl:=m} hh.2 hk hku hr hwu

end Borcea.ExteriorDriftBoxes
