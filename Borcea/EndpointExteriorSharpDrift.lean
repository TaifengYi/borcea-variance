import Borcea.EndpointExteriorDriftEnvelope
import Borcea.EndpointSmallMassSound

namespace Borcea.ExteriorSharpDrift
open MeasureTheory Set

structure Box where
  kl : ℕ
  ku : ℕ
  wl : ℕ
  wu : ℕ
  cap : ℕ
  deriving DecidableEq, Repr

def node (j : ℕ) : ℚ := (j:ℚ)/128
def kLo (i : Box) : ℚ := (i.kl:ℚ)/8
def wLo (i : Box) : ℚ := (i.wl:ℚ)/8
def wHi (i : Box) : ℚ := min ((i.wu:ℚ)/8) ((4/3)*((i.ku:ℚ)/8))
def level (i : Box) : ℚ := max 2 (max (i.cap:ℚ) (6*((i.wl:ℚ)-(i.ku:ℚ))/8))

def radial (i : Box) (j : ℕ) : ℚ := kLo i*(node j)^2/(2+(4/3)*node (j+1))-node (j+1)/(6-node (j+1))
def linear (i : Box) (j : ℕ) : ℚ := (level i-1)*node j-(node (j+1))^2*wHi i/2
def phase (i : Box) (j : ℕ) : ℚ :=
  let h := node (j+1)
  if j<51 then (1-(7/3)*h)*node j*level i+(1/2-h/(3*(1-h)))*(node j)^2*wLo i-h/(1-h) else linear i j
def score (i : Box) (j : ℕ) : ℚ := max (radial i j) (max (phase i j) (linear i j))
def expBound (s : ℚ) : ℚ :=
  if 0≤s then (SmallMassGrid.negExp ((⌊128*s⌋₊:ℚ)/256))^2 else 1/(1+s)
def step (i : Box) (j : ℕ) : ℚ := ((2*j+1:ℕ):ℚ)/(2*128^2)*expBound (score i j)
def good (i : Box) : Bool := decide (wHi i < wLo i ∨ wHi i*(∑ j ∈ Finset.range 192,step i j) ≤ 19/20)

theorem expBound_sound (s : ℚ) (hs : -1<s) : Real.exp (-(s:ℝ))≤(expBound s:ℝ) := by
  rw [expBound]
  split_ifs with h
  · let q : ℚ := (⌊128*s⌋₊:ℚ)/256
    have hq : 0≤q := by dsimp [q]; positivity
    have hqs : 2*q≤s := by
      dsimp [q]; linarith only [Nat.floor_le (mul_nonneg (by norm_num : (0:ℚ)≤128) h)]
    have hh := SmallMassGrid.negExp_sound q hq
    rw [Rat.cast_pow]
    apply (Real.exp_le_exp.mpr (by exact_mod_cast (show -s≤ -(2*q) by linarith only [hqs]) : -(s:ℝ)≤ -((2*q:ℚ):ℝ))).trans
    push_cast; rw [show -(2*(q:ℝ))= -(q:ℝ)+ -(q:ℝ) by ring,Real.exp_add,←sq]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hh 2
  · have hsr : -1<(s:ℝ) := by exact_mod_cast hs
    push_cast
    rw [Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith only [Real.add_one_le_exp (s:ℝ)])

private theorem grid_cell {K W : ℝ} (i : Box) (j : ℕ)
    (hk : (kLo i:ℝ) ≤ K) (hw : (wLo i:ℝ) ≤ W) (hwu : W ≤ (wHi i:ℝ))
    (hj : j<192) {t F : ℝ} (ht : t∈Icc (node j:ℝ) (node (j+1):ℝ))
    (hr : F ≤ Real.exp (-(K*(t-Real.log (1+t))-t/(6-t))))
    (hp : ∀ h : ℝ, t≤h → h≤2/5 →
      F ≤ Real.exp (-((1-7/3*h)*t*(level i:ℝ)+(1/2-h/(3*(1-h)))*t^2*W-h/(1-h))))
    (hl : F ≤ Real.exp (-(((level i:ℝ)-1)*t-t^2*W/2))) :
    F ≤ (expBound (score i j):ℝ) := by
  let x := (node j:ℝ)
  let h := (node (j+1):ℝ)
  have hx0 : 0≤x := by dsimp [x,node]; push_cast; positivity
  have hh0 : 0≤h := by dsimp [h,node]; push_cast; positivity
  have ht0 : 0≤t := hx0.trans ht.1
  have hK0 : 0≤(kLo i:ℝ) := by dsimp [kLo]; positivity
  have hkpos := hK0.trans hk
  have hW0 : 0≤(wLo i:ℝ) := by dsimp [wLo]; push_cast; positivity
  have hWhi : 0 ≤ (wHi i:ℝ) := hW0.trans (hw.trans hwu)
  have hh15 : h≤3/2 := by
    have hj' : (j:ℝ)+1≤192 := by exact_mod_cast (show j+1≤192 by omega)
    dsimp [h,node]; push_cast; linarith only [hj']
  have hd : t/(6-t)≤h/(6-h) := by
    apply (div_le_div_iff₀ (by linarith only [ht.2,hh15]) (by linarith only [hh15])).mpr
    nlinarith only [ht.2]
  have hpad : (kLo i:ℝ)*(x^2/(2+4/3*h)) ≤ K*(t-Real.log (1+t)) := by
    calc
      _ ≤ K*(t^2/(2+4/3*t)) := by
        apply mul_le_mul hk _ (by positivity) hkpos
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        exact mul_le_mul (pow_le_pow_left₀ hx0 ht.1 _) (by linarith only [ht.2] : 2+4/3*t ≤ 2+4/3*h)
          (by positivity) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (exterior_log_pade ht0) hkpos
  have hrad : F≤Real.exp (-(radial i j:ℝ)) := by
    apply hr.trans (Real.exp_le_exp.mpr (neg_le_neg _))
    dsimp only [radial]; push_cast
    change (kLo i:ℝ)*x^2/(2+4/3*h)-h/(6-h) ≤ _
    nlinarith only [hpad,hd,show (kLo i:ℝ)*x^2/(2+4/3*h)=(kLo i:ℝ)*(x^2/(2+4/3*h)) by ring]
  have hLin : F ≤ Real.exp (-(linear i j:ℝ)) := by
    apply hl.trans (Real.exp_le_exp.mpr (neg_le_neg _))
    have hs := mul_le_mul (pow_le_pow_left₀ ht0 ht.2 2) hwu (hW0.trans hw) (by positivity : 0≤h^2)
    dsimp only [linear]; push_cast
    have hL : 0 ≤ (level i:ℝ)-1 := by
      have h : 1≤level i := by dsimp [level]; exact (by norm_num : (1:ℚ)≤2).trans (le_max_left _ _)
      exact sub_nonneg.mpr (by exact_mod_cast h)
    nlinarith only [mul_le_mul_of_nonneg_left (show x≤t from ht.1) hL,hs]
  have hPh : F ≤ Real.exp (-(phase i j:ℝ)) := by
    by_cases h25 : j<51
    · have hh : h≤2/5 := by
        have h' : (j:ℝ)+1 ≤ 51 := by exact_mod_cast (show j+1≤51 by omega)
        dsimp [h,node]; push_cast; linarith
      have hcoeff : 0≤1/2-h/(3*(1-h)) := by
        apply sub_nonneg.mpr ((div_le_iff₀ (by positivity [show 0<1-h by linarith])).mpr (by linarith))
      have h1 := mul_le_mul_of_nonneg_left (show x≤t from ht.1) (show 0≤1-7/3*h by linarith)
      have h2 := mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_pow_left₀ hx0 ht.1 2) hw hW0 (sq_nonneg _)) hcoeff
      apply (hp h ht.2 hh).trans (Real.exp_le_exp.mpr (neg_le_neg _))
      simp only [phase,if_pos h25,Rat.cast_sub,Rat.cast_one,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,
        Rat.cast_add,Rat.cast_pow]
      change (1-7/3*h)*x*(level i:ℝ)+(1/2-h/(3*(1-h)))*x^2*(wLo i:ℝ)-h/(1-h) ≤ _
      nlinarith only [mul_le_mul_of_nonneg_right h1 ((show 0≤(level i:ℝ) by dsimp [level]; push_cast; positivity)),h2]
    · simpa only [phase,if_neg h25] using hLin
  have hscore : F ≤ Real.exp (-(score i j:ℝ)) := by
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
  have hneg : -(1:ℝ)<(radial i j:ℝ) := by
    dsimp only [radial]; push_cast
    change -1<(kLo i:ℝ)*x^2/(2+4/3*h)-h/(6-h)
    have hh : h/(6-h)<1 := (div_lt_one (by linarith only [hh15])).mpr (by linarith only [hh15])
    linarith only [hh,show 0≤(kLo i:ℝ)*x^2/(2+4/3*h) by positivity]
  have hs : -1<score i j := (show (-1:ℚ)<radial i j by exact_mod_cast hneg).trans_le (le_max_left _ _)
  exact hscore.trans (expBound_sound _ hs)

theorem drift_grid_sound_bounded {K W : ℝ} (i : Box) (hg : good i=true)
    (hk : (kLo i:ℝ) ≤ K) (hw : (wLo i:ℝ) ≤ W) (hwu : W ≤ (wHi i:ℝ))
    (f : ℝ → ℂ) (hf : Continuous f)
    (hr : ∀ t∈Icc (0:ℝ) (3/2), ‖f t‖ ≤ Real.exp (-(K*(t-Real.log (1+t))-t/(6-t))))
    (hp : ∀ t h : ℝ, 0≤t → t≤h → h≤2/5 →
      ‖f t‖ ≤ Real.exp (-((1-7/3*h)*t*(level i:ℝ)+(1/2-h/(3*(1-h)))*t^2*W-h/(1-h))))
    (hl : ∀ t : ℝ, 0≤t → t≤3/2 → ‖f t‖ ≤ Real.exp (-(((level i:ℝ)-1)*t-t^2*W/2))) :
    W*‖∫ t : ℝ in 0..(3/2), (t:ℂ)*f t‖ ≤ 19/20 := by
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
    let U := (expBound (score i j):ℝ)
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
  · have h' : (wHi i:ℝ)*((∑ j ∈ Finset.range 192,step i j : ℚ):ℝ) ≤ 19/20 := by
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
    (K W : ℝ) (hk : (i.kl:ℝ)/8 ≤ K) (hku : K ≤ (i.ku:ℝ)/8) (hw : (i.wl:ℝ)/8 ≤ W) (hwu : W ≤ (i.wu:ℝ)/8) :
    ∃ j : Box, good j=true ∧ j.cap=i.cap ∧ (j.kl:ℝ)/8≤K ∧ K≤(j.ku:ℝ)/8 ∧ (j.wl:ℝ)/8≤W ∧ W≤(j.wu:ℝ)/8 := by
  induction tree generalizing i with
  | leaf => exact ⟨i,h,rfl,hk,hku,hw,hwu⟩
  | ratio m l r ihl ihr =>
    have hh := Bool.and_eq_true_iff.mp h
    rcases le_total K ((m:ℝ)/8) with hl|hr
    · exact ihl {i with ku:=m} hh.1 hk hl hw hwu
    · exact ihr {i with kl:=m} hh.2 hr hku hw hwu
  | mass m l r ihl ihr =>
    have hh := Bool.and_eq_true_iff.mp h
    rcases le_total W ((m:ℝ)/8) with hl|hr
    · exact ihl {i with wu:=m} hh.1 hk hku hw hl
    · exact ihr {i with wl:=m} hh.2 hk hku hr hwu

end Borcea.ExteriorSharpDrift
