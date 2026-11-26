import Borcea.FiniteCells
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Borcea.QuarticEndpoint

open Borcea.FiniteCells

namespace I

abbrev Box := Interval
def pt (q : ℚ) : Box := ⟨q,q⟩
def add (x y : Box) : Box := ⟨x.lo+y.lo,x.hi+y.hi⟩
def sub (x y : Box) : Box := ⟨x.lo-y.hi,x.hi-y.lo⟩
def mul (x y : Box) : Box :=
  let a := x.lo*y.lo
  let b := x.lo*y.hi
  let c := x.hi*y.lo
  let d := x.hi*y.hi
  ⟨min (min a b) (min c d),max (max a b) (max c d)⟩
def sq (x : Box) : Box :=
  ⟨if 0 ≤ x.lo then x.lo^2 else if x.hi ≤ 0 then x.hi^2 else 0,
    max (x.lo^2) (x.hi^2)⟩

theorem pt_mem (q : ℚ) : (pt q).Contains (q:ℝ) := ⟨le_rfl,le_rfl⟩
theorem add_mem {x y : Box} {a b : ℝ} (ha : x.Contains a) (hb : y.Contains b) :
    (add x y).Contains (a+b) := by
  simpa [add,Interval.Contains] using And.intro (add_le_add ha.1 hb.1) (add_le_add ha.2 hb.2)
theorem sub_mem {x y : Box} {a b : ℝ} (ha : x.Contains a) (hb : y.Contains b) :
    (sub x y).Contains (a-b) := by
  simpa [sub,Interval.Contains] using And.intro (sub_le_sub ha.1 hb.2) (sub_le_sub ha.2 hb.1)

private theorem prod_le_bound {l u v w a b h : ℝ} (ha : l ≤ a ∧ a ≤ u)
    (hb : v ≤ b ∧ b ≤ w) (h1 : l*v ≤ h) (h2 : l*w ≤ h)
    (h3 : u*v ≤ h) (h4 : u*w ≤ h) : a*b ≤ h := by
  have hd (t : ℝ) (hv : t*v ≤ h) (hw : t*w ≤ h) : t*b ≤ h := by
    rcases le_total 0 t with ht | ht
    · exact (mul_le_mul_of_nonneg_left hb.2 ht).trans hw
    · exact (mul_le_mul_of_nonpos_left hb.1 ht).trans hv
  rcases le_total 0 b with h' | h'
  · exact (mul_le_mul_of_nonneg_right ha.2 h').trans (hd _ h3 h4)
  · exact (mul_le_mul_of_nonpos_right ha.1 h').trans (hd _ h1 h2)

theorem mul_mem {x y : Box} {a b : ℝ} (ha : x.Contains a) (hb : y.Contains b) :
    (mul x y).Contains (a*b) := by
  unfold Interval.Contains mul
  push_cast
  constructor
  · rw [← neg_le_neg_iff, ← neg_mul]
    apply prod_le_bound (l := -(x.hi:ℝ)) (u := -(x.lo:ℝ)) (v := (y.lo:ℝ)) (w := (y.hi:ℝ))
      ⟨neg_le_neg ha.2,neg_le_neg ha.1⟩ hb <;> simp only [neg_mul,neg_le_neg_iff] <;> grind
  · apply prod_le_bound ha hb <;> grind

theorem sq_mem {x : Box} {a : ℝ} (ha : x.Contains a) : (sq x).Contains (a^2) := by
  unfold Interval.Contains sq
  constructor
  · split_ifs with h h
    · exact_mod_cast pow_le_pow_left₀ (show 0 ≤ (x.lo:ℝ) by exact_mod_cast h) ha.1 2
    · push_cast
      nlinarith only [ha.2,mul_nonneg (sub_nonneg.mpr ha.2) (show 0 ≤ -a-(x.hi:ℝ) by
        have h' : (x.hi:ℝ) ≤ 0 := by exact_mod_cast h
        linarith [ha.2])]
    · simpa using sq_nonneg a
  · push_cast
    by_cases h : 0 ≤ a
    · exact (pow_le_pow_left₀ h ha.2 2).trans (le_max_right _ _)
    · apply le_trans _ (le_max_left _ _)
      nlinarith only [mul_nonneg (sub_nonneg.mpr ha.1) (show 0 ≤ -a-(x.lo:ℝ) by linarith [ha.1])]

structure CBox where
  re : Box
  im : Box
  deriving DecidableEq

def CBox.Contains (x : CBox) (z : ℂ) : Prop := x.re.Contains z.re ∧ x.im.Contains z.im
def real (r : Box) : CBox := ⟨r,pt 0⟩
def ofRat (x y : ℚ) : CBox := ⟨pt x,pt y⟩
def cadd (z w : CBox) : CBox := ⟨add z.re w.re,add z.im w.im⟩
def csub (z w : CBox) : CBox := ⟨sub z.re w.re,sub z.im w.im⟩
def cmul (z w : CBox) : CBox :=
  ⟨sub (mul z.re w.re) (mul z.im w.im),add (mul z.re w.im) (mul z.im w.re)⟩
def csq (z : CBox) : CBox := ⟨sub (sq z.re) (sq z.im),mul (pt 2) (mul z.re z.im)⟩
def conj (z : CBox) : CBox := ⟨z.re,sub (pt 0) z.im⟩
def scale (q : Box) (z : CBox) : CBox := ⟨mul q z.re,mul q z.im⟩
def normSq (z : CBox) : Box := add (sq z.re) (sq z.im)

theorem ofRat_mem (p q : ℚ) : (ofRat p q).Contains (⟨(p:ℝ),(q:ℝ)⟩ : ℂ) :=
  ⟨pt_mem p,pt_mem q⟩
theorem real_mem {x : Box} {r : ℝ} (h : x.Contains r) : (real x).Contains (r:ℂ) :=
  ⟨h,by simpa [real] using pt_mem 0⟩
theorem conj_mem {z : CBox} {a : ℂ} (h : z.Contains a) :
    (conj z).Contains ((starRingEnd ℂ) a) := by
  refine ⟨h.1,?_⟩
  simpa [conj] using sub_mem (pt_mem 0) h.2

theorem cadd_mem {z w : CBox} {a b : ℂ} (ha : z.Contains a) (hb : w.Contains b) :
    (cadd z w).Contains (a+b) := ⟨add_mem ha.1 hb.1,add_mem ha.2 hb.2⟩
theorem csub_mem {z w : CBox} {a b : ℂ} (ha : z.Contains a) (hb : w.Contains b) :
    (csub z w).Contains (a-b) := ⟨sub_mem ha.1 hb.1,sub_mem ha.2 hb.2⟩
theorem cmul_mem {z w : CBox} {a b : ℂ} (ha : z.Contains a) (hb : w.Contains b) :
    (cmul z w).Contains (a*b) :=
  ⟨sub_mem (mul_mem ha.1 hb.1) (mul_mem ha.2 hb.2),
    add_mem (mul_mem ha.1 hb.2) (mul_mem ha.2 hb.1)⟩
theorem scale_mem {x : Box} {z : CBox} {r : ℝ} {a : ℂ} (hr : x.Contains r) (ha : z.Contains a) :
    (scale x z).Contains ((r:ℂ)*a) := by
  simpa [CBox.Contains,scale,Complex.mul_re,Complex.mul_im] using
    And.intro (mul_mem hr ha.1) (mul_mem hr ha.2)
theorem csq_mem {z : CBox} {a : ℂ} (ha : z.Contains a) : (csq z).Contains (a^2) := by
  have hre : (a^2).re=a.re^2-a.im^2 := by simp [pow_two,Complex.mul_re]
  have him : (a^2).im=2*(a.re*a.im) := by simp [pow_two,Complex.mul_im]; ring
  exact ⟨hre ▸ sub_mem (sq_mem ha.1) (sq_mem ha.2),
    him ▸ mul_mem (show (pt 2).Contains (2:ℝ) by simpa using pt_mem 2) (mul_mem ha.1 ha.2)⟩
theorem normSq_mem {z : CBox} {a : ℂ} (h : z.Contains a) :
    (normSq z).Contains (‖a‖^2) := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simpa [normSq,pow_two] using add_mem (sq_mem h.1) (sq_mem h.2)

def unitScale : ℕ := 2^44

def sqrtCandidate (q : ℚ) : ℚ :=
  (Nat.sqrt (⌊q*(unitScale:ℚ)^2⌋.toNat) : ℚ) / (unitScale:ℚ)

/-- Rational bounds on the complex modulus. Square comparison certifies each
rounded endpoint independently of the method used to propose it. -/
def mag (z : CBox) : Box :=
  let X := normSq z
  let l := sqrtCandidate X.lo
  let u := sqrtCandidate X.hi + 1 / (unitScale:ℚ)
  ⟨if 0 ≤ l ∧ l^2 ≤ X.lo then l else 0,
   if 0 ≤ u ∧ X.hi ≤ u^2 then u else 1+max 0 X.hi⟩

theorem mag_mem {z : CBox} {a : ℂ} (ha : z.Contains a) : (mag z).Contains ‖a‖ := by
  have hh := normSq_mem ha
  dsimp only [mag,Interval.Contains] at *
  constructor
  · split_ifs with h
    · have hs : ((sqrtCandidate (normSq z).lo : ℚ):ℝ)^2 ≤ ((normSq z).lo:ℝ) := by exact_mod_cast h.2
      nlinarith only [hs,hh.1,norm_nonneg a,sq_nonneg (‖a‖-↑(sqrtCandidate (normSq z).lo))]
    · simp
  · split_ifs with h
    · have hs := hh.2.trans (show ((normSq z).hi:ℝ) ≤
        (((sqrtCandidate (normSq z).hi + 1 / (unitScale:ℚ):ℚ):ℝ))^2 by exact_mod_cast h.2)
      have hp : (0:ℝ) ≤ ((sqrtCandidate (normSq z).hi + 1/(unitScale:ℚ):ℚ):ℝ) := by exact_mod_cast h.1
      exact (sq_le_sq₀ (norm_nonneg a) hp).mp hs
    · push_cast
      have hm := le_max_right (0:ℝ) ((normSq z).hi:ℝ)
      nlinarith only [hm,hh.2,sq_nonneg (‖a‖-1)]

end I

end Borcea.QuarticEndpoint
