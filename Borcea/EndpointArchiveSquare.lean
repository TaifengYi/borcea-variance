import Borcea.EndpointArchiveSymbol
import Borcea.QuarticIntervals

namespace Borcea.ArchiveSymbol

/-- Fixed-point units for the real and trigonometric coefficients. -/
def scale : ℤ := 10^10

structure Ival where
  lo : ℤ
  hi : ℤ
deriving Repr

def Ival.Mem (a : Ival) (x : ℝ) : Prop := a.lo≤x ∧ x≤a.hi

def Ival.point (q : ℤ) : Ival := ⟨q,q⟩

def Ival.shift (a : Ival) (s : ℤ) : Ival := ⟨a.lo+s,a.hi+s⟩

def Ival.mul (a b : Ival) : Ival :=
  let u := a.lo*b.lo
  let v := a.lo*b.hi
  let w := a.hi*b.lo
  let t := a.hi*b.hi
  ⟨min (min u v) (min w t)/scale, -((-max (max u v) (max w t))/scale)⟩

theorem floor_mul_le (a s : ℤ) (hs : 0<s) : ((a/s:ℤ):ℝ)*(s:ℝ)≤(a:ℝ) := by
  exact_mod_cast Int.ediv_mul_le a hs.ne'

theorem point_mem (q : ℤ) : (Ival.point q).Mem (q:ℝ) := ⟨le_rfl,le_rfl⟩

theorem Ival.shift_mem {a : Ival} {x : ℝ} (ha : a.Mem x) (s : ℤ) :
    (a.shift s).Mem (x+s) := by
  simpa [shift,Mem] using And.intro (add_le_add_right ha.1 (s:ℝ)) (add_le_add_right ha.2 (s:ℝ))

theorem Ival.mul_mem {a b : Ival} {x y : ℝ} (ha : a.Mem x) (hb : b.Mem y) :
    (a.mul b).Mem (x*y/(scale:ℝ)) := by
  let A : FiniteCells.Interval := ⟨a.lo,a.hi⟩
  let B : FiniteCells.Interval := ⟨b.lo,b.hi⟩
  have hm := QuarticEndpoint.I.mul_mem (x:=A) (y:=B)
    (a:=x) (b:=y) (by simpa [A,FiniteCells.Interval.Contains,Ival.Mem] using ha)
    (by simpa [B,FiniteCells.Interval.Contains,Ival.Mem] using hb)
  let l := min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))
  let h := max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))
  have hl : (l:ℝ)≤x*y := by simpa [l,A,B,QuarticEndpoint.I.mul,or_assoc] using hm.1
  have hh : x*y≤(h:ℝ) := by simpa [h,A,B,QuarticEndpoint.I.mul,or_assoc] using hm.2
  have hs : 0<(scale:ℝ) := by norm_num [scale]
  refine ⟨(le_div_iff₀ hs).mpr ((floor_mul_le l scale (by decide)).trans hl),?_⟩
  apply (div_le_iff₀ hs).mpr
  have hu := floor_mul_le (-h) scale (by decide)
  change x*y≤((-((-h)/scale):ℤ):ℝ)*(scale:ℝ)
  push_cast at hu ⊢
  linarith only [hu,hh]

noncomputable def evalI (z : ℂ) : List ℤ → ℂ
  | [] => 0
  | a::as => (a:ℂ)+z*evalI z as

noncomputable def evalR (z : ℂ) : List ℝ → ℂ
  | [] => 0
  | a::as => (a:ℂ)+z*evalR z as

def addCoeffs : List ℤ → List ℤ → List ℤ
  | [],bs => bs
  | as,[] => as
  | a::as,b::bs => (a+b)::addCoeffs as bs

/-- Coefficients whose real trigonometric polynomial equals the squared modulus
of the polynomial with real coefficient vector v, on the unit circle. -/
def gram : List ℤ → List ℤ
  | [] => []
  | a::as => addCoeffs (a*a::as.map (fun b => 2*a*b)) (gram as)

private theorem eval_add (z : ℂ) (as bs : List ℤ) :
    evalI z (addCoeffs as bs)=evalI z as+evalI z bs := by
  induction as generalizing bs with
  | nil => simp [addCoeffs,evalI]
  | cons a as ih => cases bs with
    | nil => simp [addCoeffs,evalI]
    | cons b bs => simp [addCoeffs,evalI,ih]; ring

private theorem eval_scale (z : ℂ) (n : ℤ) (as : List ℤ) :
    evalI z (as.map (fun b=>n*b))=(n:ℂ)*evalI z as := by
  induction as with
  | nil => simp [evalI]
  | cons a as ih => simp [evalI,ih]; ring

theorem gram_eval {z : ℂ} (hz : ‖z‖=1) (as : List ℤ) :
    (evalI z (gram as)).re=‖evalI z as‖^2 := by
  induction as with
  | nil => simp [gram,evalI]
  | cons a as ih =>
    rw [gram,eval_add,Complex.add_re,ih,evalI,evalI,eval_scale]
    have hs : Complex.normSq (z*evalI z as) = ‖evalI z as‖^2 := by
      rw [Complex.normSq_eq_norm_sq,norm_mul,hz,one_mul]
    rw [← Complex.normSq_eq_norm_sq ((a:ℂ)+z*evalI z as),Complex.normSq_add,hs]
    simp [Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
    ring

/-- The coefficientwise worst discrepancy from a proposed square, with any
missing high coefficients of the square interpreted as zero. -/
def tailCost : List Ival → List ℤ → ℤ
  | [],_ => 0
  | a::as,vs =>
    let v := vs.headD 0
    max (v-a.lo) (a.hi-v) + tailCost as vs.tail

private theorem eval_head (z : ℂ) (vs : List ℤ) :
    evalI z vs=((vs.headD 0:ℤ):ℂ)+z*evalI z vs.tail := by
  cases vs <;> simp [evalI]

theorem tailCost_bound {z : ℂ} (hz : ‖z‖=1) {bs : List Ival} {xs : List ℝ}
    (hb : List.Forall₂ Ival.Mem bs xs) (vs : List ℤ) (hv : vs.length≤bs.length) :
    ‖evalR z xs-evalI z vs‖ ≤ (tailCost bs vs:ℝ) := by
  induction hb generalizing vs with
  | nil =>
    have he : vs=[] := List.length_eq_zero_iff.mp (by simpa using hv)
    simp [he,evalR,evalI,tailCost]
  | @cons b x bs xs hm hms ih =>
    let v := vs.headD 0
    have h1 : |x-(v:ℝ)| ≤ (max (v-b.lo) (b.hi-v):ℤ) := by
      push_cast
      apply abs_le.mpr
      exact ⟨by linarith only [hm.1,le_max_left ((v:ℝ)-b.lo) ((b.hi:ℝ)-v)],
        by linarith only [hm.2,le_max_right ((v:ℝ)-b.lo) ((b.hi:ℝ)-v)]⟩
    have ht := ih vs.tail (by simp at hv ⊢; omega)
    rw [evalR,eval_head z vs]
    change ‖(x:ℂ)+z*evalR z xs-((v:ℂ)+z*evalI z vs.tail)‖≤_
    rw [show (x:ℂ)+z*evalR z xs-((v:ℂ)+z*evalI z vs.tail)=
        ((x-(v:ℝ):ℝ):ℂ)+z*(evalR z xs-evalI z vs.tail) by push_cast; ring]
    apply (norm_add_le _ _).trans
    rw [Complex.norm_real,Real.norm_eq_abs,norm_mul,hz,one_mul]
    exact (add_le_add h1 ht).trans_eq (by dsimp [tailCost,v]; push_cast; rfl)

/-- An integer scalar comparison certifies the real part at every angle using
the squared modulus of a single real reference polynomial. -/
theorem gram_clearance {z : ℂ} (hz : ‖z‖=1) {xs : List ℝ} {bs : List Ival}
    (hb : List.Forall₂ Ival.Mem bs xs) (v : List ℤ) (C g : ℤ)
    (hlen : (gram v).tail.length≤bs.length)
    (hgood : g ≤ C-(gram v).headD 0-tailCost bs (gram v).tail) :
    (g:ℝ) ≤ ((C:ℂ)+z*evalR z xs).re := by
  have h := tailCost_bound hz hb (gram v).tail hlen
  have hg := gram_eval hz v
  have hbound := (Complex.re_le_norm (z*(evalI z (gram v).tail-evalR z xs))).trans
    (by rw [norm_mul,hz,one_mul,norm_sub_rev])
  rw [eval_head z (gram v)] at hg
  simp only [mul_sub,Complex.sub_re] at hbound
  simp only [Complex.add_re,Complex.intCast_re] at hg ⊢
  have hh : (g:ℝ)≤(C:ℝ)-((gram v).headD 0:ℤ)-(tailCost bs (gram v).tail:ℝ) := by exact_mod_cast hgood
  linarith only [h,hbound,hg,sq_nonneg ‖evalI z v‖,hh]

end Borcea.ArchiveSymbol

