import Borcea.SmallDegreeClosure
import Borcea.QuarticFast

/-! Integer interval bounds for the quartic disk test, in coordinates scaled
by a common integer. A disk witness supplies rational enclosures of four
moduli. Squaring verifies those enclosures without computing square roots. -/
namespace Borcea.QuarticEndpoint.Grid

open Borcea.FiniteCells

structure Box where
  lo : ℤ
  hi : ℤ

def Box.val (x : Box) : Interval := ⟨x.lo,x.hi⟩
def pt (x : ℤ) : Box := ⟨x,x⟩
def add (x y : Box) : Box := ⟨x.lo+y.lo,x.hi+y.hi⟩
def sub (x y : Box) : Box := ⟨x.lo-y.hi,x.hi-y.lo⟩
def mul (x y : Box) : Box :=
  let a := x.lo*y.lo
  let b := x.lo*y.hi
  let c := x.hi*y.lo
  let d := x.hi*y.hi
  ⟨min (min a b) (min c d),max (max a b) (max c d)⟩
def sq (x : Box) : Box :=
  ⟨if 0 ≤ x.lo then x.lo*x.lo else if x.hi ≤ 0 then x.hi*x.hi else 0,
   max (x.lo*x.lo) (x.hi*x.hi)⟩
def times (n : ℤ) (x : Box) : Box := ⟨n*x.lo,n*x.hi⟩

@[simp] theorem val_pt (x : ℤ) : (pt x).val = I.pt x := rfl
@[simp] theorem val_add (x y : Box) : (add x y).val=I.add x.val y.val := by
  simp [add,I.add,Box.val]
@[simp] theorem val_sub (x y : Box) : (sub x y).val=I.sub x.val y.val := by
  simp [sub,I.sub,Box.val]
@[simp] theorem val_mul (x y : Box) : (mul x y).val=I.mul x.val y.val := by
  simp [mul,I.mul,Box.val,min_assoc,max_assoc]
@[simp] theorem val_sq (x : Box) : (sq x).val=I.sq x.val := by
  simp [sq,I.sq,Box.val,pow_two]
theorem times_mem {n : ℤ} (hn : 0 ≤ n) {x : Box} {a : ℝ} (h : x.val.Contains a) :
    (times n x).val.Contains (n*a) := by
  have hn' : 0 ≤ (n:ℝ) := by exact_mod_cast hn
  rcases h with ⟨hl,hh⟩
  constructor
  · simpa [times,Box.val] using mul_le_mul_of_nonneg_left hl hn'
  · simpa [times,Box.val] using mul_le_mul_of_nonneg_left hh hn'

structure Rectangle where
  re : Box
  im : Box
def Rectangle.val (z : Rectangle) : I.CBox := ⟨z.re.val,z.im.val⟩
def point (x y : ℤ) : Rectangle := ⟨pt x,pt y⟩
def cadd (z w : Rectangle) : Rectangle := ⟨add z.re w.re,add z.im w.im⟩
def csub (z w : Rectangle) : Rectangle := ⟨sub z.re w.re,sub z.im w.im⟩
def cmul (z w : Rectangle) : Rectangle :=
  ⟨sub (mul z.re w.re) (mul z.im w.im), add (mul z.re w.im) (mul z.im w.re)⟩
def csq (z : Rectangle) : Rectangle :=
  ⟨sub (sq z.re) (sq z.im),mul (pt 2) (mul z.re z.im)⟩
def scale (n : ℤ) (z : Rectangle) : Rectangle := ⟨times n z.re,times n z.im⟩
def normSq (z : Rectangle) : Box := add (sq z.re) (sq z.im)
@[simp] theorem val_point (x y : ℤ) : (point x y).val=I.ofRat x y := rfl
@[simp] theorem val_cadd (z w : Rectangle) : (cadd z w).val=I.cadd z.val w.val := by
  simp [cadd,I.cadd,Rectangle.val]
@[simp] theorem val_csub (z w : Rectangle) : (csub z w).val=I.csub z.val w.val := by
  simp [csub,I.csub,Rectangle.val]
@[simp] theorem val_cmul (z w : Rectangle) : (cmul z w).val=I.cmul z.val w.val := by
  simp [cmul,I.cmul,Rectangle.val]
@[simp] theorem val_csq (z : Rectangle) : (csq z).val=I.csq z.val := by
  simp [csq,I.csq,Rectangle.val]
@[simp] theorem val_normSq (z : Rectangle) : (normSq z).val=I.normSq z.val := by
  simp [normSq,I.normSq,Rectangle.val]
theorem scale_mem {n : ℤ} (hn : 0 ≤ n) {z : Rectangle} {w : ℂ} (hw : z.val.Contains w) :
    (scale n z).val.Contains ((n:ℂ)*w) := by
  have hr := times_mem hn hw.1
  have hi := times_mem hn hw.2
  simpa [Rectangle.val,scale,I.CBox.Contains,Complex.mul_re,Complex.mul_im] using And.intro hr hi
theorem point_mem (x y : ℤ) : (point x y).val.Contains (⟨x,y⟩:ℂ) := by
  simpa using I.ofRat_mem (x:ℚ) (y:ℚ)

def unit : ℤ := 17592186044416
structure Region where
  b : Rectangle
  c : Rectangle
structure Witness where
  re : ℤ
  im : ℤ
  rad : ℕ
  dist : ℕ
  err : ℕ
  slopeLo : ℕ
  slopeHi : ℕ
  absLo : ℕ
  absHi : ℕ

def Region.Contains (d : Region) (b c : ℂ) : Prop :=
  d.b.val.Contains ((unit:ℂ)*b) ∧ d.c.val.Contains ((unit:ℂ)*c)
def A (d : Region) := cadd (cadd (point unit 0) d.b) d.c
def K (d : Region) := cadd (cadd (point (unit*unit) 0) (csq d.b)) (csq d.c)
def H (d : Region) := scale (2*unit) (cmul d.b d.c)
def W (w : Witness) := point w.re w.im
def residual (d : Region) (w : Witness) :=
  csub (csub (cmul (csq (W w)) (W w)) (cmul (K d) (W w))) (H d)
def slope (d : Region) (w : Witness) := csub (scale 3 (csq (W w))) (K d)
def target (d : Region) : ℤ :=
  3*(unit*unit + (sq d.b.im).lo) + 2*((sq d.b.re).lo+(normSq d.c).lo)

def disk (d : Region) (w : Witness) : Bool :=
  let r : ℤ := w.rad
  let l : ℤ := w.slopeLo
  let h : ℤ := w.slopeHi
  let x : ℤ := w.absLo
  let y : ℤ := w.absHi
  let e : ℤ := w.err
  let p : ℤ := w.dist
  let s := normSq (slope d w)
  let z := normSq (W w)
  decide (0 < r ∧ (normSq (csub (A d) (W w))).hi ≤ p*p ∧ 3*((p+r)*(p+r)) ≤ target d ∧
    (normSq (residual d w)).hi ≤ e*e ∧ l*l ≤ s.lo ∧ s.hi ≤ h*h ∧ x*x ≤ z.lo ∧ z.hi ≤ y*y ∧
    (e+3*y*r*r+r*r*r ≤ l*r ∨ e+h*r+r*r*r ≤ 3*x*r*r ∨ e+h*r+3*y*r*r ≤ r*r*r))

private theorem abs_upper {z : Rectangle} {v : ℂ} (hv : z.val.Contains v) {h : ℕ}
    (he : (normSq z).hi ≤ (h:ℤ)*h) : ‖v‖ ≤ h := by
  have a := (I.normSq_mem hv).2
  rw [← val_normSq] at a
  change ((‖v‖)^2) ≤ (((normSq z).hi:ℚ):ℝ) at a
  push_cast at a
  apply (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg h)).mp
  exact a.trans (by exact_mod_cast (show (normSq z).hi ≤ (h:ℤ)^2 by simpa [pow_two] using he))

private theorem abs_lower {z : Rectangle} {v : ℂ} (hv : z.val.Contains v) {l : ℕ}
    (he : (l:ℤ)*l ≤ (normSq z).lo) : (l:ℝ) ≤ ‖v‖ := by
  have a := (I.normSq_mem hv).1
  rw [← val_normSq] at a
  change (((normSq z).lo:ℚ):ℝ) ≤ ‖v‖^2 at a
  push_cast at a
  apply (sq_le_sq₀ (Nat.cast_nonneg l) (norm_nonneg _)).mp
  exact le_trans (by exact_mod_cast (show (l:ℤ)^2 ≤ (normSq z).lo by simpa [pow_two] using he)) a

def Conclusion (b c : ℂ) : Prop := ∃ w : ℂ, w^3-(1+b^2+c^2)*w-2*b*c=0 ∧
  ‖1+b+c-w‖^2 ≤ 1+b.im^2+(2/3)*b.re^2+(2/3)*‖c‖^2

theorem disk_sound {d : Region} {w : Witness} {b c : ℂ} (h : d.Contains b c)
    (ok : disk d w=true) : Conclusion b c := by
  rcases h with ⟨hb,hc⟩
  simp only [disk, decide_eq_true_eq] at ok
  obtain ⟨hrad,hdist,hcont,herr,hsl,hsh,hal,hah,hterms⟩ := ok
  let S : ℝ := unit
  let B : ℂ := S*b
  let C : ℂ := S*c
  let a : ℂ := S+B+C
  let k : ℂ := (S:ℂ)^2+B^2+C^2
  let g : ℂ := 2*(S:ℂ)*(B*C)
  let v : ℂ := ⟨w.re,w.im⟩
  have hs : 0 < S := by norm_num [S,unit]
  have hb' : d.b.val.Contains B := by simpa [B,S] using hb
  have hc' : d.c.val.Contains C := by simpa [C,S] using hc
  have hw : (W w).val.Contains v := point_mem .. 
  have hS : (point unit 0).val.Contains (S:ℂ) := by
    convert point_mem unit 0 using 1
    apply Complex.ext <;> simp [S]
  have hSS : (point (unit*unit) 0).val.Contains ((S:ℂ)^2) := by
    convert point_mem (unit*unit) 0 using 1
    apply Complex.ext <;> simp [S,pow_two,Complex.mul_re,Complex.mul_im]
  have ha : (A d).val.Contains a := by
    simpa only [A,val_cadd,a] using I.cadd_mem (I.cadd_mem hS hb') hc'
  have hk : (K d).val.Contains k := by
    simpa only [K,val_cadd,val_csq,k] using I.cadd_mem
      (I.cadd_mem hSS (I.csq_mem hb')) (I.csq_mem hc')
  have hg : (H d).val.Contains g := by
    have hbc : (cmul d.b d.c).val.Contains (B*C) := by simpa using I.cmul_mem hb' hc'
    simpa [H,g,S] using scale_mem (n := 2*unit) (by decide) hbc
  have he : (residual d w).val.Contains (v^3-k*v-g) := by
    simpa only [residual,val_csub,val_cmul,val_csq,pow_succ v 2] using
      I.csub_mem (I.csub_mem (I.cmul_mem (I.csq_mem hw) hw) (I.cmul_mem hk hw)) hg
  have hl : (slope d w).val.Contains (3*v^2-k) := by
    have hs' : (csq (W w)).val.Contains (v^2) := by simpa using I.csq_mem hw
    simpa [slope] using I.csub_mem (scale_mem (n:=3) (by decide) hs') hk
  have hd : (csub (A d) (W w)).val.Contains (a-v) := by simpa using I.csub_mem ha hw
  have hd' := abs_upper hd hdist
  have he' := abs_upper he herr
  have hll := abs_lower hl hsl
  have hlh := abs_upper hl hsh
  have hwl := abs_lower hw hal
  have hwh := abs_upper hw hah
  have hr : 0 < (w.rad:ℝ) := by exact_mod_cast hrad
  have hbound : (‖a-v‖+(w.rad:ℝ))^2 ≤ (target d:ℝ)/3 := by
    apply (pow_le_pow_left₀ (by positivity : 0 ≤ ‖a-v‖+(w.rad:ℝ)) (add_le_add hd' (le_refl (w.rad:ℝ))) 2).trans
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<3),pow_two,mul_comm _ 3]
    exact_mod_cast hcont
  obtain ⟨u,hu,hau⟩ := cubic_target_of_disk k g a v w.rad ((target d:ℝ)/3) hr hbound (by
    dsimp only
    rcases hterms with H | H | H
    · left
      have hR : (w.err:ℝ)+3*w.absHi*w.rad*w.rad+w.rad*w.rad*w.rad ≤ w.slopeLo*w.rad := by exact_mod_cast H
      nlinarith only [hR,he',mul_le_mul_of_nonneg_right hwh (sq_nonneg (w.rad:ℝ)),
        mul_le_mul_of_nonneg_right hll hr.le]
    · right; left
      have hR : (w.err:ℝ)+w.slopeHi*w.rad+w.rad*w.rad*w.rad ≤ 3*w.absLo*w.rad*w.rad := by exact_mod_cast H
      nlinarith only [hR,he',mul_le_mul_of_nonneg_right hwl (sq_nonneg (w.rad:ℝ)),
        mul_le_mul_of_nonneg_right hlh hr.le]
    · right; right
      have hR : (w.err:ℝ)+w.slopeHi*w.rad+3*w.absHi*w.rad*w.rad ≤ w.rad*w.rad*w.rad := by exact_mod_cast H
      nlinarith only [hR,he',mul_le_mul_of_nonneg_right hwh (sq_nonneg (w.rad:ℝ)),
        mul_le_mul_of_nonneg_right hlh hr.le])
  refine ⟨u/(S:ℂ),?_,?_⟩
  · dsimp [k,g,B,C] at hu
    field_simp [Complex.ofReal_ne_zero.mpr hs.ne']
    linear_combination hu
  · have him := (I.sq_mem hb'.2).1
    have hre := (I.sq_mem hb'.1).1
    have hnc := (I.normSq_mem hc').1
    change ((I.sq d.b.im.val).lo:ℝ) ≤ B.im^2 at him
    change ((I.sq d.b.re.val).lo:ℝ) ≤ B.re^2 at hre
    rw [← val_sq] at him hre
    rw [← val_normSq] at hnc
    change (((sq d.b.im).lo : ℚ):ℝ) ≤ B.im^2 at him
    change (((sq d.b.re).lo : ℚ):ℝ) ≤ B.re^2 at hre
    change (((normSq d.c).lo : ℚ):ℝ) ≤ ‖C‖^2 at hnc
    push_cast at him hre hnc
    simp only [B,C,Complex.mul_im,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
      zero_mul,add_zero,sub_zero,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.le] at him hre hnc
    have eu : 1+b+c-u/(S:ℂ)=(a-u)/(S:ℂ) := by dsimp [a,B,C]; field_simp [Complex.ofReal_ne_zero.mpr hs.ne']
    rw [eu,norm_div,Complex.norm_real,Real.norm_of_nonneg hs.le,div_pow,div_le_iff₀ (sq_pos_of_pos hs)]
    apply hau.trans
    simp only [target,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
    change (3*(S*S+_)+2*(_+_))/3 ≤ _
    nlinarith only [him,hre,hnc]

end Borcea.QuarticEndpoint.Grid
