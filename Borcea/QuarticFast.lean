import Borcea.QuarticDyad
import Borcea.QuarticTree

/-! Exact dyadic implementation of the rational quartic checker. The conversion
theorems allow Lean to evaluate on integers and reuse the interval proofs. -/
namespace Borcea.QuarticEndpoint

open Borcea.FiniteCells

namespace Fast

structure RBox where
  lo : D
  hi : D
def RBox.val (x : RBox) : Interval := ⟨x.lo.val,x.hi.val⟩
def pt (n : D) : RBox := ⟨n,n⟩
def ofInt (n : ℤ) := pt (D.ofInt n)
def add (a b : RBox) : RBox := ⟨a.lo.add b.lo,a.hi.add b.hi⟩
def sub (a b : RBox) : RBox := ⟨a.lo.sub b.hi,a.hi.sub b.lo⟩
def mul (x y : RBox) : RBox :=
  let a := x.lo.mul y.lo
  let b := x.lo.mul y.hi
  let c := x.hi.mul y.lo
  let d := x.hi.mul y.hi
  ⟨(a.min b).min (c.min d),(a.max b).max (c.max d)⟩
def sq (x : RBox) : RBox :=
  let z := D.ofInt 0
  ⟨if z.le x.lo then x.lo.sq else if x.hi.le z then x.hi.sq else z,x.lo.sq.max x.hi.sq⟩

@[simp] theorem val_pt (x : D) : (pt x).val=I.pt x.val := rfl
@[simp] theorem val_ofInt (n : ℤ) : (ofInt n).val=I.pt n := by simp [ofInt]
@[simp] theorem val_add (x y : RBox) : (add x y).val=I.add x.val y.val := by simp [add,I.add,RBox.val]
@[simp] theorem val_sub (x y : RBox) : (sub x y).val=I.sub x.val y.val := by simp [sub,I.sub,RBox.val]
@[simp] theorem val_mul (x y : RBox) : (mul x y).val=I.mul x.val y.val := by simp [mul,I.mul,RBox.val]
@[simp] theorem val_sq (x : RBox) : (sq x).val=I.sq x.val := by
  unfold sq I.sq RBox.val
  simp only [D.le_eq_true,D.val_ofInt,Int.cast_zero,D.val_max,D.val_sq]
  split_ifs <;> simp

structure CBox where
  re : RBox
  im : RBox
def CBox.val (z : CBox) : I.CBox := ⟨z.re.val,z.im.val⟩
def real (x : RBox) : CBox := ⟨x,ofInt 0⟩
def point (x y : D) : CBox := ⟨pt x,pt y⟩
def cadd (z w : CBox) : CBox := ⟨add z.re w.re,add z.im w.im⟩
def csub (z w : CBox) : CBox := ⟨sub z.re w.re,sub z.im w.im⟩
def cmul (z w : CBox) : CBox :=
  ⟨sub (mul z.re w.re) (mul z.im w.im),add (mul z.re w.im) (mul z.im w.re)⟩
def csq (z : CBox) : CBox := ⟨sub (sq z.re) (sq z.im),mul (ofInt 2) (mul z.re z.im)⟩
def conj (z : CBox) : CBox := ⟨z.re,sub (ofInt 0) z.im⟩
def scale (q : RBox) (z : CBox) : CBox := ⟨mul q z.re,mul q z.im⟩
def normSq (z : CBox) : RBox := add (sq z.re) (sq z.im)
def mag (z : CBox) : RBox :=
  let X := normSq z
  let zero := D.ofInt 0
  let l := X.lo.sqrtLower
  let u := X.hi.sqrtUpper
  ⟨if zero.le l && l.sq.le X.lo then l else zero,
   if zero.le u && X.hi.le u.sq then u else (D.ofInt 1).add (zero.max X.hi)⟩

@[simp] theorem val_real (q : RBox) : (real q).val=I.real q.val := by simp [real,CBox.val,I.real]
@[simp] theorem val_point (x y : D) : (point x y).val=I.ofRat x.val y.val := rfl
@[simp] theorem val_cadd (z w : CBox) : (cadd z w).val=I.cadd z.val w.val := by simp [cadd,CBox.val,I.cadd]
@[simp] theorem val_csub (z w : CBox) : (csub z w).val=I.csub z.val w.val := by simp [csub,CBox.val,I.csub]
@[simp] theorem val_cmul (z w : CBox) : (cmul z w).val=I.cmul z.val w.val := by simp [cmul,CBox.val,I.cmul]
@[simp] theorem val_csq (z : CBox) : (csq z).val=I.csq z.val := by simp [csq,CBox.val,I.csq]
@[simp] theorem val_conj (z : CBox) : (conj z).val=I.conj z.val := by simp [conj,CBox.val,I.conj]
@[simp] theorem val_scale (q : RBox) (z : CBox) : (scale q z).val=I.scale q.val z.val := by simp [scale,CBox.val,I.scale]
@[simp] theorem val_normSq (z : CBox) : (normSq z).val=I.normSq z.val := by simp [normSq,CBox.val,I.normSq]
@[simp] theorem val_lo (x : RBox) : x.lo.val = x.val.lo := rfl
@[simp] theorem val_hi (x : RBox) : x.hi.val = x.val.hi := rfl

@[simp] theorem val_mag (z : CBox) : (mag z).val=I.mag z.val := by
  have hl : (normSq z).lo.sqrtLower.val=I.sqrtCandidate (I.normSq z.val).lo := by
    norm_num [D.val_sqrtLower,I.sqrtCandidate,I.unitScale]
  have hu : (normSq z).hi.sqrtUpper.val=I.sqrtCandidate (I.normSq z.val).hi+1/(I.unitScale:ℚ) := by
    norm_num [D.val_sqrtUpper,D.val_sqrtLower,I.sqrtCandidate,I.unitScale]
  unfold mag I.mag RBox.val
  simp only [Bool.and_eq_true,D.le_eq_true,D.val_ofInt,D.val_sq,hl,hu,
    Int.cast_zero,val_lo,val_hi,val_normSq]
  split_ifs <;> simp [hl,hu]

structure Region where
  x : RBox
  y : RBox
  u : RBox
  v : RBox
def Region.val (d : Region) : Cell := ⟨d.x.val,d.y.val,d.u.val,d.v.val⟩
def binLeft (x : RBox) : RBox := ⟨x.lo,(x.lo.add x.hi).half⟩
def binRight (x : RBox) : RBox := ⟨(x.lo.add x.hi).half,x.hi⟩
def Region.cut (d : Region) (f : RBox → RBox) : Axis → Region
  | .a => { d with x := f d.x }
  | .r => { d with y := f d.y }
  | .s => { d with u := f d.u }
  | .m => { d with v := f d.v }
@[simp] theorem val_binLeft (x : RBox) : (binLeft x).val=x.val.left := by
  simp only [binLeft,RBox.val,Interval.left,D.val_half,D.val_add]
@[simp] theorem val_binRight (x : RBox) : (binRight x).val=x.val.right := by
  simp only [binRight,RBox.val,Interval.right,D.val_half,D.val_add]
@[simp] theorem val_cutLeft (d : Region) (f : Axis) :
    (d.cut binLeft f).val=d.val.halve Interval.left f := by cases f <;> simp [Region.cut,Cell.halve,Region.val]
@[simp] theorem val_cutRight (d : Region) (f : Axis) :
    (d.cut binRight f).val=d.val.halve Interval.right f := by cases f <;> simp [Region.cut,Cell.halve,Region.val]

def B (d : Region) : CBox := ⟨d.x,d.y⟩
def C (d : Region) : CBox := ⟨d.u,d.v⟩
def one := real (ofInt 1)
def A (d : Region) := cadd (cadd one (B d)) (C d)
def K (d : Region) := cadd (cadd one (csq (B d))) (csq (C d))
def H (d : Region) := scale (ofInt 2) (cmul (B d) (C d))
def T (d : Region) := add (add (ofInt 1) (sq d.y)) (mul (pt ⟨1,1⟩) (sq d.x))
def rootD (d : Region) := scale (ofInt 2) (cmul (cmul (cadd one (B d)) (cadd one (C d))) (cadd (B d) (C d)))
def rootE (d : Region) := csub (scale (ofInt 3) (csq (A d))) (K d)
def delta (d : Region) := sub (normSq (rootD d)) (mul (sq (T d)) (T d))
def rootE1 (d : Region) := scale (T d) (csub (scale (ofInt 3) (cmul (conj (rootD d)) (A d)))
  (scale (T d) (conj (rootE d))))
def delta1 (d : Region) := sub (sq (delta d)) (normSq (rootE1 d))
def near (d : Region) := csub (B d) (point (D.ofInt 0) (D.ofInt 1))

@[simp] theorem val_B (d : Region) : (B d).val=bBox d.val := rfl
@[simp] theorem val_C (d : Region) : (C d).val=cBox d.val := rfl
@[simp] theorem val_one : one.val=oneBox := by simp [one,oneBox]
@[simp] theorem val_A (d : Region) : (A d).val=αBox d.val := by simp [A,αBox]
@[simp] theorem val_K (d : Region) : (K d).val=kBox d.val := by simp [K,kBox]
@[simp] theorem val_H (d : Region) : (H d).val=hBox d.val := by simp [H,hBox]
@[simp] theorem val_T (d : Region) : (T d).val=tBox d.val := by
  simp [T,tBox,Region.val,D.val]
@[simp] theorem val_rootD (d : Region) : (rootD d).val=dBox d.val := by simp [rootD,dBox]
@[simp] theorem val_rootE (d : Region) : (rootE d).val=eBox d.val := by simp [rootE,eBox]
@[simp] theorem val_delta (d : Region) : (delta d).val=deltaBox d.val := by simp [delta,deltaBox]
@[simp] theorem val_rootE1 (d : Region) : (rootE1 d).val=eOneBox d.val := by simp [rootE1,eOneBox]
@[simp] theorem val_delta1 (d : Region) : (delta1 d).val=deltaOneBox d.val := by simp [delta1,deltaOneBox]
@[simp] theorem val_near (d : Region) : (near d).val=nearBox d.val := by simp [near,nearBox]

def fcheck (d : Region) : Filter → Bool
  | .outside => (D.ofInt 1).lt (normSq (B d)).lo || (D.ofInt 1).lt (normSq (C d)).lo ||
      (sq d.y).hi.lt (sq d.v).lo
  | .localSquare => (normSq (near d)).hi.le ⟨1,18⟩ && (normSq (C d)).hi.le ⟨1,22⟩
  | .product => (delta d).hi.le (D.ofInt 0)
  | .schur => (delta1 d).hi.le (D.ofInt 0)

theorem fcheck_eq (d : Region) (f : Filter) : fcheck d f = filterCheck d.val f := by
  apply Bool.eq_iff_iff.mpr
  cases f <;> (conv_rhs => unfold filterCheck; rw [decide_eq_true_eq]) <;>
    simp only [fcheck,Bool.or_eq_true,Bool.and_eq_true,
    D.lt_eq_true,D.le_eq_true,val_hi,val_lo,val_normSq,val_sq,val_B,val_C,
    val_delta,val_delta1,val_near,D.val_ofInt,Int.cast_zero,Int.cast_one,
    or_assoc] <;> first | rfl | norm_num [D.val]

def Z (x y : Int) := point ⟨x,32⟩ ⟨y,32⟩
def diskEval (d : Region) (x y : Int) (rad : Nat) : Bool :=
  let z := Z x y
  let r : D := ⟨rad,32⟩
  let dist := (mag (csub (A d) z)).hi
  let err := (mag (csub (csub (cmul (csq z) z) (cmul (K d) z)) (H d))).hi
  let L := mag (csub (scale (ofInt 3) (csq z)) (K d))
  let Q := mag z
  let cubic := r.sq.mul r
  let lu := L.hi.mul r
  let qu := ((D.ofInt 3).mul Q.hi).mul r.sq
  (D.ofInt 0).lt r && (dist.add r).sq.le (T d).lo &&
    (((err.add qu).add cubic).le (L.lo.mul r) ||
     ((err.add lu).add cubic).le (((D.ofInt 3).mul Q.lo).mul r.sq) ||
     ((err.add lu).add qu).le cubic)

@[simp] theorem val_Z (x y : Int) (n : Nat) : (Z x y).val=rootCenter (gridWitness x y n) := by
  norm_num [Z,point,CBox.val,rootCenter,gridWitness,I.ofRat,D.val]

theorem diskEval_eq (d : Region) (x y : Int) (r : Nat) : diskEval d x y r =
    diskCheck d.val (gridWitness x y r) := by
  apply Bool.eq_iff_iff.mpr
  have hz : (Z x y).val=rootCenter (gridWitness x y r) := val_Z x y r
  have hr : (D.mk (r:ℤ) 32).val=(gridWitness x y r).radius := by norm_num [D.val,gridWitness]
  conv_rhs => unfold diskCheck; rw [decide_eq_true_eq]
  simp only [diskEval,Bool.and_eq_true,Bool.or_eq_true,D.le_eq_true,D.lt_eq_true,
    D.val_ofInt,D.val_add,D.val_mul,D.val_sq,hr,val_hi,val_lo,val_mag,
    val_cmul,val_csq,val_csub,val_scale,val_ofInt,val_K,val_H,val_A,val_T,hz,
    Int.cast_zero,Int.cast_ofNat,distBox,errBox,slopeBox,quadBox]
  simp only [pow_succ (gridWitness x y r).radius 2,and_assoc,or_assoc]

def check : Cover → Region → Bool
  | .filter f,d => fcheck d f
  | .disk x y r,d => diskEval d x y r
  | .split f l h,d => check l (d.cut binLeft f) && check h (d.cut binRight f)

theorem check_eq (t : Cover) (d : Region) : check t d=t.check d.val := by
  induction t generalizing d with
  | filter f => exact fcheck_eq d f
  | disk x y r => exact diskEval_eq d x y r
  | split f l h il ih => simp [check,Cover.check,il,ih]

theorem sound (t : Cover) (d : Region) (h : check t d = true) : Valid d.val :=
  t.sound _ ((check_eq t d).symm.trans h)

end Fast
end Borcea.QuarticEndpoint
