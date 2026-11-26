import Borcea.Quartic
import Borcea.Counterexample
import Borcea.SchurDisk
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.CubicDiscriminant

/-! The four Hadamard coordinates reduce an unrestricted marked quartic to a
depressed cubic, with no extremizer or genericity assumption. Pairing opposite
differences gives the radius used in the finite disk test. The local argument
estimates all three critical points simultaneously from their Vieta identities.
-/

namespace Borcea.QuarticEndpoint

open scoped ComplexConjugate

private lemma scalar_pow32 (x : ℝ) (hx : 0 ≤ x) :
    x ^ (3/2 : ℝ) = (Real.sqrt x)^3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (x^(1/2:ℝ)) 3, ← Real.rpow_mul hx]
  norm_num

private lemma fourth_power_gap (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (3*x^4+2*x^2*y^2+3*y^4)^3 ≤ 32*(x^3+y^3)^4 := by
  have cert : 32*(x^3+y^3)^4 - (3*x^4+2*x^2*y^2+3*y^4)^3 =
      (x-y)^4*(2*(x^4-x^2*y^2)^2+2*(y^4-x^2*y^2)^2+
        3*x^8+3*y^8+26*x^4*y^4+20*x^7*y+20*x*y^7+12*x^5*y^3+12*x^3*y^5) := by ring
  rw [← sub_nonneg, cert]
  positivity

/-- The two-point lower bound for the 3/2 mean, with a squared input radius. -/
theorem pair32 {r X Y : ℝ} (hr : 0 ≤ r) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h : r^2 ≤ (3*X^2+2*X*Y+3*Y^2)/8) :
    r^(3/2 : ℝ) ≤ (X^(3/2 : ℝ)+Y^(3/2 : ℝ))/2 := by
  let x := Real.sqrt X
  let y := Real.sqrt Y
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hsx : x^2=X := Real.sq_sqrt hX
  have hsy : y^2=Y := Real.sq_sqrt hY
  have hh : r^2 ≤ (3*x^4+2*x^2*y^2+3*y^4)/8 := by rw [← hsx, ← hsy] at h; linarith
  have hc := pow_le_pow_left₀ (sq_nonneg r) hh 3
  have h4 := fourth_power_gap x y hx hy
  have hk : (r^(3/2 : ℝ))^4=r^6 := by
    rw [← Real.rpow_natCast (r ^ _) 4, ← Real.rpow_mul hr]
    norm_num
  rw [scalar_pow32 X hX, scalar_pow32 Y hY]
  change _ ≤ (x^3+y^3)/2
  by_contra! hbad
  have hbad' := pow_lt_pow_left₀ hbad (show 0 ≤ (x^3+y^3)/2 by positivity) (by decide : 4 ≠ 0)
  rw [hk] at hbad'
  linarith only [hc,h4,hbad']

private lemma midpoint_bound (z w h : ℂ) :
    (dist z w/2)^(3/2 : ℝ) ≤ (dist z h^(3/2 : ℝ)+dist w h^(3/2 : ℝ))/2 := by
  have ht := dist_triangle z h w
  rw [dist_comm h w] at ht
  have hc := (convexOn_rpow (by norm_num : (1:ℝ) ≤ 3/2)).2
    (Set.mem_Ici.mpr (dist_nonneg (x:=z) (y:=h)))
    (Set.mem_Ici.mpr (dist_nonneg (x:=w) (y:=h)))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at hc
  convert! (Real.rpow_le_rpow (by positivity : 0 ≤ dist z w/2)
    (show dist z w/2 ≤ (1/2)*dist z h+(1/2)*dist w h by linarith) (by norm_num : (0:ℝ)≤3/2)).trans hc using 1
  ring

/-- Centered Hadamard coordinates for an ordered quartic. -/
def roots (a b c : ℂ) : Fin 4 → ℂ :=
  ![a+b+c,a-b-c,-a+b-c,-a-b+c]

theorem derivative_at (a b c w : ℂ) :
    (rootPoly (roots a b c)).derivative.eval w =
      4*(w^3-(a^2+b^2+c^2)*w-2*a*b*c) := by
  simp [roots, rootPoly, Fin.prod_univ_succ, Polynomial.derivative_mul]
  ring

private lemma pair_lower_aux (b : ℂ) :
    1+b.im^2+b.re^2/2 ≤
      (3*‖(1:ℂ)+b‖^2+2*‖(1:ℂ)+b‖*‖(1:ℂ)-b‖+3*‖(1:ℂ)-b‖^2)/8 := by
  have hxy : 1-b.re^2+b.im^2 ≤ ‖(1:ℂ)+b‖*‖(1:ℂ)-b‖ := by
    rw [← norm_mul, show ((1:ℂ)+b)*(1-b)=1-b*b by ring]
    have he := Complex.re_le_norm (1-b*b)
    simp only [Complex.sub_re,Complex.one_re,Complex.mul_re] at he
    linarith
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,zero_add,zero_sub]
  linarith

/-- The trial center drops out of the sufficient disk test. The polynomial
radius comes from pairing the first and fourth roots and the middle two roots. -/
theorem marked_of_disk {b c w : ℂ}
    (hw : w^3-(1+b^2+c^2)*w-2*b*c=0)
    (hr : ‖1+b+c-w‖^2 ≤ 1+b.im^2+b.re^2/2) :
    MarkedBound (3/2) (roots 1 b c) 0 := by
  intro h
  refine ⟨w, ?_, ?_⟩
  · rw [derivative_at]
    simpa using hw
  let z := roots 1 b c
  have hd (u v : ℂ) : dist u v = ‖u-v‖ := dist_eq_norm _ _
  have h03 : dist (z 0) (z 3)/2=‖(1:ℂ)+b‖ := by
    rw [hd, show z 0-z 3=2*(1+b) by change (1+b+c)-(-1-b+c)=2*(1+b); ring,norm_mul]
    norm_num
  have h12 : dist (z 1) (z 2)/2=‖(1:ℂ)-b‖ := by
    rw [hd, show z 1-z 2=2*(1-b) by change (1-b-c)-(-1+b-c)=2*(1-b); ring,norm_mul]
    norm_num
  have t1 := midpoint_bound (z 0) (z 3) h
  have t2 := midpoint_bound (z 1) (z 2) h
  rw [h03] at t1
  rw [h12] at t2
  have hp := pair32 (norm_nonneg _) (norm_nonneg (1+b)) (norm_nonneg (1-b))
    (hr.trans (pair_lower_aux b))
  have hsum (f : Fin 4 → ℝ) : (∑ i, f i) = f 0+f 1+f 2+f 3 := by
    simp [Fin.sum_univ_succ]
    ring
  rw [hsum, dist_eq_norm (roots 1 b c 0) w]
  change ‖1+b+c-w‖^(3/2:ℝ) ≤
    (dist (z 0) h^(3/2:ℝ)+dist (z 1) h^(3/2:ℝ)+dist (z 2) h^(3/2:ℝ)+dist (z 3) h^(3/2:ℝ))/4
  linarith

private lemma cubic_roots (K D : ℂ) : ∃ l m n : ℂ,
    (l^3-K*l-D=0 ∧ m^3-K*m-D=0 ∧ n^3-K*n-D=0) ∧
    l+m+n=0 ∧ l^2+m^2+n^2=2*K ∧ l*m*n=D := by
  let P : Cubic ℂ := ⟨1,0,-K,-D⟩
  let φ := RingHom.id ℂ
  have ha : P.a ≠ 0 := one_ne_zero
  have hcard := (Cubic.splits_iff_card_roots (φ:=φ) ha).mp (IsAlgClosed.splits _)
  obtain ⟨l,m,n,hs⟩ := Multiset.card_eq_three.mp hcard
  have hz := Cubic.b_eq_three_roots ha hs
  have hp := Cubic.c_eq_three_roots ha hs
  have hd := Cubic.d_eq_three_roots ha hs
  simp [P,φ] at hz hp hd
  have fac (t : ℂ) : t^3-K*t-D = (t-l)*(t-m)*(t-n) := by
    linear_combination t^2*hz + t*hp - hd
  refine ⟨l,m,n,⟨by simp [fac],by simp [fac],by simp [fac]⟩,?_,?_,?_⟩
  · linear_combination hz
  · linear_combination (l+m+n)*hz+2*hp
  · linear_combination -hd

private def dot (a b : ℂ) : ℝ := (a * (star b)).re

private lemma dot_le (a b : ℂ) : dot a b ≤ ‖a‖*‖b‖ := by
  calc
    _ ≤ ‖a * star b‖ := Complex.re_le_norm _
    _ = _ := by simp

private lemma shifted_sq (a w : ℂ) : ‖a-w‖^2=‖a‖^2-2*dot a w+‖w‖^2 := by
  simp [dot, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re]
  ring

private lemma projection_sq (w : ℂ) : (w.re+w.im)^2=‖w‖^2+(w^2).im := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [pow_two, Complex.mul_im]
  ring

private lemma norm_sum_three (u v w : ℂ) : ‖u+v+w‖ ≤ ‖u‖+‖v‖+‖w‖ :=
  (norm_add_le _ _).trans (add_le_add_left (norm_add_le u v) _)

/-- The equality neighborhood is closed analytically, including the regular
square itself. The constants coincide with the local branch of the box cover. -/
theorem near_square {b c : ℂ} (hb : ‖b‖ ≤ 1) (hbi : ‖b-Complex.I‖ ≤ 1/512)
    (hc : ‖c‖ ≤ 1/2048) :
    ∃ w : ℂ, w^3-(1+b^2+c^2)*w-2*b*c=0 ∧
      ‖1+b+c-w‖^2 ≤ 1+b.im^2+b.re^2/2 := by
  let K : ℂ := 1+b^2+c^2
  let α : ℂ := 1+b+c
  let γ : ℂ := 1+Complex.I
  let T := 1+b.im^2+b.re^2/2
  let V := ‖α‖^2-T
  have hbn := norm_nonneg b
  have hcn := norm_nonneg c
  have hen := norm_nonneg (b-Complex.I)
  have hbmin : 15/16 ≤ ‖b‖ := by
    have H := norm_sub_le b (b-Complex.I)
    rw [show b-(b-Complex.I)=Complex.I by ring, Complex.norm_I] at H
    linarith
  have hplus : 31/16 ≤ ‖b+Complex.I‖ := by
    have H := norm_sub_le (b+Complex.I) (b-Complex.I)
    rw [show b+Complex.I-(b-Complex.I)=2*Complex.I by ring,norm_mul,Complex.norm_I] at H
    norm_num at H
    linarith
  have hsum : ‖b+Complex.I‖ ≤ 2 := by
    have H := norm_add_le b Complex.I
    rw [Complex.norm_I] at H; linarith
  have hfact : (b-Complex.I)*(b+Complex.I)=1+b^2 := by
    linear_combination -Complex.I_sq
  have hquad : ‖K‖ ≤ ‖b-Complex.I‖*‖b+Complex.I‖+‖c‖^2 := by
    calc
      ‖K‖ = ‖(b-Complex.I)*(b+Complex.I)+c^2‖ := by rw [hfact]
      _ ≤ ‖(b-Complex.I)*(b+Complex.I)‖ + ‖c^2‖ := norm_add_le .. 
      _ = _ := by rw [norm_mul,norm_pow]
  have hcsmall := pow_le_pow_left₀ hcn hc 2
  have hKmax : ‖K‖ ≤ 1/240 := by
    linarith [mul_le_mul hbi hsum (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/512)]
  obtain ⟨l,m,n,⟨hl,hm,hn⟩,hzero,hsq,hprod⟩ := cubic_roots K (2*b*c)
  have small {w : ℂ} (hw : w^3-K*w-2*b*c=0) : ‖w‖ ≤ 1/8 := by
    have H := norm_add_le (K*w) (2*b*c)
    rw [← show w^3=K*w+2*b*c by linear_combination hw,norm_pow,norm_mul,norm_mul,norm_mul] at H
    norm_num at H
    by_contra! hbad
    have hs := pow_le_pow_left₀ (show (0:ℝ) ≤ 1/8 by norm_num) hbad.le 2
    have h := mul_le_mul_of_nonneg_right hs (norm_nonneg w)
    nlinarith only [H,hbad,h,mul_le_mul_of_nonneg_right hKmax (norm_nonneg w),
      mul_le_mul hb hc hcn zero_le_one]
  let S := ‖l‖^2+‖m‖^2+‖n‖^2
  have hs0 : 0 ≤ S := by dsimp [S]; positivity
  have hsmax : S ≤ 3/64 := by
    dsimp [S]
    linarith [pow_le_pow_left₀ (norm_nonneg _) (small hl) 2,
      pow_le_pow_left₀ (norm_nonneg _) (small hm) 2,pow_le_pow_left₀ (norm_nonneg _) (small hn) 2]
  have hKr : 2*‖K‖ ≤ S := by
    have H := norm_sum_three (l^2) (m^2) (n^2)
    rw [hsq, norm_mul] at H
    norm_num [norm_pow] at H
    exact H
  have hcS : ‖c‖ ≤ S/45 := by
    have H := congrArg norm hprod
    simp only [norm_mul, Complex.norm_ofNat] at H
    have hmul : ‖l‖*‖m‖*‖n‖ ≤ S/24 := by
      dsimp [S]
      nlinarith only [
        mul_le_mul_of_nonneg_right (small hl) (mul_nonneg (norm_nonneg m) (norm_nonneg n)),
        mul_le_mul_of_nonneg_right (small hm) (mul_nonneg (norm_nonneg l) (norm_nonneg n)),
        mul_le_mul_of_nonneg_right (small hn) (mul_nonneg (norm_nonneg m) (norm_nonneg l)),
        sq_nonneg (‖l‖-‖m‖),sq_nonneg (‖m‖-‖n‖),sq_nonneg (‖n‖-‖l‖)]
    nlinarith only [H,hmul,mul_le_mul_of_nonneg_right hbmin hcn]
  have heS : ‖b-Complex.I‖ ≤ S/3 := by
    have H := norm_sub_le K (c^2)
    rw [show K-c^2=(b-Complex.I)*(b+Complex.I) by rw [hfact]; dsimp [K]; ring,
      norm_mul,norm_pow] at H
    nlinarith only [H,mul_le_mul_of_nonneg_left hplus hen,hKr,hcS,
      mul_le_mul_of_nonneg_right hc hcn, hcn]
  have hxabs : |b.re| ≤ ‖b-Complex.I‖ := by simpa using Complex.abs_re_le_norm (b-Complex.I)
  have hxsq : b.re^2 ≤ ‖b-Complex.I‖^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hxabs 2
  have hα : ‖α-γ‖ ≤ S/2 := by
    rw [show α-γ=b-Complex.I+c by dsimp [α,γ]; ring]
    linarith [norm_add_le (b-Complex.I) c]
  have hV : V ≤ 2*b.re+S/10 := by
    have Hid : V = 2*b.re+b.re^2/2+2*dot (1+b) c+‖c‖^2 := by
      dsimp [V,α,T,dot]
      simp [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re]
      ring
    have hb' : ‖1+b‖ ≤ 2 := by
      have ht := norm_add_le (1:ℂ) b
      rw [norm_one] at ht
      linarith
    rw [Hid]
    nlinarith only [hxsq,mul_le_mul_of_nonneg_right hbi hen,heS,hcS,
      (dot_le (1+b) c).trans (mul_le_mul_of_nonneg_right hb' hcn),
      mul_le_mul_of_nonneg_right hc hcn]
  by_contra! hbad
  have fail {w : ℂ} (hw : w^3-K*w-2*b*c=0) : 2*dot α w < V+‖w‖^2 := by
    have h := hbad w hw
    change T < ‖α-w‖^2 at h
    rw [shifted_sq] at h
    dsimp [V]
    linarith
  let L := fun w : ℂ => w.re+w.im
  have proj {w : ℂ} (hw : w^3-K*w-2*b*c=0) (hwS : ‖w‖^2 ≤ S) :
      L w ≤ (V+S)/2 + S/16 := by
    have Hid : L w = dot α w+dot (γ-α) w := by
      dsimp [L,dot,γ]
      rw [← Complex.add_re,← add_mul,add_sub_cancel]
      simp [Complex.mul_re]
    have hr := dot_le (γ-α) w
    rw [norm_sub_rev γ α] at hr
    have hp := mul_le_mul hα (small hw) (norm_nonneg _) (by positivity : 0≤S/2)
    rw [Hid]
    linarith [fail hw]
  have hsumL : L l+L m+L n=0 := by
    have h1:= congrArg Complex.re hzero
    have h2:= congrArg Complex.im hzero
    simp at h1 h2
    dsimp [L]; linarith only [h1,h2]
  have hlL := proj hl (show ‖l‖^2 ≤ S by dsimp [S]; nlinarith [sq_nonneg ‖m‖,sq_nonneg ‖n‖])
  have hmL := proj hm (show ‖m‖^2 ≤ S by dsimp [S]; nlinarith [sq_nonneg ‖l‖,sq_nonneg ‖n‖])
  have hnL := proj hn (show ‖n‖^2 ≤ S by dsimp [S]; nlinarith [sq_nonneg ‖l‖,sq_nonneg ‖m‖])
  have allsq (A : ℝ) (hA : (V+S)/2+S/16 ≤ A) : (L l)^2+(L m)^2+(L n)^2 ≤ 6*A^2 := by
    have sqL (x : ℝ) (hi : x ≤ A) (hlo : 0 ≤ x+2*A) : x^2 ≤ 2*A^2-A*x := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hi) hlo]
    nlinarith only [sqL _ (hlL.trans hA) (by linarith),sqL _ (hmL.trans hA) (by linarith),
      sqL _ (hnL.trans hA) (by linarith),congrArg (A*·) hsumL]
  have hLsum : (L l)^2+(L m)^2+(L n)^2 ≤ 9/32*S := by
    have hx := (le_abs_self b.re).trans (hxabs.trans heS)
    nlinarith only [allsq S (by linarith),mul_le_mul_of_nonneg_right hsmax hs0]
  have him := congrArg Complex.im hsq
  change (l^2+m^2+n^2).im = (2*(1+b^2+c^2)).im at him
  simp [Complex.mul_im,pow_two] at him
  have hci : |(c^2).im| ≤ ‖c‖^2 := (Complex.abs_im_le_norm (c^2)).trans_eq (norm_pow c 2)
  have hproj : (L l)^2+(L m)^2+(L n)^2=S+4*b.re*b.im+2*(c^2).im := by
    dsimp [L,S]
    rw [projection_sq,projection_sq,projection_sq]
    simp only [pow_two, Complex.mul_im] at *
    linarith only [him]
  have hxy : 4*b.re*b.im ≤ -(7/10)*S := by
    have hcneg := (abs_le.mp hci).1
    nlinarith only [hLsum,hproj,hcneg,mul_le_mul_of_nonneg_right hc hcn,hcS,hs0]
  have hy : 0 < b.im := by
    have hi := Complex.abs_im_le_norm (b-Complex.I)
    simp only [Complex.sub_im,Complex.I_im] at hi
    linarith [(abs_le.mp hi).1]
  have hx : b.re ≤ 0 := by
    by_contra! hx
    nlinarith only [hxy,hs0,mul_pos hx hy]
  have himle := (Complex.im_le_norm b).trans hb
  have hV' : V ≤ -S/4 := by
    nlinarith only [hV,hxy,mul_le_mul_of_nonpos_left himle hx]
  have hLsharp : (L l)^2+(L m)^2+(L n)^2 ≤ S/16 := by
    nlinarith only [allsq (7/16*S) (by linarith),mul_le_mul_of_nonneg_right hsmax hs0,hs0]
  have hxy' : 4*b.re*b.im ≤ -(9/10)*S := by
    nlinarith only [hLsharp,hproj,(abs_le.mp hci).1,mul_le_mul_of_nonneg_right hc hcn,hcS,hs0]
  have hsumdot : dot α l + dot α m + dot α n = 0 := by
    unfold dot
    rw [← Complex.add_re,← Complex.add_re,← mul_add,← mul_add,← star_add,← star_add,hzero]
    simp
  have H : 0 < 3*V+S := by dsimp [S]; linarith only [fail hl,fail hm,fail hn,hsumdot]
  nlinarith only [H,hV,hxy',mul_le_mul_of_nonpos_left himle hx,hs0]

/-- The remaining compact four-real-variable disk statement, in the coordinate
order used by the dyadic cover. -/
def BoxDisk : Prop := ∀ b c : ℂ, ‖b‖ ≤ 1 → ‖c‖ ≤ 1 → |c.im| ≤ b.im →
    ∃ w : ℂ, w^3-(1+b^2+c^2)*w-2*b*c=0 ∧ ‖1+b+c-w‖^2 ≤ 1+b.im^2+b.re^2/2

/-- First two Schur inequalities in the real-algebraic form used by the
dyadic cells. The square root of the pairing radius cancels from both tests. -/
theorem schur_of_disk_failure (b c : ℂ)
    (h : ¬ ∃ w : ℂ, w^3-(1+b^2+c^2)*w-2*b*c=0 ∧ ‖1+b+c-w‖^2 ≤ 1+b.im^2+b.re^2/2) :
    let α := 1+b+c
    let T := 1+b.im^2+b.re^2/2
    let D := 2*(1+b)*(1+c)*(b+c)
    let E := 3*α^2-(1+b^2+c^2)
    let δ := ‖D‖^2-T^3
    let E₁ : ℂ := T*(3*conj D*α-T*conj E)
    0 < δ ∧ 0 < δ^2-‖E₁‖^2 := by
  let α := 1+b+c
  let T := 1+b.im^2+b.re^2/2
  let D := 2*(1+b)*(1+c)*(b+c)
  let K := 1+b^2+c^2
  let E := 3*α^2-K
  let r := Real.sqrt T
  have ht : 0 ≤ T := by unfold T; positivity
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2=T := Real.sq_sqrt ht
  have hs := (cubic_schur_cohn_iff D (-(r:ℂ)*E) (3*α*(r:ℂ)^2) (-(r:ℂ)^3)).mp (by
    intro z hz hzero
    apply h
    refine ⟨α-r*z,?_,?_⟩
    · change (α-r*z)^3-K*(α-r*z)-2*b*c=0
      dsimp [E,D,α,K] at hzero ⊢
      linear_combination hzero
    · change ‖α-(α-r*z)‖^2 ≤ T
      rw [sub_sub_cancel, norm_mul, Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg hr,← hr2]
      exact pow_le_pow_left₀ (mul_nonneg hr (norm_nonneg z)) (by simpa using mul_le_mul_of_nonneg_left hz hr) 2)
  have hreal : ‖(-(r:ℂ)^3)‖^2=T^3 := by
    rw [norm_neg,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,← hr2]
    ring
  have hrC : (r:ℂ)^2=(T:ℂ) := by exact_mod_cast hr2
  have hE : conj D*(3*α*(r:ℂ)^2)-(-(r:ℂ)^3)*conj (-(r:ℂ)*E) =
      T*(3*conj D*α-T*conj E) := by
    simp only [map_mul,map_neg,Complex.conj_ofReal]
    linear_combination (3*conj D*α - ((r:ℂ)^2+T)*conj E)*hrC
  change 0 < ‖D‖^2-T^3 ∧ 0 < (‖D‖^2-T^3)^2-‖(T:ℂ)*(3*conj D*α-T*conj E)‖^2
  exact ⟨by simpa only [hreal] using hs.1, by simpa only [hreal,hE] using hs.2.1⟩

private lemma reindex {n : ℕ} (z : Fin n → ℂ) (e : Equiv.Perm (Fin n))
    (i : Fin n) (p : ℝ) : MarkedBound p (z ∘ e) i ↔ MarkedBound p z (e i) := by
  have hpoly : rootPoly (z ∘ e) = rootPoly z :=
    Equiv.prod_comp e (fun j => Polynomial.X-Polynomial.C (z j))
  have hsum (h : ℂ) : (∑ j, dist (z (e j)) h ^ p) = ∑ j, dist (z j) h ^ p :=
    Equiv.sum_comp e (fun j => dist (z j) h ^ p)
  unfold MarkedBound
  simp only [hpoly, Function.comp_apply, hsum]

private lemma affine {n : ℕ} {p : ℝ} {z : Fin n → ℂ} {i : Fin n} (h : MarkedBound p z i)
    (k s : ℂ) (hk : k ≠ 0) : MarkedBound p (fun j => k*(z j-s)) i := by
  intro t
  let t' := t/k+s
  have ht : k*(t'-s)=t := by dsimp [t']; field_simp; ring
  have ds (a b : ℂ) : dist (k*(a-s)) (k*(b-s)) = ‖k‖*dist a b := by
    rw [dist_eq_norm, dist_eq_norm,← mul_sub, sub_sub_sub_cancel_right, norm_mul]
  obtain ⟨w, hw, hd⟩ := h t'
  refine ⟨k*(w-s),?_,?_⟩
  · rw [derivative_eval_affine,hw,mul_zero]
  · rw [← ht]
    simp only [ds,Real.mul_rpow (norm_nonneg k) dist_nonneg,← Finset.mul_sum]
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hd (Real.rpow_nonneg (norm_nonneg k) p)

private lemma swap_ab {p : ℝ} (a b c : ℂ) (h : MarkedBound p (roots b a c) 0) :
    MarkedBound p (roots a b c) 0 := by
  let e := Equiv.swap (1 : Fin 4) 2
  have he : roots a b c ∘ e = roots b a c := by
    funext i; fin_cases i <;> simp +decide [roots,e,Equiv.swap_apply_def] <;> ring
  have hr : MarkedBound p (roots a b c ∘ e) 0 := by rwa [he]
  simpa [e,Equiv.swap_apply_def] using (reindex (roots a b c) e 0 p).mp hr

private lemma swap_bc {p : ℝ} (a b c : ℂ) (h : MarkedBound p (roots a c b) 0) :
    MarkedBound p (roots a b c) 0 := by
  let e := Equiv.swap (2 : Fin 4) 3
  have he : roots a b c ∘ e = roots a c b := by
    funext i; fin_cases i <;> simp +decide [roots,e,Equiv.swap_apply_def] <;> ring
  have hr : MarkedBound p (roots a b c ∘ e) 0 := by rwa [he]
  simpa [e,Equiv.swap_apply_def] using (reindex (roots a b c) e 0 p).mp hr

private lemma normalized {p : ℝ} {T : ℂ → ℂ → ℝ}
    (hT : ∀ b c, T (conj b) (conj c)=T b c)
    (hmark : ∀ {b c w : ℂ}, w^3-(1+b^2+c^2)*w-2*b*c=0 → ‖1+b+c-w‖^2 ≤ T b c →
      MarkedBound p (roots 1 b c) 0)
    (h : ∀ b c : ℂ, ‖b‖ ≤ 1 → ‖c‖ ≤ 1 → |c.im| ≤ b.im →
      ∃ w : ℂ, w^3-(1+b^2+c^2)*w-2*b*c=0 ∧ ‖1+b+c-w‖^2 ≤ T b c)
    (b c : ℂ) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) : MarkedBound p (roots 1 b c) 0 := by
  have ordered (b c : ℂ) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (ho : |c.im| ≤ |b.im|) :
      MarkedBound p (roots 1 b c) 0 := by
    by_cases hy : 0 ≤ b.im
    · obtain ⟨w,hw,hd⟩ := h b c hb hc (by rwa [abs_of_nonneg hy] at ho)
      exact hmark hw hd
    obtain ⟨w,hw,hd⟩ := h (conj b) (conj c) (by simpa) (by simpa) (by
      simpa only [Complex.conj_im,abs_neg,abs_of_nonpos (le_of_not_ge hy)] using ho)
    apply hmark (w := conj w)
    · have hstar := congrArg (starRingEnd ℂ) hw
      norm_num at hstar
      rw [show (starRingEnd ℂ) (2:ℂ)=2 from map_natCast (starRingEnd ℂ) 2] at hstar
      exact hstar
    · have he : ‖1+b+c-conj w‖=‖1+conj b+conj c-w‖ := by
        rw [← Complex.norm_conj (1+conj b+conj c-w)]
        simp
      simpa only [he,hT] using hd
  rcases le_total |c.im| |b.im| with hd | hd
  · exact ordered b c hb hc hd
  · exact swap_bc _ _ _ (ordered c b hc hb hd)

private lemma all_coordinates {p : ℝ} (hp : 1 ≤ p)
    (h : ∀ b c : ℂ, ‖b‖ ≤ 1 → ‖c‖ ≤ 1 → MarkedBound p (roots 1 b c) 0)
    (a b c : ℂ) : MarkedBound p (roots a b c) 0 := by
  have largest (a b c : ℂ) (hb : ‖b‖ ≤ ‖a‖) (hc : ‖c‖ ≤ ‖a‖) :
      MarkedBound p (roots a b c) 0 := by
    by_cases ha : a=0
    · subst a
      simp only [norm_zero,norm_le_zero_iff] at hb hc
      subst b; subst c
      simpa [roots] using parallelogram_quartic hp 0 0 0 0
    have H := h (b/a) (c/a)
      (by rw [norm_div, div_le_one (norm_pos_iff.mpr ha)]; exact hb)
      (by rw [norm_div, div_le_one (norm_pos_iff.mpr ha)]; exact hc)
    have he : roots a b c = fun j => a*(roots 1 (b/a) (c/a) j-0) := by
      funext j; fin_cases j <;> dsimp [roots] <;> field_simp <;> ring
    rw [he]
    exact affine H a 0 ha
  by_cases hab : ‖b‖ ≤ ‖a‖
  · by_cases hac : ‖c‖ ≤ ‖a‖
    · exact largest a b c hab hac
    · exact swap_bc _ _ _ (swap_ab _ _ _ (largest c a b (le_of_not_ge hac) (hab.trans (le_of_not_ge hac))))
  · by_cases hbc : ‖c‖ ≤ ‖b‖
    · exact swap_ab _ _ _ (largest b a c (le_of_not_ge hab) hbc)
    · exact swap_bc _ _ _ (swap_ab _ _ _ (largest c a b ((le_of_not_ge hab).trans (le_of_not_ge hbc)) (le_of_not_ge hbc)))

/-- A disk radius invariant under conjugation can be checked in four real
coordinates and then transported to every marked quartic. -/
theorem degree_four_of_symmetric_disk {p : ℝ} (hp : 1 ≤ p) {T : ℂ → ℂ → ℝ}
    (hT : ∀ b c, T (conj b) (conj c)=T b c)
    (hmark : ∀ {b c w : ℂ}, w^3-(1+b^2+c^2)*w-2*b*c=0 → ‖1+b+c-w‖^2 ≤ T b c →
      MarkedBound p (roots 1 b c) 0)
    (h : ∀ b c : ℂ, ‖b‖ ≤ 1 → ‖c‖ ≤ 1 → |c.im| ≤ b.im →
      ∃ w : ℂ, w^3-(1+b^2+c^2)*w-2*b*c=0 ∧ ‖1+b+c-w‖^2 ≤ T b c) :
    DegreeBound 4 p := by
  have at_zero (z : Fin 4 → ℂ) : MarkedBound p z 0 := by
    let o := (z 0+z 1+z 2+z 3)/4
    let a := (z 0+z 1-z 2-z 3)/4
    let b := (z 0-z 1+z 2-z 3)/4
    let c := (z 0-z 1-z 2+z 3)/4
    have he : z = fun j => 1*(roots a b c j-(-o)) := by
      funext j; fin_cases j <;> dsimp [roots,a,b,c,o] <;> ring
    exact he.symm ▸ affine (all_coordinates hp (normalized hT hmark h) a b c) 1 (-o) one_ne_zero
  intro z i
  let e := Equiv.swap (0 : Fin 4) i
  simpa [e] using (reindex z e 0 p).mp (at_zero (z ∘ e))

/-- A checked cover of the normalized cubic disk test yields the unrestricted
degree-four theorem for every exponent at least 3/2. -/
theorem degree_four_of_box_disk (h : BoxDisk) {p : ℝ} (hp : 3/2 ≤ p) : DegreeBound 4 p := by
  apply DegreeBound.mono (p:=3/2) _ (by norm_num) hp
  exact degree_four_of_symmetric_disk (by norm_num)
    (T := fun b _ => 1+b.im^2+b.re^2/2) (by intros; simp) marked_of_disk h

end Borcea.QuarticEndpoint
