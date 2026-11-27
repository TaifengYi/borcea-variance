import Borcea.EndpointHighDriftTerminalCoordinates
import Borcea.EndpointHighDriftRows
import Borcea.EndpointHighDriftSlab
import Borcea.EndpointMediumPhysicalRows

namespace Borcea.HighDrift
open BorceaVariance FiniteCells MediumShape

theorem cap_shift {m : ℕ} {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ}
    (v : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {x d : ℝ} (hd : 0<d) (hlo : d≤∏j,‖(a:ℂ)-ζ j‖) :
    (m:ℝ)*‖(rootPoly z).eval (x:ℂ)‖/‖(rootPoly z).derivative.eval (z i)‖ ≤ ‖(rootPoly z).eval (x:ℂ)‖/d := by
  let D := ∏j,‖(a:ℂ)-ζ j‖
  let F := ‖(rootPoly z).eval (x:ℂ)‖
  have hF : 0≤F := norm_nonneg _
  have hD : 0<D := hd.trans_le hlo
  rw [CompactFock.fock_marked_derivative v ζ hζ]
  change (m:ℝ)*F/(((m:ℝ)+1)*D)≤F/d
  rw [div_le_div_iff₀ (by positivity) hd]
  nlinarith only [mul_le_mul_of_nonneg_left hlo (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hF),mul_nonneg hF hD.le]

theorem degree_hi {m e : ℝ} (b : MediumShape.Box) (hm : b.degree.Contains m)
    (q : ℚ) (h : e≤q) (hm0 : 0≤m) : m*e≤(degreeUpper b q:ℝ) := by
  unfold degreeUpper;push_cast
  apply (mul_le_mul_of_nonneg_left h hm0).trans
  rcases le_total 0 (q:ℝ) with hq|hq
  · exact (mul_le_mul_of_nonneg_right hm.2 hq).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_right hm.1 hq).trans (le_max_left _ _)

theorem exp_bound {e : ℝ} {p : ℚ} (h₁ : e≤p) (h₂ : p<32) :
    Real.exp e≤(FockArithmetic.expUp p:ℝ) :=
  (Real.exp_le_exp.mpr h₁).trans (FockArithmetic.expUp_sound p (by linarith only [h₂]))

theorem shift_cost_sound {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {s ρ j : ℝ} (hs : s=secondMoment (reciprocalFamily a ζ))
    (hr : (mean (reciprocalFamily a ζ)).re=ρ*a*s) (b : Slab) (q : Coupon)
    (hb : fits b a s ρ m j (∏k,‖(a:ℂ)-ζ k‖))
    (hfloor : (secondFloor b.box q.trial:ℝ)≤s)
    (hdev : a*s/4≤(∑ j, |‖z j‖-1|)/((m:ℝ)+1))
    (mean : ‖BorceaVariance.mean (reciprocalFamily a ζ)‖≤(q.mean:ℝ)) (mh : 0≤(q.mean:ℝ))
    (hmp : (0:ℝ)<b.box.degree.lo) (hp : (0:ℝ)≤b.box.ratio.lo) (hd : (0:ℝ)<b.lo)
    (hT : (0:ℝ)≤stop q) (hT1 : (stop q:ℝ)≤1) (valid : guard b q) :
    let x := a*(1-(stop q:ℝ))
    let M := (m:ℝ)*‖(rootPoly z).eval (x:ℂ)‖/‖(rootPoly z).derivative.eval (z i)‖
    ‖BorceaVariance.mean (reciprocalFamily a ζ)‖*M ≤ (shiftCost b q:ℝ) := by
  intro x M
  obtain ⟨HB,dlo,dhi⟩ := hb
  let X := shift b.box q
  let W := (∑j, |‖z j‖-1|)/((m:ℝ)+1)
  let D := ∏k,‖(a:ℂ)-ζ k‖
  let μ := BorceaVariance.mean (reciprocalFamily a ζ)
  have mp : 0<(m:ℝ) := by exact_mod_cast hm
  have ss : 0≤s := hs.symm ▸ QuadraticTangZhang.secondMoment_nonneg _
  have sr := ss.trans HB.second.2
  have ha := v.radius_pos
  have hx : 0≤x := mul_nonneg ha.le (sub_nonneg.mpr hT1)
  have hX : x≤(X:ℝ) := by dsimp only [X,shift,x];push_cast;exact mul_le_mul_of_nonneg_right HB.radius.2 (sub_nonneg.mpr hT1)
  have hx2 := pow_le_pow_left₀ hx hX 2
  have Hx := hx.trans hX
  have hh : 0≤M := by dsimp only [M];positivity
  have mult {c : ℝ} (hc : M≤c) : ‖μ‖*M≤(q.mean:ℝ)*c := mul_le_mul mean hc hh mh
  have dc := cap_shift v ζ hζ hd dlo (x:=x)
  obtain ⟨coeffμ,floor⟩ := terminal_coordinates hm v ζ hζ hs hr b q ⟨HB,dlo,dhi⟩ hfloor hdev hmp hp hd
  have radexp (r : ℚ) (ztest : radExp b.box X r<32) :
      Real.exp (((m:ℝ)+1)*(13/25*x^2-(r:ℝ)^2/8))≤(FockArithmetic.expUp (radExp b.box X r):ℝ) := by
    let e := (13/25:ℚ)*X^2-r^2/8
    have he : 13/25*x^2-(r:ℝ)^2/8≤(e:ℝ) := by dsimp only [e];push_cast;linarith only [hx2]
    have de := degree_hi b.box HB.degree e he mp.le
    apply exp_bound _ ztest
    change _≤((e+degreeUpper b.box e:ℚ):ℝ)
    push_cast;linarith only [he,de]
  have hsraw := MediumShape.shift_prices hm v ζ hζ hx
  rw [←hs] at hsraw
  cases hmeth : q.method with
  | ordinary =>
    have g : ordinaryExponent b.box X<32 := by simpa only [guard,hmeth,X] using valid
    have hprod := mul_le_mul (pow_le_pow_left₀ (by linarith only [hx] : 0≤1+x) (add_le_add_right hX 1) 2) HB.second.2 ss (sq_nonneg _)
    have de := degree_hi b.box HB.degree ((((1+X)^2*b.box.second.hi-1)/2):ℚ)
      (e:=((1+x)^2*s-1)/2) (by push_cast;linarith only [hprod]) mp.le
    have ex := exp_bound (show (m:ℝ)*((1+x)^2*s-1)/2≤(ordinaryExponent b.box X:ℝ) by
      dsimp only [ordinaryExponent];linarith only [de]) g
    simpa only [shiftCost,hmeth,Rat.cast_mul,Rat.cast_add,Rat.cast_one,X] using
      mult (hsraw.1.trans (mul_le_mul (add_le_add_right hX 1) ex (Real.exp_pos _).le (by linarith only [Hx] : 0≤1+(X:ℝ))))
  | gaussian =>
    have g : X≤6/25 ∧ gaussianExponent b.box X<32 := by simpa only [guard,hmeth,X] using valid
    have gx := hsraw.2.1 (hX.trans (by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr g.1 : (X:ℝ)≤6/25))
    have de := degree_hi b.box HB.degree ((X^2/2+(b.box.second.hi-1)/2):ℚ) (e:=x^2/2+(s-1)/2)
      (by push_cast;linarith only [hx2,HB.second.2]) mp.le
    have ex : Real.exp (((m:ℝ)+1)*x^2/2+(m:ℝ)*(s-1)/2)≤(FockArithmetic.expUp (gaussianExponent b.box X):ℝ) := by
      apply exp_bound _ g.2;dsimp only [gaussianExponent];push_cast;linarith only [hx2,de]
    simpa only [shiftCost,hmeth,Rat.cast_mul,X] using mult (gx.trans ex)
  | marked =>
    have g : X≤6/25 ∧ (b.box.degree.hi+1)*X^2/2<32 := by simpa only [guard,hmeth,X] using valid
    have G := normalized_gaussian_disk z v.total v.median (x:ℂ) (by rw [Complex.norm_of_nonneg hx];exact hX.trans (by simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr g.1))
    simp only [Nat.cast_add,Nat.cast_one,Complex.norm_of_nonneg hx] at G
    have de : ((m:ℝ)+1)*x^2/2≤(((b.box.degree.hi+1)*X^2/2:ℚ):ℝ) := by
      push_cast;nlinarith only [mul_le_mul (add_le_add_left HB.degree.2 1) hx2 (sq_nonneg _) (by linarith only [mp,HB.degree.2] : 0≤(b.box.degree.hi:ℝ)+1)]
    have ex := exp_bound de g.2
    have H := mult (dc.trans (div_le_div_of_nonneg_right (G.trans ex) hd.le))
    simp only [shiftCost,hmeth,Rat.cast_div,Rat.cast_mul,←mul_div_assoc,X] at H ⊢
    exact H
  | radial =>
    have g : X≤1/10 ∧ radialFloor b.box q b.hi ∧ radExp b.box X q.w<32 := by simpa only [guard,hmeth,X] using valid
    have G := median_radial_gaussian_disk_fifty_two (by omega : 0<m+1) z v.total v.median
      (show (0:ℝ)≤q.w by exact_mod_cast g.2.1.1) (by simpa only [Nat.cast_add,Nat.cast_one] using floor g.2.1)
      (x:ℂ) (by rw [Complex.norm_of_nonneg hx];exact hX.trans (by simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr g.1))
    simp only [Nat.cast_add,Nat.cast_one,Complex.norm_of_nonneg hx] at G
    have H := mult (dc.trans (div_le_div_of_nonneg_right (G.trans (radexp _ g.2.2)) hd.le))
    simp only [shiftCost,hmeth,Rat.cast_div,Rat.cast_mul,←mul_div_assoc,X] at H ⊢
    exact H
  | split =>
    have g : X≤1/10 ∧ radialFloor b.box q b.hi ∧ 0<b.hi ∧ 0≤q.im ∧ 0≤q.norm ∧
        (coeff b.box)^2+(q.im+b.hi/b.box.degree.lo)^2≤q.norm^2 ∧
        radExp b.box X q.w<32 ∧ radExp b.box X q.im<32 := by simpa only [guard,hmeth,X] using valid
    obtain ⟨xr,fl,gu,im0,n0,small,ew,ei⟩ := g
    have imr : (0:ℝ)≤q.im := by exact_mod_cast im0
    have nr : (0:ℝ)≤q.norm := by exact_mod_cast n0
    have gp : (0:ℝ)<b.hi := by exact_mod_cast gu
    have di : D≤(b.hi:ℝ) := dhi.elim (fun h=>(ne_of_gt gu h).elim) id
    have sm : (coeff b.box:ℝ)^2+((q.im:ℝ)+b.hi/(m:ℝ))^2≤(q.norm:ℝ)^2 := by
      have d := div_le_div_of_nonneg_left gp.le hmp HB.degree.1
      have t := pow_le_pow_left₀ (add_nonneg imr (div_nonneg gp.le mp.le)) (add_le_add_right d (q.im:ℝ)) 2
      have hh := (Rat.cast_le (K:=ℝ)).mpr small;push_cast at hh;linarith only [hh,t]
    have H := slab_shift hm v ζ hζ hx (hX.trans (by simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr xr : (X:ℝ)≤1/10)) hd dlo di
      (show (0:ℝ)≤q.w by exact_mod_cast fl.1) imr nr coeffμ (Or.inr (floor fl)) sm
    apply H.trans
    simp only [shiftCost,hmeth,Rat.cast_max,Rat.cast_div,Rat.cast_mul]
    exact max_le_max (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (radexp _ ew) nr) hd.le)
      (div_le_div_of_nonneg_right (radexp _ ei) hd.le)

end Borcea.HighDrift
