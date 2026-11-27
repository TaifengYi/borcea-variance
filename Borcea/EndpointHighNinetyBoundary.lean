import Borcea.EndpointHighNinetyRows
import Borcea.EndpointHighDriftBoundary
import Borcea.EndpointRadialNinetyDisk

namespace Borcea.HighDrift.Ninety
open BorceaVariance FiniteCells MediumShape

theorem cost_sound {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {s ρ j : ℝ} (hs : s=secondMoment (reciprocalFamily a ζ))
    (hr : (mean (reciprocalFamily a ζ)).re=ρ*a*s) (b : Slab) (q : HighDrift.Coupon)
    (hb : fits b a s ρ m j (∏k,‖(a:ℂ)-ζ k‖))
    (hfloor : (secondFloor b.box q.trial:ℝ)≤s)
    (hdev : a*s/4≤(∑ j, |‖z j‖-1|)/((m:ℝ)+1))
    (mean : ‖BorceaVariance.mean (reciprocalFamily a ζ)‖≤(q.mean:ℝ)) (mh : 0≤(q.mean:ℝ))
    (hmp : (0:ℝ)<b.box.degree.lo) (hp : (0:ℝ)≤b.box.ratio.lo) (hd : (0:ℝ)<b.lo)
    (hT : (0:ℝ)≤stop q) (hT1 : (stop q:ℝ)≤1) (valid : guard b q) :
    let x := a*(1-(stop q:ℝ))
    let M := (m:ℝ)*‖(rootPoly z).eval (x:ℂ)‖/‖(rootPoly z).derivative.eval (z i)‖
    ‖BorceaVariance.mean (reciprocalFamily a ζ)‖*M ≤ (cost b q:ℝ) := by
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
  have radexp (r : ℚ) (ztest : exponent b.box X r<32) :
      Real.exp (((m:ℝ)+1)*(3/5*x^2-9/40*(r:ℝ)^2))≤(FockArithmetic.expUp (exponent b.box X r):ℝ) := by
    let e := (3/5:ℚ)*X^2-9/40*r^2
    have he : 3/5*x^2-9/40*(r:ℝ)^2≤(e:ℝ) := by dsimp only [e];push_cast;linarith only [hx2]
    have de := degree_hi b.box HB.degree e he mp.le
    apply exp_bound _ ztest
    change _≤((e+degreeUpper b.box e:ℚ):ℝ)
    push_cast;linarith only [he,de]
  have ordinaryIf (hmeth : q.method = .ordinary ∨ q.method = .gaussian ∨ q.method = .marked) :
      ‖BorceaVariance.mean (reciprocalFamily a ζ)‖*M ≤ (cost b q:ℝ) := by
    have gd : HighDrift.guard b q := by
      rcases hmeth with h|h|h <;> simpa only [guard,h] using valid
    have old := HighDrift.shift_cost_sound hm v ζ hζ hs hr b q ⟨HB,dlo,dhi⟩ hfloor hdev mean mh hmp hp hd hT hT1 gd
    rcases hmeth with h|h|h <;> simpa only [cost,h] using old
  cases hmeth : q.method with
  | ordinary => exact ordinaryIf (Or.inl hmeth)
  | gaussian => exact ordinaryIf (Or.inr (Or.inl hmeth))
  | marked => exact ordinaryIf (Or.inr (Or.inr hmeth))
  | radial =>
    have g : X≤3/25 ∧ radialFloor b.box q b.hi ∧ exponent b.box X q.w<32 := by simpa only [guard,hmeth,X] using valid
    have G := median_radial_gaussian_disk_ninety (by omega : 0<m+1) z v.total v.median
      (show (0:ℝ)≤q.w by exact_mod_cast g.2.1.1) (by simpa only [Nat.cast_add,Nat.cast_one] using floor g.2.1)
      (x:ℂ) (by rw [Complex.norm_of_nonneg hx];exact hX.trans (by simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr g.1))
    simp only [Nat.cast_add,Nat.cast_one,Complex.norm_of_nonneg hx] at G
    have H := mult (dc.trans (div_le_div_of_nonneg_right (G.trans (radexp _ g.2.2)) hd.le))
    simp only [cost,hmeth,Rat.cast_div,Rat.cast_mul,←mul_div_assoc,X] at H ⊢
    exact H
  | split =>
    have g : X≤3/25 ∧ radialFloor b.box q b.hi ∧ 0<b.hi ∧ 0≤q.im ∧ 0≤q.norm ∧
        (coeff b.box)^2+(q.im+b.hi/b.box.degree.lo)^2≤q.norm^2 ∧
        exponent b.box X q.w<32 ∧ exponent b.box X q.im<32 := by simpa only [guard,hmeth,X] using valid
    obtain ⟨xr,fl,gu,im0,n0,small,ew,ei⟩ := g
    have imr : (0:ℝ)≤q.im := by exact_mod_cast im0
    have nr : (0:ℝ)≤q.norm := by exact_mod_cast n0
    have gp : (0:ℝ)<b.hi := by exact_mod_cast gu
    have di : D≤(b.hi:ℝ) := dhi.elim (fun h=>(ne_of_gt gu h).elim) id
    have sm : (coeff b.box:ℝ)^2+((q.im:ℝ)+b.hi/(m:ℝ))^2≤(q.norm:ℝ)^2 := by
      have d := div_le_div_of_nonneg_left gp.le hmp HB.degree.1
      have t := pow_le_pow_left₀ (add_nonneg imr (div_nonneg gp.le mp.le)) (add_le_add_right d (q.im:ℝ)) 2
      have hh := (Rat.cast_le (K:=ℝ)).mpr small;push_cast at hh;linarith only [hh,t]
    have shift90 := slab_shift_with hm v ζ hζ (x:=x)
      (fun u=>((m:ℝ)+1)*(3/5*x^2-9/40*u^2)) hd dlo di
      (show (0:ℝ)≤q.w by exact_mod_cast fl.1) imr nr coeffμ (Or.inr (floor fl)) sm
    have H := shift90 (fun u hu huW => by
      have HH := median_radial_gaussian_disk_ninety (by omega : 0<m+1) z v.total v.median hu
        (by simpa only [Nat.cast_add,Nat.cast_one] using huW) (x:ℂ)
        (by rw [Complex.norm_of_nonneg hx]
            exact hX.trans (by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr xr))
      simpa only [Nat.cast_add,Nat.cast_one,Complex.norm_of_nonneg hx] using HH)
    apply H.trans
    simp only [cost,hmeth,Rat.cast_max,Rat.cast_div,Rat.cast_mul]
    exact max_le_max (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (radexp _ ew) nr) hd.le)
      (div_le_div_of_nonneg_right (radexp _ ei) hd.le)

end Borcea.HighDrift.Ninety
