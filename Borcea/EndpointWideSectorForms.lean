import Borcea.EndpointWideCartesian
import Borcea.EndpointWideSectorFormData
import Borcea.EndpointWideGaussianRational

namespace Borcea.EndpointWideGaussian
open EndpointSectorPolynomial

def den (v : Pair) (t x y : ℝ) : ℂ := ⟨v.1.eval t x y, v.2.eval t x y⟩

theorem den_add (v w : Pair) (t x y : ℝ) :
    den (add v w) t x y = den v t x y + den w t x y := rfl
theorem den_mul (v w : Pair) (t x y : ℝ) :
    den (mul v w) t x y = den v t x y * den w t x y := by
  apply Complex.ext <;> simp [den,mul,Expr.eval,Complex.mul_re,Complex.mul_im]
theorem den_real (e : Expr) (t x y : ℝ) :
    den (realE e) t x y = (e.eval t x y:ℂ) := by apply Complex.ext <;> simp [den,realE,Expr.eval]
theorem den_sqnorm (v : Pair) (t x y : ℝ) :
    (sqnorm v).eval t x y = ‖den v t x y‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]; simp [Expr.eval,sqnorm,den,pow_two]

set_option maxHeartbeats 15000000 in
theorem den_P {t x y : ℝ} (hh : h.eval t x y = 1) :
    den P t x y = numerator (den zvar t x y) := by
  have hpoly (u : ℂ) : numerator u = (4781310611724853515625:ℂ)+(13396915147399902343750:ℂ)*u^1+(17917176386871337890625:ℂ)*u^2+(15198423283966064453125:ℂ)*u^3+(9155151283020019531250:ℂ)*u^4+(4151898277915039062500:ℂ)*u^5+(1465964630573730468750:ℂ)*u^6+(411058357628662109375:ℂ)*u^7+(92549860201396484375:ℂ)*u^8+(16807879218056640625:ℂ)*u^9+(2459663711388671875:ℂ)*u^10+(288146740215546875:ℂ)*u^11+(26671680465750000:ℂ)*u^12+(1908553216431250:ℂ)*u^13+(101901656036875:ℂ)*u^14+(3823670894000:ℂ)*u^15+(89988468000:ℂ)*u^16+(1000000000:ℂ)*u^17 := by dsimp [numerator]; ring
  rw [hpoly]
  simp only [cartesianPower1 (den zvar t x y),cartesianPower2 (den zvar t x y),cartesianPower3 (den zvar t x y),cartesianPower4 (den zvar t x y),cartesianPower5 (den zvar t x y),cartesianPower6 (den zvar t x y),cartesianPower7 (den zvar t x y),cartesianPower8 (den zvar t x y),cartesianPower9 (den zvar t x y),cartesianPower10 (den zvar t x y),cartesianPower11 (den zvar t x y),cartesianPower12 (den zvar t x y),cartesianPower13 (den zvar t x y),cartesianPower14 (den zvar t x y),cartesianPower15 (den zvar t x y),cartesianPower16 (den zvar t x y),cartesianPower17 (den zvar t x y)]
  apply Complex.ext <;>
    simp only [den,P,terms,List.foldr_cons,List.foldr_nil,monomial,Expr.eval,hh,one_pow,
      one_mul,Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im,
      Complex.neg_re,Complex.neg_im,Complex.re_ofNat,Complex.im_ofNat,Complex.one_re,Complex.one_im,
      Complex.zero_re,Complex.zero_im,
      zero_mul,mul_zero,add_zero,sub_zero,zero_add] <;> push_cast <;> ring
set_option maxHeartbeats 15000000 in
private theorem den_E {t x y : ℝ} (hh : h.eval t x y = 1) :
    den E t x y = remainder (den zvar t x y) := by
  have hpoly (u : ℂ) : remainder u = (-5528945922851562500:ℂ)+(-3098648834228515625:ℂ)*u^1+(-1712794799804687500:ℂ)*u^2+(1545334777832031250:ℂ)*u^3+(2178991394042968750:ℂ)*u^4+(1761292750244140625:ℂ)*u^5+(941465023193359375:ℂ)*u^6+(388855856884765625:ℂ)*u^7+(126887831542968750:ℂ)*u^8+(33520221279296875:ℂ)*u^9+(7285979066015625:ℂ)*u^10+(1294621436171875:ℂ)*u^11+(190963807125000:ℂ)*u^12+(22707296128125:ℂ)*u^13+(2222144996250:ℂ)*u^14+(166568142375:ℂ)*u^15+(10012557125:ℂ)*u^16+(386766000:ℂ)*u^17+(11532000:ℂ)*u^18 := by dsimp [remainder]; ring
  rw [hpoly]
  simp only [cartesianPower1 (den zvar t x y),cartesianPower2 (den zvar t x y),cartesianPower3 (den zvar t x y),cartesianPower4 (den zvar t x y),cartesianPower5 (den zvar t x y),cartesianPower6 (den zvar t x y),cartesianPower7 (den zvar t x y),cartesianPower8 (den zvar t x y),cartesianPower9 (den zvar t x y),cartesianPower10 (den zvar t x y),cartesianPower11 (den zvar t x y),cartesianPower12 (den zvar t x y),cartesianPower13 (den zvar t x y),cartesianPower14 (den zvar t x y),cartesianPower15 (den zvar t x y),cartesianPower16 (den zvar t x y),cartesianPower17 (den zvar t x y),cartesianPower18 (den zvar t x y)]
  apply Complex.ext <;>
    simp only [den,E,terms,List.foldr_cons,List.foldr_nil,monomial,Expr.eval,hh,one_pow,
      one_mul,Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im,
      Complex.neg_re,Complex.neg_im,Complex.re_ofNat,Complex.im_ofNat,Complex.one_re,Complex.one_im,
      Complex.zero_re,Complex.zero_im,
      zero_mul,mul_zero,add_zero,sub_zero,zero_add] <;> push_cast <;> ring

/-- Exact integer inequalities for the numerator, denominator and differential residual
of the rational approximation, evaluated on the upper half of the sector. -/
theorem upper_wedge_polynomials
    (hl : ∀ t x y : ℝ, 0 ≤ t → 0 ≤ x → 0 ≤ y → 0 ≤ lowerForm.eval t x y)
    (hu : ∀ t x y : ℝ, 0 ≤ t → 0 ≤ x → 0 ≤ y → 0 ≤ upperForm.eval t x y)
    (he : ∀ t x y : ℝ, 0 ≤ t → 0 ≤ x → 0 ≤ y → 0 ≤ errorForm.eval t x y)
    {z : ℂ} (hi : 0 ≤ z.im) (hz : -(11/20)*z.im ≤ z.re) :
    870000000^2 * (‖z+5‖^2)^18 ≤ ‖(1+(-Complex.I)*z)*numerator z‖^2 ∧
    ‖numerator z‖^2 ≤ 2000000000^2 * (‖z+5‖^2)^18 ∧
    ‖remainder z‖^2 ≤ 1200000^2*(‖z+5‖^2)^19 := by
  let t : ℝ := 1/20
  let y : ℝ := z.im/20
  let x : ℝ := (z.re+11*y)/20
  have ht : 0 ≤ t := by norm_num [t]
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hx : 0 ≤ x := by dsimp [x,y]; linarith
  have hh : h.eval t x y = 1 := by norm_num [h,t,Expr.eval]
  have hvar : den zvar t x y = z := by apply Complex.ext <;> dsimp [den,zvar,Expr.eval,x,y] <;> ring
  have hb : den base t x y = z+5 := by rw [base,den_add,den_real,hvar]; simp [Expr.eval,hh]
  have hw : den weight t x y = 1+(-Complex.I)*z := by
    rw [weight,den_add,den_real,den_mul,hvar]
    have k : den (.C 0,.C (-1)) t x y = -Complex.I := by apply Complex.ext <;> norm_num [den,Expr.eval]
    rw [k]; simp [Expr.eval,hh]
  have hlo := hl t x y ht hx hy
  have hup := hu t x y ht hx hy
  have her := he t x y ht hx hy
  simp only [lowerForm,upperForm,errorForm,Expr.eval,den_sqnorm,den_mul,hw,hb,den_P hh,den_E hh,
    hvar,hh,one_pow,one_mul,sub_nonneg] at hlo hup her
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hup, by exact_mod_cast her⟩

end Borcea.EndpointWideGaussian