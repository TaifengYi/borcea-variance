import Borcea.DiskPolarization
import Borcea.LargeDegree
import Mathlib.Algebra.CubicDiscriminant

namespace Borcea

open Polynomial

private noncomputable def cubicFunctional (a b c : ℂ) : ℂ[X] →ₗ[ℂ] ℂ where
  toFun f := f.coeff 0+(a/3)*f.coeff 1+(b/3)*f.coeff 2+c*f.coeff 3
  map_add' f g := by simp only [coeff_add]; ring
  map_smul' t f := by simp only [coeff_smul,smul_eq_mul,RingHom.id_apply]; ring

private theorem cubicFunctional_prod (a b c x y z : ℂ) :
    cubicFunctional a b c ((X+C x)*(X+C y)*(X+C z)) =
      x*y*z+(a/3)*(x*y+x*z+y*z)+(b/3)*(x+y+z)+c := by
  have e : (X+C x)*(X+C y)*(X+C z) =
      C (x*y*z) + C (x*y+x*z+y*z)*X + C (x+y+z)*X^2 + X^3 := by
    simp only [map_add,map_mul]
    ring
  rw [e]
  simp [cubicFunctional,add_mul,coeff_C_mul,coeff_X_pow]

/-- Polarization of a monic cubic at three points in a closed disk. -/
theorem cubic_polar_disk {a b c x y z : ℂ} {R : ℝ}
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (hz : ‖z‖ ≤ R)
    (h : x*y*z+(a/3)*(x*y+x*z+y*z)+(b/3)*(x+y+z)+c=0) :
    ∃ u : ℂ, ‖u‖ ≤ R ∧ u^3+a*u^2+b*u+c=0 := by
  let v : Fin 3 → ℂ := ![x,y,z]
  have hv (i : Fin 3) : ‖v i‖ ≤ R := by fin_cases i <;> assumption
  obtain ⟨u,hu,he⟩ := disk_product_coincidence X 1 (cubicFunctional a b c) v ((norm_nonneg x).trans hx) hv
  simp [v,Fin.prod_univ_succ] at he
  rw [show (X+C u)^3=(X+C u)*(X+C u)*(X+C u) by ring,
    show (X+C x)*((X+C y)*(X+C z))=(X+C x)*(X+C y)*(X+C z) by ring,
    cubicFunctional_prod,cubicFunctional_prod,h] at he
  exact ⟨u,hu,by linear_combination he⟩

private theorem cubic_vieta (e f : ℂ) : ∃ x y z : ℂ,
    (x^3-e*x+f=0 ∧ y^3-e*y+f=0 ∧ z^3-e*z+f=0) ∧
    x+y+z=0 ∧ x*y+x*z+y*z= -e ∧ x*y*z= -f := by
  let P : Cubic ℂ := ⟨1,0,-e,f⟩
  let φ := RingHom.id ℂ
  have ha : P.a ≠ 0 := one_ne_zero
  obtain ⟨x,y,z,hs⟩ := Multiset.card_eq_three.mp
    ((Cubic.splits_iff_card_roots (φ:=φ) ha).mp (IsAlgClosed.splits _))
  have h1 := Cubic.b_eq_three_roots ha hs
  have h2 := Cubic.c_eq_three_roots ha hs
  have h3 := Cubic.d_eq_three_roots ha hs
  simp [P,φ] at h1 h2 h3
  have fac (w : ℂ) : w^3-e*w+f=(w-x)*(w-y)*(w-z) := by
    linear_combination w^2*h1+w*h2+h3
  exact ⟨x,y,z,⟨by simp [fac],by simp [fac],by simp [fac]⟩,
    by linear_combination h1,by linear_combination -h2,by linear_combination h3⟩

private theorem centered_three_coefficients (x y z : ℂ) :
    let m := (x+y+z)/3
    let b := x-m
    let c := y-m
    let d := z-m
    let S := ‖x‖+‖y‖+‖z‖
    ‖m‖ ≤ S/3 ∧ ‖b*c+b*d+c*d‖ ≤ S^2/3 ∧ ‖b*c*d‖ ≤ (64/729)*S^3 := by
  dsimp only
  let S := ‖x‖+‖y‖+‖z‖
  let m := (x+y+z)/3
  change ‖m‖ ≤ S/3 ∧ ‖(x-m)*(y-m)+(x-m)*(z-m)+(y-m)*(z-m)‖ ≤ S^2/3 ∧
    ‖(x-m)*(y-m)*(z-m)‖ ≤ (64/729)*S^3
  have ht (a b c : ℂ) : ‖a+b+c‖ ≤ ‖a‖+‖b‖+‖c‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hc (a b c : ℂ) : ‖a-(a+b+c)/3‖ ≤ (2*‖a‖+‖b‖+‖c‖)/3 := by
    rw [show a-(a+b+c)/3=(2*a+(-b)+(-c))/3 by ring,norm_div]
    have h := ht (2*a) (-b) (-c)
    norm_num [norm_mul] at h ⊢
    linarith
  constructor
  · dsimp [m,S]; rw [norm_div]; norm_num; linarith only [ht x y z]
  constructor
  · have he : (x-m)*(y-m)+(x-m)*(z-m)+(y-m)*(z-m) =
        ((x*y+x*z+y*z)-(x^2+y^2+z^2))/3 := by dsimp [m]; ring
    rw [he,norm_div]
    have he' := norm_sub_le (x*y+x*z+y*z) (x^2+y^2+z^2)
    have hxy := ht (x*y) (x*z) (y*z)
    have hxx := ht (x^2) (y^2) (z^2)
    simp only [norm_mul,norm_pow] at hxy hxx
    dsimp [S]; norm_num
    nlinarith only [he',hxy,hxx,mul_nonneg (norm_nonneg x) (norm_nonneg y),
      mul_nonneg (norm_nonneg x) (norm_nonneg z),mul_nonneg (norm_nonneg y) (norm_nonneg z)]
  · have hx := hc x y z
    have hy := hc y x z
    have hz := hc z x y
    rw [show y+x+z=x+y+z by ring] at hy
    rw [show z+x+y=x+y+z by ring] at hz
    change ‖x-m‖ ≤ _ at hx
    change ‖y-m‖ ≤ _ at hy
    change ‖z-m‖ ≤ _ at hz
    let vals : Fin 3 → ℝ := ![‖x-m‖,‖y-m‖,‖z-m‖]
    have hh (i : Fin 3) : 0 ≤ vals i := by fin_cases i <;> exact norm_nonneg _
    have hAM := prod_le_mean_pow Finset.univ vals (by simp) (fun i _ => hh i)
    simp [vals,Fin.prod_univ_succ,Fin.sum_univ_succ] at hAM
    have hsum : (‖x-m‖+‖y-m‖+‖z-m‖)/3 ≤ (4/9)*S := by dsimp [S]; linarith
    have hpow := pow_le_pow_left₀ (by positivity) hsum 3
    simp only [norm_mul]
    linarith only [hAM,hpow]

private theorem auxiliary_root_bound {k S r : ℝ} (hk : 3 ≤ k) (hS : 0 ≤ S) (hr : 0 ≤ r)
    (h : r^3 ≤ (3*k+1)*(S^2/3)*r+(3*k+1)^2*((64/729)*S^3)) : r ≤ (k-1/3)*S := by
  have he : 0 ≤ (k-1/3)^3-(3*k+1)*(k-1/3)/3-(3*k+1)^2*(64/729) := by
    nlinarith only [sq_nonneg (k-3),pow_nonneg (sub_nonneg.mpr hk) 3,hk]
  have hquad : 0 ≤ (k-1/3)^2-(3*k+1)/3 := by nlinarith only [sq_nonneg (k-3),hk]
  by_contra! hn
  by_cases hh : S=0
  · subst S
    simp at h hn
    exact (not_lt_of_ge h) (pow_pos hn 3)
  have hpos : 0 < (k-1/3)*S := mul_pos (by linarith) (lt_of_le_of_ne hS (Ne.symm hh))
  have hdiff : 0 < r^2+r*((k-1/3)*S)+((k-1/3)*S)^2-(3*k+1)*S^2/3 := by
    nlinarith only [sq_pos_of_pos (hpos.trans hn),mul_nonneg hr hpos.le,
      mul_nonneg hquad (sq_nonneg S)]
  nlinarith only [h,mul_nonneg he (pow_nonneg hS 3),mul_pos (sub_pos.mpr hn) hdiff]

private theorem equal_sites_critical {k : ℕ} (hk : 3 ≤ k) (a b c d t : ℂ) :
    ∃ w : ℂ,
      ((w-b)*(w-c)*(w-d)+(k:ℂ)*(w-a)*((w-b)*(w-c)+(w-b)*(w-d)+(w-c)*(w-d)))=0 ∧
      dist a w ≤ (dist a t+(k:ℝ)*(dist b t+dist c t+dist d t))/(3*k+1) := by
  let n : ℝ := 3*k+1
  let x := b-t
  let y := c-t
  let z := d-t
  let S := ‖x‖+‖y‖+‖z‖
  let m := (x+y+z)/3
  let o := t+m
  let A := a-o
  let B := x-m
  let C := y-m
  let D := z-m
  let E := B*C+B*D+C*D
  let G := B*C*D
  have hnR : 0 < n := by dsimp [n]; positivity
  have hnC : (n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnR.ne'
  have hkr : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hc := centered_three_coefficients x y z
  change ‖m‖ ≤ S/3 ∧ ‖E‖ ≤ S^2/3 ∧ ‖G‖ ≤ (64/729)*S^3 at hc
  obtain ⟨l,j,r,⟨hl,hj,hr⟩,h₁,h₂,h₃⟩ := cubic_vieta ((n:ℂ)*E) ((n:ℂ)^2*G)
  let R := dist a t + (k:ℝ)*S
  have bound (u : ℂ) (hu : u^3-(n:ℂ)*E*u+(n:ℂ)^2*G=0) : ‖A+u‖ ≤ R := by
    have hdu := norm_sub_le ((n:ℂ)*E*u) ((n:ℂ)^2*G)
    rw [← show u^3=(n:ℂ)*E*u-(n:ℂ)^2*G by linear_combination hu] at hdu
    simp only [norm_pow,norm_mul,Complex.norm_real,Real.norm_of_nonneg hnR.le] at hdu
    have hb := auxiliary_root_bound hkr hS (norm_nonneg u) (by
      apply hdu.trans
      dsimp only [n]
      gcongr <;> first | exact hc.2.1 | exact hc.2.2)
    have hnorm := norm_sub_le u m
    have hin : A+u=(a-t)+(u-m) := by dsimp [A,o]; ring
    rw [hin]
    apply (norm_add_le ..).trans
    change ‖a-t‖+‖u-m‖ ≤ dist a t+(k:ℝ)*S
    rw [dist_eq_norm a t]
    linarith only [hb,hnorm,hc.1]
  let q₂ : ℂ := -(2*(n:ℂ)+1)*A
  let q₁ : ℂ := (n:ℂ)*((n:ℂ)+2)*A^2+(n:ℂ)*(k+1)*E
  let q₀ : ℂ := (n:ℂ)^2*(G-A*E-A^3)
  have hap : (A+l)*(A+j)*(A+r)+(q₂/3)*((A+l)*(A+j)+(A+l)*(A+r)+(A+j)*(A+r))+
      (q₁/3)*((A+l)+(A+j)+(A+r))+q₀=0 := by
    dsimp [q₂,q₁,q₀,n] at *
    push_cast at *
    linear_combination
      (A^2-2*(2*(3*(k:ℂ)+1)+1)*A^2/3+
        ((3*(k:ℂ)+1)*(3*(k:ℂ)+3)*A^2+(3*(k:ℂ)+1)*(k+1)*E)/3)*h₁ +
      (A-(2*(3*(k:ℂ)+1)+1)*A/3)*h₂ + h₃
  obtain ⟨v,hv,hQ⟩ := cubic_polar_disk (bound _ hl) (bound _ hj) (bound _ hr) hap
  let w := a-v/(n:ℂ)
  have hcent : B+C+D=0 := by dsimp [B,C,D,m]; ring
  have hB : w-b=A-v/(n:ℂ)-B := by dsimp [w,A,o,B,x]; ring
  have hC : w-c=A-v/(n:ℂ)-C := by dsimp [w,A,o,C,y]; ring
  have hD : w-d=A-v/(n:ℂ)-D := by dsimp [w,A,o,D,z]; ring
  refine ⟨w,?_,?_⟩
  · rw [hB,hC,hD,show w-a= -v/(n:ℂ) by dsimp [w]; ring]
    let q := A-v/(n:ℂ)
    have hprod : (q-B)*(q-C)*(q-D)=q^3+E*q-G := by
      dsimp [E,G]
      linear_combination -q^2*hcent
    have hsum : (q-B)*(q-C)+(q-B)*(q-D)+(q-C)*(q-D)=3*q^2+E := by
      dsimp [E]; linear_combination -2*q*hcent
    rw [hprod,hsum]
    have H : -(n:ℂ)^2*(q^3+E*q-G+(k:ℂ)*(-v/(n:ℂ))*(3*q^2+E)) =
        v^3+q₂*v^2+q₁*v+q₀ := by
      dsimp only [q,q₂,q₁,q₀,n]
      push_cast
      have hn' : 3*(k:ℂ)+1 ≠ 0 := by simpa [n] using hnC
      field_simp [hn']
      ring
    exact (mul_eq_zero.mp (H.trans hQ)).resolve_left (neg_ne_zero.mpr (pow_ne_zero _ hnC))
  · rw [dist_eq_norm,show a-w=v/(n:ℂ) by dsimp [w]; ring,norm_div,Complex.norm_real,
      Real.norm_of_nonneg hnR.le]
    apply div_le_div_of_nonneg_right _ hnR.le
    simpa only [R,S,x,y,z,dist_eq_norm] using hv

/-- A singleton marked zero and three sites of the same multiplicity at least
three satisfy the first-variance bound. This includes degree ten. -/
theorem four_sites_equal_multiplicity {k : ℕ} (hk : 3 ≤ k) (a b c d t : ℂ) :
    ∃ w : ℂ, (((X-C a)*((X-C b)*(X-C c)*(X-C d))^k).derivative.eval w=0) ∧
      dist a w ≤ (dist a t+(k:ℝ)*(dist b t+dist c t+dist d t))/(3*k+1) := by
  obtain ⟨w,hw,hd⟩ := equal_sites_critical hk a b c d t
  refine ⟨w,?_,hd⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
  simp only [derivative_mul,derivative_pow_succ,derivative_X_sub_C,one_mul,
    eval_add,eval_mul,eval_pow,eval_X,eval_sub,eval_C,Nat.cast_add,Nat.cast_one,
    Nat.cast_succ,eval_natCast,eval_one] at hw ⊢
  rw [pow_succ]
  linear_combination ((w-b)*(w-c)*(w-d))^m*hw

end Borcea
