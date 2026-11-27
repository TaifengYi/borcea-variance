import Borcea.EndpointFourthMoment
import Borcea.EndpointMiddleDrift300
import Borcea.EndpointCompactDirectCells
import Borcea.EndpointHighDriftPotential

namespace Borcea.HighDrift
open BorceaVariance Set MeasureTheory

/-- Tangent-line upper bounds for the quadratic interior mean and fourth-moment endpoint mean. -/
theorem factor_gaps {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {ρ : ℝ} (hρ : (mean (reciprocalFamily a ζ)).re=ρ*a*secondMoment (reciprocalFamily a ζ)) :
    let q := reciprocalFamily a ζ
    let s := secondMoment q
    (∀ t : ℝ, a^2*s*t*(ρ-t/2)≤1-factorMean q a t) ∧
    max 0 ((1-s*(1+(1-2*ρ)*a^2*s))/4)≤1-factorMean q a 1 := by
  intro q s
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm
  have hr : (mean q).re=ρ*a*s := hρ
  constructor
  · intro t
    have h := factorMean_sq_le_beta hm q a t
    dsimp only [beta] at h
    rw [hr] at h
    nlinarith only [h,sq_nonneg (factorMean q a t-1)]
  · have hf := v.factor_fourth_le_reciprocal_variance hm ζ hζ
    change factorMean q a 1^4 ≤ s*(1-2*a*(mean q).re+a^2*s) at hf
    rw [hr] at hf
    have hF := factorMean_nonneg q a 1
    have H : factorMean q a 1≤1 := by
      simpa only [factorMean,Complex.ofReal_one,mul_one,div_le_one hmp,q] using
        (v.segment_factor_budget hm ζ hζ v.radius_pos.le le_rfl)
    apply max_le (sub_nonneg.mpr H)
    let f := factorMean q a 1
    have hf0 : 0≤f := hF
    have δ := mul_nonneg (sq_nonneg (f-1)) (by positivity : 0≤f^2+2*f+3)
    change _ ≤ 1-f
    change f^4 ≤ _ at hf
    nlinarith only [hf,δ]

theorem transport_gap {m : ℕ} (hm : 0<m) (q : Fin m→ℂ) {a c t d g : ℝ}
    (hc : c<1) (ht : c≤t) (ht1 : t≤1)
    (hd : d≤1-factorMean q a c) (hg : g≤1-factorMean q a 1) :
    ((1-t)*d+(t-c)*g)/(1-c) ≤ 1-factorMean q a t := by
  have hden := sub_pos.mpr hc
  let θ := (1-t)/(1-c)
  have ht0 : 0≤θ := div_nonneg (sub_nonneg.mpr ht1) hden.le
  have ht1' : θ≤1 := (div_le_one hden).mpr (by linarith only [ht])
  have he : θ*(1-c)=1-t := div_mul_cancel₀ _ hden.ne'
  have h := endpoint_factor_chord hm q (a*c) a θ ht0 ht1'
  have e : θ*(a*c)+(1-θ)*a=a*t := by
    nlinarith only [congrArg (fun x:ℝ=>a*x) he]
  rw [e] at h
  have f (x:ℝ) : factorMean q (a*x) 1=factorMean q a x := by simp [factorMean,Complex.ofReal_mul]
  rw [f,f] at h
  have hch : θ*d+(1-θ)*g ≤ 1-factorMean q a t := by
    linarith only [h,mul_le_mul_of_nonneg_left hd ht0,mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr ht1')]
  apply (div_le_iff₀ hden).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hch hden.le,congrArg (fun x:ℝ=>d*x) he,
    congrArg (fun x:ℝ=>g*x) he]

theorem costs_from_gap {m : ℕ} (hm : 0<m) (q : Fin m→ℂ) (hq : ∀j, ‖q j‖≤1)
    {a t G : ℝ} (hG : G≤1-factorMean q a t) :
    ‖originProduct q a t‖≤Real.exp (-(m:ℝ)*G) ∧
    directMajorant q a t ≤ (m:ℝ)*Real.exp (-((m:ℝ)-1)*G) := by
  let F (j : Fin m) := ‖(1:ℂ)-(a:ℂ)*(t:ℂ)*q j‖
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm
  constructor
  · have he := Finset.prod_le_prod (s:=Finset.univ) (fun j _ => (norm_nonneg _ : 0≤F j))
      (fun j _ => (by linarith only [Real.add_one_le_exp (F j-1)] : F j≤Real.exp (F j-1)))
    rw [←Real.exp_sum,Finset.sum_sub_distrib] at he
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at he
    have hs : (∑j,F j)=(m:ℝ)*(factorMean q a t) := by
      dsimp only [F,factorMean];rw [mul_div_cancel₀ _ hmp.ne']
    rw [hs] at he
    change ‖∏j,(1-(a:ℂ)*(t:ℂ)*q j)‖≤_
    rw [norm_prod];apply he.trans (Real.exp_le_exp.mpr _)
    nlinarith only [mul_le_mul_of_nonneg_left hG hmp.le]
  · have hh := directMajorant_le_first_moment hm q hq a t
    have he : factorMean q a t≤Real.exp (-G) := by linarith only [hG,Real.add_one_le_exp (-G)]
    have hp := pow_le_pow_left₀ (factorMean_nonneg q a t) he (m-1)
    rw [←Real.exp_nat_mul,Nat.cast_sub (by omega : 1≤m),Nat.cast_one] at hp
    apply hh.trans (mul_le_mul_of_nonneg_left _ hmp.le)
    convert hp using 1 <;> ring_nf

theorem omitted_from_full {m : ℕ} (hm : 0<m) (q : Fin m→ℂ) (hq : ∀ j, ‖q j‖≤1)
    {u : ℝ} (hu : 0≤u) (hu1 : u<1) :
    directMajorant q u 1 ≤ (m:ℝ)*secondMoment q*‖originProduct q u 1‖/(1-u) := by
  let F (j : Fin m) := ‖(1:ℂ)-(u:ℂ)*q j‖
  have hlo (j : Fin m) : 1-u≤F j := by
    have h := norm_sub_norm_le (1:ℂ) ((u:ℂ)*q j)
    rw [norm_one,norm_mul,Complex.norm_of_nonneg hu] at h
    exact le_trans (sub_le_sub_left (mul_le_of_le_one_right hu (hq j)) _) h
  have prod (j:Fin m) : (∏ k∈Finset.univ.erase j,F k)≤‖originProduct q u 1‖/(1-u) := by
    rw [le_div_iff₀ (sub_pos.mpr hu1),originProduct,QuadraticTangZhang.originProduct,norm_prod]
    simp only [Complex.ofReal_one,mul_one]
    change _≤∏k,F k
    rw [←Finset.mul_prod_erase Finset.univ F (Finset.mem_univ j)]
    nlinarith only [mul_le_mul_of_nonneg_left (hlo j)
      (Finset.prod_nonneg (s:=Finset.univ.erase j) (fun k _ => (norm_nonneg _ : 0≤F k)))]
  rw [←sum_sq_eq_card_mul_secondMoment hm q,mul_div_assoc,Finset.sum_mul]
  unfold directMajorant
  simp only [Complex.ofReal_one,mul_one]
  exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (prod j) (sq_nonneg _))

end Borcea.HighDrift
