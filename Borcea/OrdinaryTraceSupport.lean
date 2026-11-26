import Borcea.ReciprocalTrace
import Borcea.SeventeenTenths
import Borcea.FiniteProduct

namespace Borcea.FiniteExclusions

open Polynomial BorceaVariance

/-- The ordinary first and second inverse traces for the same enumeration
of critical points used by the finite-exponent checker. -/
theorem ordinary_trace_rows {m : ℕ} (hm : 0<m) (z : Fin (m+1) → ℂ) (i : Fin (m+1))
    (a : ℝ) (hi : z i=(a:ℂ)) (hd : (rootPoly z).derivative.eval (z i)≠0)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (b : ℝ) (hb : b≤(mean (reciprocalFamily a ζ)).re) :
    let u := fun j => ((a:ℂ)-z (i.succAbove j))⁻¹
    let q := reciprocalFamily a ζ
    (∑j,(u j).re)=(m:ℝ)*(mean q).re/2 ∧
    (∑j,((u j)^2).re) ≤ (m:ℝ)*(secondMoment q-(m:ℝ)/4*(2*(max b 0)^2-‖mean q‖^2))/3 := by
  intro u q
  let x := fun j => z (i.succAbove j)
  let Q := rootPoly x
  have fac : rootPoly z=(X-C (a:ℂ))*Q := by
    simp only [Q,rootPoly,Fin.prod_univ_succAbove (fun j => X-C (z j)) i,hi,x]
  have hd' : Q.eval (a:ℂ)≠0 := by simpa only [hi,fac,derivative_mul,derivative_X_sub_C,
    one_mul,eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero] using hd
  have hfirst := marked_first_reciprocal_trace Q (a:ℂ) hd'
  rw [← fac] at hfirst
  have qroots : Q.roots=(List.ofFn x : List ℂ) := rootPoly_roots_eq x
  have trace1 : reciprocalTrace (a:ℂ) (rootPoly z).derivative.roots 1=(m:ℂ)*mean q := by
    simpa [reciprocalTrace,← hζ,q,reciprocalFamily,List.map_ofFn,List.sum_ofFn,Function.comp_def]
      using (sum_eq_card_mul_mean hm q)
  have u1 : reciprocalTrace (a:ℂ) Q.roots 1=∑j,u j := by
    simp [qroots,reciprocalTrace,u,x,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  have u2 : reciprocalTrace (a:ℂ) Q.roots 2=∑j,(u j)^2 := by
    simp [qroots,reciprocalTrace,u,x,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  have hdeg : Q.natDegree=m := by simp [Q,rootPoly]
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hr : (((m:ℂ)*mean q).re)=(m:ℝ)*(mean q).re := by simp [Complex.mul_re]
  have h2 := marked_second_trace_bound Q (a:ℂ) hd' (by omega) b
  dsimp only at h2
  rw [← fac,trace1,u2,hdeg,hr,norm_mul,Complex.norm_natCast] at h2
  have hs : ((rootPoly z).derivative.roots.map (fun y => ‖((a:ℂ)-y)⁻¹‖^2)).sum =
      (m:ℝ)*secondMoment q := by
    simpa [← hζ,q,reciprocalFamily,List.map_ofFn,List.sum_ofFn,Function.comp_def]
      using (sum_sq_eq_card_mul_secondMoment hm q)
  rw [hs] at h2
  simp only [mul_div_cancel_left₀ _ hmR.ne',Complex.re_sum] at h2
  constructor
  · rw [trace1,u1] at hfirst
    have e := congrArg Complex.re hfirst
    rw [hr] at e
    norm_num [Complex.re_sum,Complex.mul_re] at e
    linarith
  · have h := (div_le_iff₀ hmR).mp (h2 hb)
    linarith only [h]

/-- Any verified scalar support inequality bounds the critical log product.
The two inverse terms use the exact first and second marked traces. -/
theorem ordinary_trace_log_support {m : ℕ} (hm : 0<m)
    (z : Fin (m+1) → ℂ) (i : Fin (m+1)) (a : ℝ) (ha : 0≤a) (hi : z i=(a:ℂ))
    (hc : ∑j,z j=0) (hd : (rootPoly z).derivative.eval (z i)≠0)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {C k d ℓ L t b budget : ℝ} (hk : 0≤k) (hℓ : 0≤ℓ) (hL : 0≤L)
    (hbudget : ∑j, ‖z j‖^t≤budget) (hb : b≤(mean (reciprocalFamily a ζ)).re)
    (row : ∀j : Fin m, let x := z (i.succAbove j)
      let w := ((a:ℂ)-x)⁻¹
      Real.log ‖(a:ℂ)-x‖-k*w.re-ℓ*(w^2).re+d*x.re-L*‖x‖^t ≤ C) :
    let q := reciprocalFamily a ζ
    Real.log ((m:ℝ)+1) + (∑j,Real.log ‖(a:ℂ)-ζ j‖) ≤
      (m:ℝ)*C+d*a+k*(m:ℝ)*‖mean q‖/2+L*(budget-a^t)+
      ℓ*(m:ℝ)*(secondMoment q-(m:ℝ)/4*(2*(max b 0)^2-‖mean q‖^2))/3 := by
  intro q
  let x := fun j => z (i.succAbove j)
  let u := fun j => ((a:ℂ)-x j)⁻¹
  have hp : ‖(rootPoly z).derivative.eval (z i)‖ = ∏j,‖(a:ℂ)-x j‖ := by
    let Q := rootPoly x
    have fac : rootPoly z=(X-Polynomial.C (a:ℂ))*Q := by
      simp only [Q,rootPoly,Fin.prod_univ_succAbove (fun j => X-Polynomial.C (z j)) i,hi,x]
    rw [fac,hi,derivative_mul,derivative_X_sub_C,one_mul]
    simp [Q,rootPoly,eval_prod,norm_prod]
  have hp' : ‖(rootPoly z).derivative.eval (z i)‖ = ((m:ℝ)+1)*(∏j,‖(a:ℂ)-ζ j‖) := by
    simpa [← hζ,hi,dist_eq_norm,List.map_ofFn,List.prod_ofFn,Function.comp_def]
      using norm_derivative_eq_critical_product z (z i)
  have logs : Real.log ((m:ℝ)+1)+(∑j,Real.log ‖(a:ℂ)-ζ j‖) =
      ∑j,Real.log ‖(a:ℂ)-x j‖ := by
    have pn := norm_ne_zero_iff.mpr hd
    have px := hp ▸ pn
    have pζ := (mul_ne_zero_iff.mp (hp' ▸ pn)).2
    have h := congrArg Real.log (hp'.symm.trans hp)
    rwa [Real.log_mul (by positivity) pζ,
      Real.log_prod (Finset.prod_ne_zero_iff.mp pζ),Real.log_prod (Finset.prod_ne_zero_iff.mp px)] at h
  rw [logs]
  have xcent : (∑j,(x j).re) = -a := by
    rw [Fin.sum_univ_succAbove z i,hi] at hc
    have he := congrArg Complex.re hc
    simp only [Complex.add_re,Complex.re_sum,Complex.zero_re,Complex.ofReal_re] at he
    dsimp [x]; linarith only [he]
  have xt : (∑j, ‖x j‖^t) ≤ budget-a^t := by
    rw [Fin.sum_univ_succAbove (fun j => ‖z j‖^t) i,hi,Complex.norm_real,Real.norm_of_nonneg ha] at hbudget
    dsimp [x]; linarith only [hbudget]
  obtain ⟨h1,h2⟩ := ordinary_trace_rows hm z i a hi hd ζ hζ b hb
  change (∑j,(u j).re)=_ at h1
  change (∑j,((u j)^2).re)≤_ at h2
  have r1 := mul_le_mul_of_nonneg_left (Complex.re_le_norm (mean q)) (Nat.cast_nonneg (α:=ℝ) m)
  have hfirst : k*(∑j,(u j).re) ≤ k*((m:ℝ)*‖mean q‖/2) :=
    mul_le_mul_of_nonneg_left (h1.trans_le (by linarith only [r1])) hk
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun (j : Fin m) _ => row j)
  change (∑j, (Real.log ‖(a:ℂ)-x j‖-k*(u j).re-ℓ*((u j)^2).re+d*(x j).re-L*‖x j‖^t)) ≤ _ at hs
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,xcent] at hs
  linarith only [hs,hfirst,mul_le_mul_of_nonneg_left h2 hℓ,mul_le_mul_of_nonneg_left xt hL]

end Borcea.FiniteExclusions
