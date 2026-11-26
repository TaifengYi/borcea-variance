import Borcea.LowDegreeCoverPhysical
import Borcea.OrdinaryTraceSupport
import BorceaVariance.SmallDegree.RootProduct
import BorceaVariance.SmallDegree.StableProduct

namespace Borcea.LowDegreeCover
open BorceaVariance Polynomial

noncomputable def Configuration.offset {m : ℕ} (w : Configuration m) (j : Fin m) : ℂ :=
  (w.a:ℂ)-w.z (w.mark.succAbove j)

noncomputable def Configuration.energy {m : ℕ} (w : Configuration m) : ℝ :=
  (∑ j, ‖w.z j‖^2)/((m:ℝ)+1)

theorem Configuration.offset_moments {m : ℕ} (hm : 0<m) (w : Configuration m)
    (hc : ∑ j, w.z j=0) :
    mean w.offset = ((((m:ℝ)+1)/m*w.a:ℝ):ℂ) ∧
    secondMoment w.offset = ((m:ℝ)+1)/m*(w.energy+w.a^2) := by
  have hm' : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  have hsum : (w.a:ℂ)+(∑ j, w.z (w.mark.succAbove j))=0 := by
    rwa [Fin.sum_univ_succAbove w.z w.mark,w.atMark] at hc
  have hA := normalized_root_mean (n:=m+1) (by omega) w.a _ hsum
  constructor
  · change mean (fun j => (w.a:ℂ)-w.z (w.mark.succAbove j)) = _
    simpa [rootMean,div_mul_eq_mul_div] using hA
  · have tot := QuadraticTangZhang.centered_sum_norm_sq w.z hc (w.a:ℂ) 1
    simp only [Complex.ofReal_one,one_mul,one_pow,Nat.cast_add,Nat.cast_one,
      Complex.norm_real,Real.norm_of_nonneg w.nonneg] at tot
    rw [Fin.sum_univ_succAbove (fun j => ‖(w.a:ℂ)-w.z j‖^2) w.mark,w.atMark] at tot
    simp only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add] at tot
    have h2 := sum_sq_eq_card_mul_secondMoment hm w.offset
    change (∑ j, ‖(w.a:ℂ)-w.z (w.mark.succAbove j)‖^2)=_ at h2
    rw [h2] at tot
    unfold Configuration.energy
    field_simp [hm',(by positivity : (m:ℝ)+1≠0)]
    nlinarith only [tot]

theorem Configuration.offset_product {m : ℕ} (hm : 0<m) (w : Configuration m) :
    (∀ j, w.offset j≠0) ∧ mean (fun j => (w.offset j)⁻¹)=mean w.q/2 ∧
    (∏ j, ‖w.offset j‖^2)*(∏ j, ‖w.q j‖^2)=((m:ℝ)+1)^2 := by
  let x := fun j => w.z (w.mark.succAbove j)
  let Q := rootPoly x
  have fac : rootPoly w.z=(X-C (w.a:ℂ))*Q := by
    simp only [Q,rootPoly,Fin.prod_univ_succAbove (fun j => X-C (w.z j)) w.mark,w.atMark,x]
  have heval : (rootPoly w.z).derivative.eval (w.z w.mark)=Q.eval (w.a:ℂ) := by
    simp [fac,w.atMark,derivative_mul]
  have hd' : Q.eval (w.a:ℂ)≠0 := heval ▸ w.simple
  have hprod : ‖(rootPoly w.z).derivative.eval (w.z w.mark)‖ = ∏j,‖w.offset j‖ := by
    rw [heval]
    simp [Q,rootPoly,eval_prod,norm_prod,Configuration.offset,x]
  have hnon := Finset.prod_ne_zero_iff.mp (hprod ▸ norm_ne_zero_iff.mpr w.simple)
  refine ⟨fun j => norm_ne_zero_iff.mp (hnon j (Finset.mem_univ j)),?_,?_⟩
  · have trace := Borcea.marked_first_reciprocal_trace Q (w.a:ℂ) hd'
    have hr : Q.roots=(List.ofFn x : List ℂ) := rootPoly_roots_eq x
    rw [← fac,hr,← w.enumeration] at trace
    simp [Borcea.reciprocalTrace,List.map_ofFn,List.sum_ofFn,Function.comp_def] at trace
    have hq := sum_eq_card_mul_mean hm w.q
    have hd := sum_eq_card_mul_mean hm (fun j => (w.offset j)⁻¹)
    change (∑ j, (w.offset j)⁻¹)=_ at hd
    change (∑ j, w.q j)=2*(∑ j, (w.offset j)⁻¹) at trace
    rw [hq,hd] at trace
    have hmC : (m:ℂ)≠0 := by exact_mod_cast hm.ne'
    apply mul_left_cancel₀ hmC
    linear_combination -trace/2
  · have hp : ‖(rootPoly w.z).derivative.eval (w.z w.mark)‖ =
        ((m:ℝ)+1)*(∏j,‖(w.a:ℂ)-w.critical j‖) := by
      simpa [← w.enumeration,w.atMark,dist_eq_norm,List.map_ofFn,List.prod_ofFn,Function.comp_def]
        using norm_derivative_eq_critical_product w.z (w.z w.mark)
    have hfar : ∀ j, ‖(w.a:ℂ)-w.critical j‖≠0 := fun j => (zero_lt_one.trans (w.far j)).ne'
    rw [Finset.prod_pow,Finset.prod_pow,← mul_pow,← hprod,hp]
    congr 1
    simp only [Configuration.q,reciprocalFamily,norm_inv,Finset.prod_inv_distrib,mul_assoc,
      mul_inv_cancel₀ (Finset.prod_ne_zero_iff.mpr (fun j _ => hfar j)),mul_one]

end Borcea.LowDegreeCover
