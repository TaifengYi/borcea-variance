import Borcea.EndpointExteriorCollisionSymbol

namespace Borcea

/-- The signed collision test for a physical beta witness. R and C come
from the positive-real polynomial certificate, S bounds the scaled mark,
and U,V may be rounded down as in the archived checker. -/
theorem endpointBeta_archived_collision {H p : ℕ} (hH : 0<H) (hp : 0<p)
    (d : Fin H → ℂ) (u : ℂ) {A R C η S U V : ℝ}
    (hA : 0≤A) (hd : ∀ j, ‖d j‖≤A) (hR : 0<R) (hC : 0<C) (hη : 0<η)
    (hU : 0<U) (hU1 : U<1) (hV : 0<V)
    (hu : (p:ℝ)*‖u‖/((H:ℝ)+2) ≤ S) (hS : S≤R*(1-U)) (hSC : S≤C*(1-V))
    (hsymbol : ∀ w : ℂ, ‖w‖≤R →
      η ≤ (((C:ℂ)-w)*endpointBetaRow H p 0 (-((H:ℂ)+2)*w/(p:ℂ))).re) :
    let x := (∑ i,‖d i‖)/(H:ℝ)
    let e := x/U
    let g := x/V
    let L := ‖endpointBetaRow H p 0 u‖
    let G := (1+e)/((1-e)*(1-g))
    let Q := G*(2/((1-e)^2*(1+e)*U^2) + 2/((1-e^2)*(1-g)*U*V) + 1/((1-g)^2*V^2))
    let I := ∑ l ∈ Finset.range (H+1), betaSymmetric d l/(H.choose l:ℂ)*endpointBetaRow H p l u
    x<U → x<V → η/(C+R)≤L ∧ L*(2-G)≤‖I‖ ∧
        L*((1-e)/((1+e)*(1+g))-(x*(x+A)/H)*Q) ≤ ‖I‖ := by
  intro x e g L G Q I hxU hxV
  let w := -(p:ℂ)*u/((H:ℂ)+2)
  let γ := (C:ℂ)-w
  let α := (C:ℂ)/γ
  have hH0 : (H:ℂ)+2 ≠0 := by exact_mod_cast (show (H:ℝ)+2≠0 by positivity)
  have hp0 : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hw : ‖w‖≤S := by simpa only [w,norm_div,norm_mul,norm_neg,Complex.norm_natCast,
    show ‖(H:ℂ)+2‖ = (H:ℝ)+2 by simpa using Complex.norm_natCast (H+2)] using hu
  have hwR : ‖w‖≤R := by nlinarith only [hw,hS,mul_pos hR hU]
  have hcN : ‖(C:ℂ)‖=C := by simp [Complex.norm_real,abs_of_pos hC]
  have hγL : C*V ≤ ‖γ‖ := by
    have h := norm_sub_norm_le (C:ℂ) w
    rw [hcN] at h
    change _≤‖(C:ℂ)-w‖
    nlinarith only [h,hw,hSC]
  have hγP : 0<‖γ‖ := (mul_pos hC hV).trans_le hγL
  have hγ := norm_pos_iff.mp hγP
  have hα : ‖α‖≤1/V := by
    dsimp only [α]; rw [norm_div,hcN,div_le_div_iff₀ hγP hV]; linarith only [hγL]
  have hγU : ‖γ‖≤C+R := by
    have h := norm_sub_le (C:ℂ) w
    rw [hcN] at h
    exact h.trans (add_le_add le_rfl hwR)
  have hs (t : ℂ) (ht : ‖t‖≤U) : η ≤ (collisionSymbol H p u γ α t).re := by
    have htn : 1-‖t‖≤‖1-t‖ := by simpa using norm_sub_norm_le (1:ℂ) t
    have htP : 0<‖1-t‖ := by linarith only [htn,ht,hU1]
    have ht0 := norm_pos_iff.mp htP
    have hwr : ‖w/(1-t)‖≤R := by
      rw [norm_div,div_le_iff₀ htP]
      nlinarith only [hw,hS,mul_le_mul_of_nonneg_left (show 1-U≤‖1-t‖ by linarith only [ht,htn]) hR.le]
    have hphys := hsymbol (w/(1-t)) hwr
    have he : -((H:ℂ)+2)*(w/(1-t))/(p:ℂ)=u/(1-t) := by
      dsimp only [w]; field_simp [hp0,hH0,ht0]
    rw [he] at hphys
    have hj : collisionSymbol H p u γ α t =
        ((C:ℂ)-w/(1-t))*endpointBetaRow H p 0 (u/(1-t)) := by
      unfold collisionSymbol; dsimp only [α]
      field_simp [hγ,ht0]
      dsimp only [γ]; ring
    rwa [hj]
  have hξ := hs 0 (by simpa using hU.le)
  have hL : η/(C+R)≤L := by
    apply (div_le_iff₀ (add_pos hC hR)).mpr
    have h := hξ.trans (Complex.re_le_norm _)
    simp only [collisionSymbol,mul_zero,sub_zero,mul_one,div_one,norm_mul] at h
    change η≤‖γ‖*L at h
    exact h.trans ((mul_le_mul_of_nonneg_right hγU (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hx : 0≤x := by dsimp [x]; positivity
  have he0 : 0≤e := div_nonneg hx hU.le
  have hg0 : 0≤g := div_nonneg hx hV.le
  have he1 : e<1 := (div_lt_one hU).mpr hxU
  have hg1 : g<1 := (div_lt_one hV).mpr hxV
  have heq : 1/U*x=e := by dsimp [e]; ring
  have hgq : 1/V*x=g := by dsimp [g]; ring
  have hres := collision_symbol_lower hH d hU hU1 hγ hα (hη.trans_le hξ)
    (fun t ht => (hs t (by simpa using ht)).trans' hη.le) hA hd hxU (hgq ▸ hg1)
  change L*(2-(2/(1-(1/U)*x)-1)/(1-(1/V)*x)) ≤ ‖I‖ ∧
    L*((1-(1/U)*x)/((1+(1/U)*x)*(1+(1/V)*x))-(x*(x+A)/H)*
      (2*(1/U)^2/((1-(1/U)*x)^3*(1-(1/V)*x))+
      2*(1/U)*(1/V)/((1-(1/U)*x)^2*(1-(1/V)*x)^2)+
      (2/(1-(1/U)*x)-1)*(1/V)^2/(1-(1/V)*x)^3))≤‖I‖ at hres
  rw [heq,hgq] at hres
  have heP : 0<1-e := by linarith
  have hgP : 0<1-g := by linarith
  have heQ : 0<1-e^2 := by nlinarith only [mul_pos heP (show 0<1+e by linarith)]
  have he' : 0<1+e := by linarith
  have hG : G=(2/(1-e)-1)/(1-g) := by
    dsimp only [G]; field_simp [heP.ne',hgP.ne']; ring
  have hQ : Q=2*(1/U)^2/((1-e)^3*(1-g)) + 2*(1/U)*(1/V)/((1-e)^2*(1-g)^2) +
      (2/(1-e)-1)*(1/V)^2/(1-g)^3 := by
    dsimp only [Q,G]
    field_simp [heP.ne',hgP.ne',heQ.ne',he'.ne',hU.ne',hV.ne']; ring
  exact ⟨hL,hG ▸ hres.1,hQ ▸ hres.2⟩

end Borcea
