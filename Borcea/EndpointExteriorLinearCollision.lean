import Borcea.EndpointExteriorCriticalCount
import Borcea.EndpointExteriorSublinear

namespace Borcea

private theorem linear_row_bound {H p : ℕ} (hp : p≤1) (u : ℂ)
    (hu : ‖u‖≤((H:ℝ)+2)/20) (l : ℕ) :
    ‖collisionRow H p l u‖ ≤ 1+((l:ℝ)+1)/20 := by
  rcases (show p=0 ∨ p=1 by omega) with rfl|rfl
  · norm_num [collisionRow,Finset.sum_range_succ,betaRadialCoeff_rising _ _ _ _ (Nat.zero_le H)]
    positivity
  have he : collisionRow H 1 l u = 1-((l:ℂ)+1)*(u/((H:ℂ)+2)) := by
    norm_num [collisionRow,Finset.sum_range_succ,betaRadialCoeff_rising _ _ _ _ (Nat.zero_le H),Nat.ascFactorial]
    ring
  rw [he]
  apply (norm_sub_le _ _).trans
  rw [norm_one,norm_mul,norm_div,show ‖(H:ℂ)+2‖=(H:ℝ)+2 by simpa using Complex.norm_natCast (H+2),
    show ‖(l:ℂ)+1‖=(l:ℝ)+1 by simpa using Complex.norm_natCast (l+1)]
  have hr : ‖u‖/((H:ℝ)+2) ≤ 1/20 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith only [mul_le_mul_of_nonneg_left hr (show (0:ℝ)≤l+1 by positivity)]

/-- On the archived exterior strips with n/a ≥ 20, the constant and linear
beta witnesses are impossible throughout the cutoff interval 1/a ≤ τ ≤ 0.55. -/
theorem endpointBeta_linear_collision_exclusion {n H p : ℕ} (hn : 300≤n) (hp : p≤1)
    {b : Fin H → ℂ} {u : ℂ} {a T : ℝ} (ha : 6≤a) (hK : 20*a≤n)
    (hT : 20/11≤T) (hTa : T≤a) (hc : H+p+1=n) (hu : ‖u‖≤a)
    (hbudget : (p:ℝ)*(a-T)+T*(∑ j, ‖b j‖) ≤ (n:ℝ)-1)
    (hb : ∀ j, ‖b j‖≤1+a/T)
    (habs : ‖∑ l ∈ Finset.range (H+1), betaSymmetric b l/(H.choose l:ℂ)*endpointBetaRow H p l u‖
       ≤ Real.exp (1-a)) : False := by
  let x := (∑ i, ‖b i‖)/(H:ℝ)
  let v := (∑ i,b i)/(H:ℂ)
  let A := 1+a/T
  have hH : 0<H := by omega
  have hHr : 0<(H:ℝ) := by exact_mod_cast hH
  have hN : (300:ℝ)≤n := by exact_mod_cast hn
  have hH2 : (n:ℝ)≤H+2 := by exact_mod_cast (show n≤H+2 by omega)
  have hs : 0≤∑ i,‖b i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hx : 0≤x := div_nonneg hs hHr.le
  have hxMax : x≤14/25 := by
    apply (div_le_iff₀ hHr).mpr
    linarith only [mul_le_mul_of_nonneg_right hT hs,hbudget,hH2,hN,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) p) (sub_nonneg.mpr hTa)]
  have hA : 0≤A := by
    dsimp [A]
    have ha0 : 0≤a := by linarith
    have hT0 : 0≤T := by linarith
    positivity
  have hAcap : A≤1+(11/20)*a := by
    have hTpos : 0<T := by linarith
    dsimp [A]; apply add_le_add_right
    rw [div_le_iff₀ hTpos]
    nlinarith only [mul_le_mul_of_nonneg_right hT (show 0≤a by linarith)]
  have hscale : x*(x+A)/(H:ℝ) ≤ 3/160 := by
    apply (div_le_iff₀ hHr).mpr
    have h := mul_le_mul hxMax (add_le_add hxMax hAcap) (add_nonneg hx hA) (by norm_num)
    linarith only [h,hN,hK,hH2]
  let X : ℝ := 14/25
  let g (k : ℕ) := ((k+2).choose 2:ℝ)*X^k+(3/20)*(((k+3).choose 3:ℝ)*X^k)
  let E := (1/(1-X)^3)+(3/20)*(1/(1-X)^4)
  have hX : ‖X‖<1 := by norm_num [X,Real.norm_eq_abs]
  have hg : HasSum g E := (hasSum_choose_mul_geometric_of_norm_lt_one 2 hX).add
    ((hasSum_choose_mul_geometric_of_norm_lt_one 3 hX).mul_left (3/20))
  have hsmall : ‖u‖≤((H:ℝ)+2)/20 := by linarith only [hu,hK,hH2]
  have hgmaj (k : ℕ) : ((k:ℝ)+1)*((k:ℝ)+2)/2*x^k*‖collisionRow H p (k+2) u‖ ≤ g k := by
    have hrow := linear_row_bound hp u hsmall (k+2)
    have hcoef : 0≤((k:ℝ)+1)*((k:ℝ)+2)/2 := by positivity
    apply (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxMax k) hcoef)
      hrow (norm_nonneg _) (by positivity)).trans_eq
    have hc2 : ((k+2).choose 2:ℝ)*2=((k:ℝ)+1)*((k:ℝ)+2) := by
      have hh := Nat.add_one_mul_choose_eq (k+1) 1
      simpa [mul_comm,add_assoc] using congrArg (fun t : ℕ => (t:ℝ)) hh.symm
    have hc3 : ((k+3).choose 3:ℝ)*3=(((k:ℝ)+3))*((k+2).choose 2:ℝ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq (k+2) 2).symm
    dsimp only [g,X]
    push_cast
    linear_combination ((14/25:ℝ)^k/2+(14/25:ℝ)^k*((k:ℝ)+3)/40)*(-hc2) -
      ((14/25:ℝ)^k/20)*hc3
  have herror := endpointBeta_collision_resummation hH b u hA hb
    (by change x<1; linarith only [hxMax]) hg hgmaj
  let I := ∑ l ∈ Finset.range (H+1), betaSymmetric b l/(H.choose l:ℂ)*endpointBetaRow H p l u
  let F := endpointBetaRow H p 0 (u/(1-v))/(1-v)
  change ‖I-F‖ ≤ x*(x+A)/H*E at herror
  have he : ‖I-F‖ ≤ 3/10 := by
    apply herror.trans
    have hE : E≤16 := by norm_num [E,X]
    have h := mul_le_mul hscale hE (by norm_num [E,X]) (by norm_num)
    linarith only [h]
  have hv : ‖v‖≤x := by
    dsimp [v,x]; rw [norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_sum_le _ _) hHr.le
  have hvL : 11/25≤‖1-v‖ := by
    have hh := norm_add_le (1-v) v
    rw [sub_add_cancel,norm_one] at hh
    linarith only [hh,hv,hxMax]
  have hvU : ‖1-v‖≤39/25 := by
    have hh := norm_sub_le (1:ℂ) v
    rw [norm_one] at hh
    linarith only [hh,hv,hxMax]
  have hvP : 0<‖1-v‖ := by linarith
  have hLead := endpointBeta_small_leading (H:=H) hp (u/(1-v)) (by
    rw [norm_div,div_le_iff₀ hvP]
    nlinarith only [hsmall,mul_le_mul_of_nonneg_left hvL (show (0:ℝ)≤H+2 by positivity),hHr])
  have hF : 8/25≤‖F‖ := by
    dsimp only [F]; rw [norm_div,le_div_iff₀ hvP]
    linarith only [hLead,hvU]
  have hI : ‖I‖≤1/100 := by
    apply habs.trans
    rw [show 1-a=-(a-1) by ring,Real.exp_neg,inv_eq_one_div]
    have h5 := Real.sum_le_exp_of_nonneg (x:=(5:ℝ)) (by norm_num) 8
    norm_num [Finset.sum_range_succ,Nat.factorial] at h5
    exact one_div_le_one_div_of_le (by norm_num) ((by linarith : (100:ℝ)≤Real.exp 5).trans
      (Real.exp_le_exp.mpr (by linarith)))
  have hh := norm_sub_le I (I-F)
  rw [sub_sub_cancel] at hh
  linarith only [hh,he,hF,hI]

/-- A violating mark with n/a ≥ 20 forces more than n/(12a) critical roots
into its open radius-20/11 disk. -/
theorem EndpointViolation.exterior_critical_count_twenty_elevenths {n : ℕ} (hn : 300≤n)
    {z : Fin n → ℂ} {i : Fin n} {a : ℝ} (V : EndpointViolation z i a)
    (ha : 6≤a) (hK : 20*a≤n) :
    (n:ℝ)<12*a*(((rootPoly z).derivative.roots.filter fun w => dist (z i) w < 20/11).card:ℝ) := by
  let T : ℝ := 20/11
  have hT : 0<T := by norm_num [T]
  obtain ⟨H,p,b,u,hp,hc,hu,hbudget,habs,hb,_⟩ := V.betaWitnessCounted (by omega) hT
  have hp2 : 2≤p := by
    by_contra! hbad
    exact endpointBeta_linear_collision_exclusion hn (by omega) ha hK (by rfl : 20/11≤T)
      (by dsimp [T]; linarith) hc hu hbudget hb habs
  have heq : p=((rootPoly z).derivative.roots.filter fun w => dist (z i) w < 20/11).card := by
    rw [hp]; apply congrArg Multiset.card; apply Multiset.filter_congr
    intro w hw
    have hfar := V.outside w (Polynomial.isRoot_of_mem_roots hw)
    rw [V.mark_eq,dist_eq_norm] at hfar ⊢
    rw [norm_inv,not_le,←one_div,one_div_lt_one_div hT (by linarith only [hfar])]
  rw [←heq]
  by_contra! hpa
  have hN : (300:ℝ)≤n := by exact_mod_cast hn
  have hcR : (H:ℝ)+p+1=n := by exact_mod_cast hc
  have hp0 := Nat.cast_nonneg (α:=ℝ) p
  have hpR : 72*(p:ℝ)≤n := by nlinarith only [hpa,mul_le_mul_of_nonneg_right ha hp0]
  have hH : 0<(H:ℝ) := by linarith only [hpR,hN,hcR]
  have hB : 0<(H:ℝ)+2 := by positivity
  let x := (∑ j,‖b j‖)/(H:ℝ)
  let v := (∑ j,b j)/(H:ℂ)
  let r := (p:ℝ)*‖u‖/((H:ℝ)+2)
  let A := 1+a/T
  have hA : 0≤A := by dsimp [A]; have ha0 := V.radius_pos; positivity
  have hx : 0≤x := by dsimp [x]; positivity
  have hxMax : x≤14/25 := by
    apply (div_le_iff₀ hH).mpr
    have hcost := mul_nonneg hp0 (show 0≤a-T by dsimp [T]; linarith)
    dsimp only [T] at hbudget hcost
    linarith only [hcost,hbudget,hcR,hpR,hN]
  have hscale : (p:ℝ)*a ≤ (9/100)*((H:ℝ)+2) := by nlinarith only [hpa,hpR,hcR,hN]
  have hrMax : r≤9/100 := (div_le_iff₀ hB).mpr ((mul_le_mul_of_nonneg_left hu hp0).trans hscale)
  have hAmax : A≤1+(11/400)*(n:ℝ) := by dsimp [A,T]; linarith only [hK]
  have hsmall : x*(x+A)/(H:ℝ) ≤ 1/50 := by
    apply (div_le_iff₀ hH).mpr
    have h := mul_le_mul hxMax (add_le_add hxMax hAmax) (add_nonneg hx hA) (by norm_num)
    linarith only [hN,h,hcR,hpR]
  let I := ∑ l ∈ Finset.range (H+1), betaSymmetric b l/(H.choose l:ℂ)*endpointBetaRow H p l u
  let F := endpointBetaRow H p 0 (u/(1-v))/(1-v)
  have he := endpointBeta_collision_geometric (p:=p) (by exact_mod_cast hH) b u hA hb
    (by change x+r<1; linarith only [hxMax,hrMax])
  change ‖I-F‖≤x*(x+A)/H*(1/(1-r-x)^3) at he
  have hE : 1/(1-r-x)^3 ≤ 24 := by
    have hh : (7:ℝ)/20 ≤ 1-r-x := by linarith only [hxMax,hrMax]
    have hcub := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤7/20) hh 3
    rw [div_le_iff₀ (pow_pos (by linarith only [hh]) 3)]
    linarith only [hcub]
  have hD : 0≤1-r-x := by linarith only [hxMax,hrMax]
  have hdiff : ‖I-F‖≤12/25 := he.trans ((mul_le_mul hsmall hE
    (one_div_nonneg.mpr (pow_nonneg hD 3)) (by norm_num)).trans_eq (by norm_num))
  have hv : ‖v‖≤x := by
    dsimp [v,x]; rw [norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_sum_le _ _) hH.le
  have hvL : 11/25≤‖1-v‖ := by
    have hh := norm_add_le (1-v) v
    rw [sub_add_cancel,norm_one] at hh
    linarith only [hh,hv,hxMax]
  have hvU : ‖1-v‖≤39/25 := by
    have hh := norm_sub_le (1:ℂ) v
    rw [norm_one] at hh
    linarith only [hh,hv,hxMax]
  have hvP : 0<‖1-v‖ := by linarith
  have hu' : ‖u/(1-v)‖ ≤ (25/11)*a := by
    rw [norm_div,div_le_iff₀ hvP]
    nlinarith only [hu,mul_le_mul_of_nonneg_right hvL V.radius_pos.le]
  have hpa' : (p:ℝ)*((25/11)*a) ≤ (21/100)*((H:ℝ)+2) := by nlinarith only [hscale,hB]
  have hLead := endpointBeta_leading_deficit H p hp2 (by positivity : 0<(25/11)*a) (u/(1-v)) hu' (by linarith only [hpa',hB])
  have hF : 1/2≤‖F‖ := by
    dsimp only [F]; rw [norm_div,le_div_iff₀ hvP]
    linarith only [hLead,hvU,(div_le_iff₀ hB).mpr hpa']
  have hI : ‖I‖≤1/100 := by
    apply habs.trans
    rw [show 1-a=-(a-1) by ring,Real.exp_neg,inv_eq_one_div]
    have h5 := Real.sum_le_exp_of_nonneg (x:=(5:ℝ)) (by norm_num) 8
    norm_num [Finset.sum_range_succ,Nat.factorial] at h5
    exact one_div_le_one_div_of_le (by norm_num) ((by linarith only [h5] : (100:ℝ)≤Real.exp 5).trans
      (Real.exp_le_exp.mpr (by linarith only [ha])))
  have hh := norm_sub_le I (I-F)
  rw [sub_sub_cancel] at hh
  linarith only [hh,hdiff,hF,hI]

/-- In particular, there are at least two critical points, counting
multiplicity, in the radius-20/11 disk on the entire six-to-thirteen strip. -/
theorem EndpointViolation.exterior_two_critical_points {n : ℕ} (hn : 300≤n)
    {z : Fin n → ℂ} {i : Fin n} {a : ℝ} (V : EndpointViolation z i a)
    (ha : 6≤a) (hK : 20*a≤n) :
    2 ≤ ((rootPoly z).derivative.roots.filter fun w => dist (z i) w < 20/11).card := by
  have h := V.exterior_critical_count_twenty_elevenths hn ha hK
  by_contra! hb
  have hh : (((rootPoly z).derivative.roots.filter fun w => dist (z i) w < 20/11).card:ℝ) ≤ 1 :=
    by exact_mod_cast (show ((rootPoly z).derivative.roots.filter fun w => dist (z i) w < 20/11).card ≤ 1 by omega)
  nlinarith only [h,hK,mul_le_mul_of_nonneg_left hh V.radius_pos.le,V.radius_pos]

end Borcea
