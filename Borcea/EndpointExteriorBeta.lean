import Borcea.EndpointShortcut

/-! Finite-beta necessary conditions in median normalization. -/

namespace Borcea

noncomputable def endpointBetaRow (H p l : ℕ) (u : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (p+1), (betaRadialCoeff H p l j:ℂ)*(-u)^j

private theorem cutoff_inverse_projection (d : ℂ) {T : ℝ} (h1 : 1≤‖d‖) (hT : ‖d‖≤T) :
    d.re ≤ T*d⁻¹.re+T-1 := by
  have hd : 0<‖d‖ := by linarith
  have hab : |‖d‖^2-T| ≤ (T-1)*‖d‖ := by
    apply abs_le.mpr
    constructor
    · nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (show 0≤‖d‖+T by linarith)]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hT) (show 0≤‖d‖+1 by linarith)]
  have h := (le_abs_self ((‖d‖^2-T)*d.re)).trans (by
    rw [abs_mul]
    exact mul_le_mul hab (Complex.abs_re_le_norm d) (abs_nonneg _) (mul_nonneg (by linarith) hd.le) :
    |(‖d‖^2-T)*d.re| ≤ ((T-1)*‖d‖)*‖d‖)
  rw [Complex.inv_re,Complex.normSq_eq_norm_sq]
  field_simp
  nlinarith only [h]
/-- Partition the actual critical points at the reciprocal cutoff `1/T`,
collapse the large factors, and retain the joint budget for the small factors. -/
theorem EndpointViolation.betaWitnessCounted {n : ℕ} (hn : 2 ≤ n)
    {z : Fin n → ℂ} {i : Fin n} {a : ℝ} (V : EndpointViolation z i a)
    {T : ℝ} (hT : 0 < T) :
    ∃ (H p : ℕ) (b : Fin H → ℂ) (u : ℂ),
      p = ((rootPoly z).derivative.roots.filter fun w => ¬ ‖((a:ℂ)-w)⁻¹‖ ≤ 1/T).card ∧
      H+p+1=n ∧ ‖u‖ ≤ a ∧ (p:ℝ)*(a-T)+T*(∑ j, ‖b j‖) ≤ (n:ℝ)-1 ∧
      ‖∑ l ∈ Finset.range (H+1),
        betaSymmetric b l/(H.choose l:ℂ)*endpointBetaRow H p l u‖ ≤ Real.exp (1-a) ∧
      (∀ j, ‖b j‖ ≤ 1+a/T) ∧
      (1≤T → T≤a → T*(a-1)*(∑ j, ‖b j‖) ≤ (a-T)*((H:ℝ)-(p:ℝ)*a)+
        a*T*((rootPoly z).derivative.roots.map (fun w => (((a:ℂ)-w)⁻¹).re)).sum) := by
  classical
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have ha0 := V.radius_pos
  let C := (rootPoly z).derivative.roots
  let q (ξ : ℂ) := ((a:ℂ)-ξ)⁻¹
  let small := C.filter fun ξ => ‖q ξ‖ ≤ 1/T
  let large := C.filter fun ξ => ¬ ‖q ξ‖ ≤ 1/T
  let H := small.card
  let p := large.card
  have hsplit : small+large=C := Multiset.filter_add_not _ _
  obtain ⟨v,hv⟩ := BorceaVariance.multiset_fin_enumeration small
  obtain ⟨w,hw⟩ := BorceaVariance.multiset_fin_enumeration large
  have hvj (j : Fin H) : v j ∈ small := by rw [← hv]; simp
  have hwj (j : Fin p) : w j ∈ large := by rw [← hw]; simp
  have hcard : H+p+1=n := by
    have hc : C.card = n-1 := by
      dsimp [C]; rw [BorceaVariance.roots_card,Polynomial.natDegree_derivative]; simp [rootPoly]
    have hs := congrArg Multiset.card hsplit
    rw [Multiset.card_add,hc] at hs
    change small.card+large.card+1=n
    omega
  have hsum := critical_convex_average (by omega : 2 ≤ n) z
    (convexOn_norm (convex_univ : Convex ℝ (Set.univ : Set ℂ)))
    (fun _ => Set.mem_univ _) (Set.mem_univ _) norm_zero
  rw [V.total,div_self (by linarith),div_le_one (by linarith)] at hsum
  change (C.map norm).sum ≤ (n:ℝ)-1 at hsum
  rw [← hsplit,Multiset.map_add,Multiset.sum_add] at hsum
  conv at hsum => lhs; rw [← hv,← hw]
  simp only [Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn,Function.comp_def] at hsum
  have hsc (j : Fin H) : ‖q (v j)‖ ≤ 1/T := (Multiset.mem_filter.mp (hvj j)).2
  have hlc (j : Fin p) : 1/T < ‖q (w j)‖ := lt_of_not_ge (Multiset.mem_filter.mp (hwj j)).2
  have far (ξ : ℂ) (hξ : ξ ∈ C) : 1 ≤ ‖(a:ℂ)-ξ‖ := by
    simpa only [V.mark_eq,dist_eq_norm] using (V.outside ξ (Polynomial.isRoot_of_mem_roots hξ)).le
  have hwl (j : Fin p) : a-T ≤ ‖w j‖ := by
    have h := hlc j
    rw [show q (w j)=_ from rfl,norm_inv,← one_div,lt_div_iff₀ (by
      linarith [far _ (Multiset.mem_filter.mp (hwj j)).1])] at h
    have ht := norm_sub_norm_le (a:ℂ) (w j)
    rw [Complex.norm_real,Real.norm_of_nonneg ha0.le] at ht
    have hdist : ‖(a:ℂ)-w j‖ < T := (div_lt_one hT).mp (by simpa only [one_div,div_eq_mul_inv,one_mul,mul_one,mul_comm] using h)
    linarith
  have hrest := Finset.sum_nonneg (s:=Finset.univ) (fun (j:Fin H) _ => norm_nonneg (v j))
  have hpc := Finset.sum_le_sum (s:=Finset.univ) (fun (j:Fin p) _ => hwl j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hpc
  let b (j : Fin H) := 1-(a:ℂ)*q (v j)
  let y (j : Fin p) := (a:ℂ)*q (w j)
  have hb (j : Fin H) : ‖b j‖ ≤ ‖v j‖/T := by
    have hne : (a:ℂ)-v j ≠ 0 := norm_pos_iff.mp (by
      linarith [far _ (Multiset.mem_filter.mp (hvj j)).1])
    have he : b j = -v j*q (v j) := by dsimp [b,q]; field_simp; ring
    rw [he,norm_mul,norm_neg,div_eq_mul_inv]
    simpa only [one_div] using mul_le_mul_of_nonneg_left (hsc j) (norm_nonneg _)
  have hy (j : Fin p) : ‖y j‖ ≤ a := by
    have hq : ‖q (w j)‖ ≤ 1 := by
      simpa [q] using inv_le_one_of_one_le₀ (far _ (Multiset.mem_filter.mp (hwj j)).1)
    simpa [y,norm_mul,abs_of_pos ha0] using mul_le_of_le_one_right ha0.le hq
  obtain ⟨u,hu,hcollapse⟩ := finite_beta_collapse b y ha0.le hy
  let G (t : ℝ) := (C.map (fun ξ => 1+q ξ*((-(a:ℂ))*t))).prod
  have hG (t : ℝ) : G t = (∏ j, (1-(t:ℂ)+(t:ℂ)*b j))*(∏ j, (1-(t:ℂ)*y j)) := by
    dsimp only [G]
    rw [← hsplit,Multiset.map_add,Multiset.prod_add]
    conv_lhs => rw [← hv,← hw]
    simp only [Multiset.map_coe,Multiset.prod_coe,List.map_ofFn,List.prod_ofFn,Function.comp_def]
    congr 1 <;> apply Finset.prod_congr rfl <;> intro j _ <;> dsimp [b,y] <;> ring
  have hupp := exterior_primitive_bound (by omega : 2 ≤ n) z i 0 (by simpa [V.mark_eq] using ha0.ne')
    (by simpa using V.total) (fun ξ hξ => (V.outside ξ hξ).le)
  rw [V.mark_eq] at hupp
  simp only [zero_sub,dist_zero_right,Complex.norm_real,Real.norm_of_nonneg ha0.le] at hupp
  change (n:ℝ)*‖∫ t : ℝ in 0..1, G t‖ ≤ Real.exp (1-a) at hupp
  simp_rw [← hG] at hcollapse
  have hnorm : ‖(H:ℂ)+1‖ = (H:ℝ)+1 := by simpa using Complex.norm_natCast (H+1)
  have hab := congrArg norm hcollapse
  rw [norm_mul,hnorm] at hab
  change ((H:ℝ)+1) * _ = ‖∑ l ∈ Finset.range (H+1),
    betaSymmetric b l/(H.choose l:ℂ) * endpointBetaRow H p l u‖ at hab
  have hcR : (H:ℝ)+p+1=n := by exact_mod_cast hcard
  have haI := mul_le_mul_of_nonneg_right (show (H:ℝ)+1 ≤ n by
    linarith [Nat.cast_nonneg (α:=ℝ) p]) (norm_nonneg (∫ t : ℝ in 0..1, G t))
  have hsumB := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hb j)
  rw [← Finset.sum_div, le_div_iff₀ hT] at hsumB
  have hmxb (j : Fin H) : ‖b j‖ ≤ 1+a/T := by
    have hh := norm_sub_le (1:ℂ) ((a:ℂ)*q (v j))
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha0.le] at hh
    apply hh.trans
    rw [div_eq_mul_inv,←one_div]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hsc j) ha0.le)
  refine ⟨H,p,b,u,rfl,hcard,hu,by linarith only [hpc,hsumB,hsum],hab ▸ haI.trans hupp,hmxb,?_⟩
  intro hT1 _hTa
  have hlarge (j : Fin p) : a-T*(q (w j)).re-T+1 ≤ ‖w j‖ := by
    have hd1 := far _ (Multiset.mem_filter.mp (hwj j)).1
    have hdT : ‖(a:ℂ)-w j‖ ≤ T := by
      have h := hlc j
      rw [show q (w j)=_ from rfl,norm_inv,←one_div] at h
      by_contra! hbad
      exact (not_lt_of_ge (one_div_le_one_div_of_le hT hbad.le)) h
    have h := cutoff_inverse_projection ((a:ℂ)-w j) hd1 hdT
    change ((a:ℂ)-w j).re ≤ T*(q (w j)).re+T-1 at h
    rw [Complex.sub_re,Complex.ofReal_re] at h
    linarith only [h,Complex.re_le_norm (w j)]
  have hsmall (j : Fin H) : 1-a*(q (v j)).re ≤ ‖b j‖ := by
    simpa only [b,Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero] using Complex.re_le_norm (b j)
  have hLg := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hlarge j)
  have hSm := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hsmall j)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,←Finset.mul_sum] at hLg hSm
  have hsplit' : ((rootPoly z).derivative.roots.map (fun w => (((a:ℂ)-w)⁻¹).re)).sum =
      (∑ j, (q (v j)).re)+∑ j, (q (w j)).re := by
    change (C.map (fun t => (q t).re)).sum=_
    rw [←hsplit,Multiset.map_add,Multiset.sum_add]
    conv_lhs => rw [←hv,←hw]
    simp only [Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  rw [hsplit']
  have hh : T*(∑ j, ‖b j‖) ≤ (n:ℝ)-1-((p:ℝ)*a-T*(∑ j, (q (w j)).re)-(p:ℝ)*T+p) := by
    linarith only [hsumB,hsum,hLg]
  nlinarith only [mul_le_mul_of_nonneg_left hh ha0.le,mul_le_mul_of_nonneg_left hSm hT.le,
    congrArg (fun x:ℝ => a*x) hcR]

theorem EndpointViolation.betaWitnessSignedWithMax {n : ℕ} (hn : 2 ≤ n)
    {z : Fin n → ℂ} {i : Fin n} {a : ℝ} (V : EndpointViolation z i a)
    {T : ℝ} (hT : 0 < T) :
    ∃ (H p : ℕ) (b : Fin H → ℂ) (u : ℂ),
      H+p+1=n ∧ ‖u‖ ≤ a ∧ (p:ℝ)*(a-T)+T*(∑ j, ‖b j‖) ≤ (n:ℝ)-1 ∧
      ‖∑ l ∈ Finset.range (H+1),
        betaSymmetric b l/(H.choose l:ℂ)*endpointBetaRow H p l u‖ ≤ Real.exp (1-a) ∧
      (∀ j, ‖b j‖ ≤ 1+a/T) ∧
      (1≤T → T≤a → T*(a-1)*(∑ j, ‖b j‖) ≤ (a-T)*((H:ℝ)-(p:ℝ)*a)+
        a*T*((rootPoly z).derivative.roots.map (fun w => (((a:ℂ)-w)⁻¹).re)).sum) := by
  obtain ⟨H,p,b,u,_,h⟩ := V.betaWitnessCounted hn hT
  exact ⟨H,p,b,u,h⟩

theorem EndpointViolation.betaWitnessSigned {n : ℕ} (hn : 2 ≤ n)
    {z : Fin n → ℂ} {i : Fin n} {a : ℝ} (V : EndpointViolation z i a)
    {T : ℝ} (hT : 0 < T) :
    ∃ (H p : ℕ) (b : Fin H → ℂ) (u : ℂ),
      H+p+1=n ∧ ‖u‖ ≤ a ∧ (p:ℝ)*(a-T)+T*(∑ j, ‖b j‖) ≤ (n:ℝ)-1 ∧
      ‖∑ l ∈ Finset.range (H+1),
        betaSymmetric b l/(H.choose l:ℂ)*endpointBetaRow H p l u‖ ≤ Real.exp (1-a) ∧
      (1≤T → T≤a → T*(a-1)*(∑ j, ‖b j‖) ≤ (a-T)*((H:ℝ)-(p:ℝ)*a)+
        a*T*((rootPoly z).derivative.roots.map (fun w => (((a:ℂ)-w)⁻¹).re)).sum) := by
  obtain ⟨H,p,b,u,hcard,hu,hbudget,habs,_,hsign⟩ := V.betaWitnessSignedWithMax hn hT
  exact ⟨H,p,b,u,hcard,hu,hbudget,habs,hsign⟩

theorem EndpointViolation.betaWitness {n : ℕ} (hn : 2 ≤ n)
    {z : Fin n → ℂ} {i : Fin n} {a : ℝ} (V : EndpointViolation z i a)
    {T : ℝ} (hT : 0 < T) :
    ∃ (H p : ℕ) (b : Fin H → ℂ) (u : ℂ),
      H+p+1=n ∧ ‖u‖ ≤ a ∧ (p:ℝ)*(a-T)+T*(∑ j, ‖b j‖) ≤ (n:ℝ)-1 ∧
      ‖∑ l ∈ Finset.range (H+1),
        betaSymmetric b l/(H.choose l:ℂ)*endpointBetaRow H p l u‖ ≤ Real.exp (1-a) := by
  obtain ⟨H,p,b,u,hcard,hu,hbudget,habs,_⟩ := V.betaWitnessSigned hn hT
  exact ⟨H,p,b,u,hcard,hu,hbudget,habs⟩

end Borcea
