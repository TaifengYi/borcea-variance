import Borcea.FiniteBeta
import Borcea.SignedBeta

/-! The signed finite-beta witness is extracted from the derivative of the
given polynomial, including multiplicities, the drift and the cutoff group. -/

namespace Borcea

private lemma signed_beta_partition {H p : ℕ} {a τ : ℝ} (ha : 1 < a) (hτ : 0 < τ)
    (v : Fin H → ℂ) (w : Fin p → ℂ)
    (hfs : ∀ j, 1 ≤ ‖(a:ℂ)-v j‖) (hfl : ∀ j, 1 ≤ ‖(a:ℂ)-w j‖)
    (hs : ∀ j, ‖((a:ℂ)-v j)⁻¹‖ ≤ τ) (hl : ∀ j, τ < ‖((a:ℂ)-w j)⁻¹‖)
    (hb : (∑ j, ‖v j‖)+(∑ j, ‖w j‖) ≤ (H:ℝ)+p) :
    (a-1)*(∑ j, ‖(a:ℂ)*((a:ℂ)-v j)⁻¹-1‖) ≤
      (a*τ-1)*((H:ℝ)-a*p)+a*((∑ j, (((a:ℂ)-v j)⁻¹).re)+(∑ j, (((a:ℂ)-w j)⁻¹).re)) := by
  classical
  let ζ := Fin.append v w
  let s := Finset.univ.map (Fin.castAddEmb p (n:=H))
  have hs' : s.card = H := by simp [s]
  have hl' : sᶜ.card = p := by rw [Finset.card_compl,hs',Fintype.card_fin]; omega
  have hf : ∀ j, 1 ≤ ‖(a:ℂ)-ζ j‖ := Fin.addCases (by simpa [ζ] using hfs) (by simpa [ζ] using hfl)
  have he := signed_beta_budget ha hτ ζ hf (by simpa [Fin.sum_univ_add,ζ] using hb) s (by
    apply Fin.addCases
    · intro j; simp [s,ζ]; simpa using hs j
    · intro j
      have hnot : Fin.natAdd H j ∉ s := by
        simp only [s,Finset.mem_map,Finset.mem_univ,true_and,not_exists]
        intro i e
        have := congrArg Fin.val e
        simp at this
        omega
      simp [hnot,ζ]; simpa using hl j)
  dsimp only at he
  rw [hs',hl',Fin.sum_univ_add] at he
  simpa [s,ζ] using he

structure SignedBetaWitness (n : ℕ) (a τ S : ℝ) where
  H : ℕ
  p : ℕ
  card_eq : H+p+1 = n
  displacement : Fin H → ℂ
  collapsed : ℂ
  radius : ‖collapsed‖ ≤ a
  budget : (a-1)*(∑ j, ‖displacement j‖) ≤ (a*τ-1)*((H:ℝ)-a*p)+a*S
  upper : ‖∑ l ∈ Finset.range (H+1), (betaSymmetric displacement l/(H.choose l:ℂ))*
      ∑ j ∈ Finset.range (p+1), (betaRadialCoeff H p l j:ℂ)*(-collapsed)^j‖ ≤ Real.exp (1-a)

/-- A possible normalized counterexample supplies the scalar beta witness,
using the actual sum of real reciprocal critical coordinates. -/
theorem physical_beta_witness {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) (i : Fin n) {a τ S : ℝ}
    (ha : 1 < a) (hτ : 0 < τ) (hi : z i=(a:ℂ)) (hmean : ∑ j, ‖z j‖ = n)
    (hfar : ∀ ξ, (rootPoly z).derivative.eval ξ=0 → 1 ≤ dist (a:ℂ) ξ)
    (hdrift : ((rootPoly z).derivative.roots.map (fun ξ => (((a:ℂ)-ξ)⁻¹).re)).sum ≤ S) :
    Nonempty (SignedBetaWitness n a τ S) := by
  classical
  let C := (rootPoly z).derivative.roots
  let q (ξ : ℂ) := ((a:ℂ)-ξ)⁻¹
  let small := C.filter fun ξ => ‖q ξ‖ ≤ τ
  let large := C.filter fun ξ => ¬‖q ξ‖ ≤ τ
  have hsplit : small+large=C := Multiset.filter_add_not _ _
  obtain ⟨v,hv⟩ := BorceaVariance.multiset_fin_enumeration small
  obtain ⟨w,hw⟩ := BorceaVariance.multiset_fin_enumeration large
  let H := small.card
  let p := large.card
  have hvj (j : Fin H) : v j ∈ small := by rw [← hv]; simp
  have hwj (j : Fin p) : w j ∈ large := by rw [← hw]; simp
  have hf (ξ : ℂ) (hξ : ξ ∈ C) : 1 ≤ ‖(a:ℂ)-ξ‖ := by
    simpa only [dist_eq_norm] using hfar ξ (Polynomial.isRoot_of_mem_roots hξ)
  have hfs (j : Fin H) : 1 ≤ ‖(a:ℂ)-v j‖ := hf _ (Multiset.mem_filter.mp (hvj j)).1
  have hfl (j : Fin p) : 1 ≤ ‖(a:ℂ)-w j‖ := hf _ (Multiset.mem_filter.mp (hwj j)).1
  have hsc (j : Fin H) : ‖q (v j)‖ ≤ τ := (Multiset.mem_filter.mp (hvj j)).2
  have hlc (j : Fin p) : τ < ‖q (w j)‖ := lt_of_not_ge (Multiset.mem_filter.mp (hwj j)).2
  have hen (f : ℂ → ℝ) : (C.map f).sum=(∑ j, f (v j))+(∑ j, f (w j)) := by
    rw [← hsplit,Multiset.map_add,Multiset.sum_add]
    conv_lhs => rw [← hv,← hw]
    simp [List.map_ofFn,List.sum_ofFn,Function.comp_def]
  have hcard : H+p+1=n := by
    have hr : C.card=n-1 := by
      dsimp only [C]; rw [BorceaVariance.roots_card,Polynomial.natDegree_derivative]; simp [rootPoly]
    have h := congrArg Multiset.card hsplit
    rw [Multiset.card_add,hr] at h
    change small.card+large.card+1=n
    omega
  have hnR : 1 < (n:ℝ) := by exact_mod_cast (show 1<n by omega)
  have hcr : (H:ℝ)+p+1=n := by exact_mod_cast hcard
  have hsum := critical_convex_average hn z (convexOn_norm (convex_univ : Convex ℝ (Set.univ : Set ℂ)))
    (fun _ => Set.mem_univ _) (Set.mem_univ _) norm_zero
  rw [hmean,div_self (by linarith),div_le_one (by linarith)] at hsum
  change (C.map norm).sum ≤ _ at hsum
  rw [hen] at hsum
  have hb := signed_beta_partition ha hτ v w hfs hfl hsc hlc (by linarith)
  change (C.map _).sum ≤ S at hdrift
  rw [hen] at hdrift
  let b (j : Fin H) := 1-(a:ℂ)*q (v j)
  let y (j : Fin p) := (a:ℂ)*q (w j)
  have ha0 := zero_lt_one.trans ha
  have hy (j : Fin p) : ‖y j‖ ≤ a := by
    have hq1 : ‖q (w j)‖ ≤ 1 := by simpa [q] using inv_le_one_of_one_le₀ (hfl j)
    simpa [y,norm_mul,abs_of_pos ha0] using mul_le_of_le_one_right ha0.le hq1
  obtain ⟨u,hu,hh⟩ := finite_beta_collapse b y ha0.le hy
  refine ⟨⟨H,p,hcard,b,u,hu,?_,?_⟩⟩
  · have hbb (j) : ‖b j‖ = ‖(a:ℂ)*((a:ℂ)-v j)⁻¹-1‖ := norm_sub_rev _ _
    simp_rw [hbb]
    exact hb.trans (add_le_add_right (mul_le_mul_of_nonneg_left hdrift ha0.le) _)
  · let G (t : ℝ) := (C.map (fun ξ => 1+q ξ*((-(a:ℂ))*t))).prod
    have hG (t : ℝ) : G t = (∏ j, (1-(t:ℂ)+(t:ℂ)*b j))*(∏ j, (1-(t:ℂ)*y j)) := by
      dsimp only [G]
      rw [← hsplit,Multiset.map_add,Multiset.prod_add]
      conv_lhs => rw [← hv,← hw]
      simp only [Multiset.map_coe,Multiset.prod_coe,List.map_ofFn,List.prod_ofFn,Function.comp_def]
      congr 1 <;> apply Finset.prod_congr rfl <;> intro j _ <;> dsimp [b,y] <;> ring
    have h := exterior_primitive_bound hn z i 0 (by simpa [hi] using ha0.ne') (by simpa using hmean)
      (fun ξ hξ => by rw [hi]; exact hfar ξ hξ)
    rw [hi] at h
    simp only [zero_sub,dist_zero_right,Complex.norm_real,Real.norm_of_nonneg ha0.le] at h
    change (n:ℝ)*‖∫ t : ℝ in 0..1, G t‖ ≤ Real.exp (1-a) at h
    have hnorm : ‖(H:ℂ)+1‖=(H:ℝ)+1 := by simpa using Complex.norm_natCast (H+1)
    rw [← hh,norm_mul,hnorm]
    simp_rw [← hG]
    have hp0 : 0 ≤ (p:ℝ) := Nat.cast_nonneg _
    exact (mul_le_mul_of_nonneg_right (by linarith : (H:ℝ)+1 ≤ n) (norm_nonneg _)).trans h

end Borcea
