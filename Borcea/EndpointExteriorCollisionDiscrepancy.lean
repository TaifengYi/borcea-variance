import Borcea.EndpointExteriorBeta
import Borcea.EndpointExteriorTailMoment
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Borcea
open Finset

private theorem marked_subset_count {H : ℕ} {R : Type*} [CommSemiring R] (b : Fin H → R) (k : ℕ) :
    ∑ s∈univ.powersetCard k, ∑ i∈univ\s, b i*(∏ j∈s,b j) =
      ((k: R)+1)*∑ s∈univ.powersetCard (k+1), ∏ j∈s,b j := by
  classical
  let U (k : ℕ) := (univ : Finset (Fin H)).powersetCard k
  let D := (U k).sigma (fun s => univ\s)
  let E := (U (k+1)).sigma (fun s => s)
  let I (w : (Σ _ : Finset (Fin H), Fin H)) := (⟨insert w.2 w.1,w.2⟩ : (Σ _ : Finset (Fin H), Fin H))
  let J (w : (Σ _ : Finset (Fin H), Fin H)) := (⟨w.1.erase w.2,w.2⟩ : (Σ _ : Finset (Fin H), Fin H))
  have hd {w : (Σ _ : Finset (Fin H), Fin H)} : w∈D ↔ w.1.card=k ∧ w.2∉w.1 := by
    simp [D,U,Finset.mem_powersetCard,Finset.mem_sigma]
  have he {w : (Σ _ : Finset (Fin H), Fin H)} : w∈E ↔ w.1.card=k+1 ∧ w.2∈w.1 := by
    simp [E,U,Finset.mem_powersetCard,Finset.mem_sigma]
  have hcount : (∑ w∈D,b w.2*(∏ j∈w.1,b j)) = ∑ w∈E,∏ j∈w.1,b j := by
    apply Finset.sum_nbij' I J
    · intro w hw
      obtain ⟨hc,hm⟩ := hd.mp hw
      exact he.mpr ⟨by simp [I,card_insert_of_notMem hm,hc],by simp [I]⟩
    · intro w hw
      obtain ⟨hc,hm⟩ := he.mp hw
      exact hd.mpr ⟨by simp [J,card_erase_of_mem hm,hc],by simp [J]⟩
    · intro w hw
      simp [I,J,(hd.mp hw).2]
    · intro w hw
      simp [I,J,(he.mp hw).2]
    · intro w hw
      simp [I,Finset.prod_insert (hd.mp hw).2]
  rw [show (∑ s∈univ.powersetCard k,∑ i∈univ\s,b i*(∏ j∈s,b j))=(∑ w∈D,b w.2*(∏ j∈w.1,b j)) by
    dsimp [D,U]; rw [Finset.sum_sigma],hcount]
  dsimp [E,U]
  rw [Finset.sum_sigma,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  simp [Finset.sum_const,Finset.mem_powersetCard.mp hs |>.2,nsmul_eq_mul]

private noncomputable def repeatedTerm {H : ℕ} (b : Fin H → ℂ) (k : ℕ) : ℂ :=
  ∑ s∈univ.powersetCard k,(∑ i∈s,b i)*(∏ j∈s,b j)

private theorem collision_identity {H : ℕ} (b : Fin H → ℂ) (k : ℕ) :
    (∑ i,b i)*betaSymmetric b k =
      ((k:ℂ)+1)*betaSymmetric b (k+1)+repeatedTerm b k := by
  classical
  unfold betaSymmetric repeatedTerm
  rw [←marked_subset_count b k,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [←Finset.sum_mul,←add_mul]
  exact congrArg (fun t : ℂ => t*(∏ j∈s,b j)) (Finset.sum_sdiff (Finset.subset_univ s)).symm

private theorem repeatedTerm_bound {H : ℕ} (b : Fin H → ℂ) (k : ℕ)
    {A : ℝ} (hA : 0≤A) (hb : ∀i, ‖b i‖≤A) :
    ‖repeatedTerm b k‖ ≤ (k:ℝ)*A*(H.choose k:ℝ)*((∑ i,‖b i‖)/(H:ℝ))^k := by
  have hmac := beta_esymm_mean ((Finset.univ : Finset (Fin H)).val.map (fun j => ‖b j‖))
    (fun x hx => by obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hx; positivity) k
  simp only [Finset.esymm_map_val,Multiset.card_map,Finset.card_val,Finset.card_univ,Fintype.card_fin] at hmac
  rw [Fin.univ_val_map,Multiset.sum_coe,List.sum_ofFn] at hmac
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ s∈univ.powersetCard k,((k:ℝ)*A)*(∏ i∈s,‖b i‖) := by
      apply Finset.sum_le_sum
      intro s hs
      have hcard := (Finset.mem_powersetCard.mp hs).2
      have hh := (norm_sum_le s b).trans (Finset.sum_le_sum (fun i _ => hb i))
      simp only [Finset.sum_const,nsmul_eq_mul,hcard] at hh
      rw [norm_mul,norm_prod]
      exact mul_le_mul_of_nonneg_right hh (by positivity)
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      have h := mul_le_mul_of_nonneg_left hmac (mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hA)
      exact h.trans_eq (by ring)

noncomputable def collisionMean {H : ℕ} (b : Fin H → ℂ) (k : ℕ) : ℂ :=
  betaSymmetric b k/(H.choose k:ℂ)

private theorem collisionMean_abs {H : ℕ} (b : Fin H → ℂ) {k : ℕ} (hk : k≤H) :
    ‖collisionMean b k‖ ≤ ((∑ j,‖b j‖)/(H:ℝ))^k := by
  rw [collisionMean,norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast Nat.choose_pos hk),mul_comm]
  exact beta_coefficient_abs b k

/-- One comparison between sampling without replacement and sampling with replacement. -/
theorem collision_step {H : ℕ} (b : Fin H → ℂ) {k : ℕ} (hk : k+1≤H)
    {A : ℝ} (hA : 0≤A) (hb : ∀i,‖b i‖≤A) :
    let v := (∑ i,b i)/(H:ℂ)
    let x := (∑ i,‖b i‖)/(H:ℝ)
    ‖collisionMean b (k+1)-v*collisionMean b k‖ ≤ (k:ℝ)*x^k*(x+A)/H := by
  let v := (∑ i,b i)/(H:ℂ)
  let x := (∑ i,‖b i‖)/(H:ℝ)
  let d := collisionMean b
  have hH : 0<(H:ℝ) := by exact_mod_cast (show 0<H by omega)
  have hC : 0<(H.choose k:ℝ) := by exact_mod_cast Nat.choose_pos (show k≤H by omega)
  have hc (l : ℕ) (hl : l≤H) : betaSymmetric b l = (H.choose l:ℂ)*d l := by
    have h0 : (H.choose l:ℂ)≠0 := by exact_mod_cast (Nat.choose_pos hl).ne'
    dsimp [d,collisionMean]; field_simp
  have hv : ∑ i,b i = (H:ℂ)*v := by
    dsimp [v]; field_simp [show (H:ℂ)≠0 by exact_mod_cast hH.ne']
  have hch : (H.choose (k+1):ℂ)*((k:ℂ)+1)=(H.choose k:ℂ)*((H:ℂ)-k) := by
    have h' := congrArg (fun t : ℕ => (t:ℂ)) (Nat.choose_succ_right_eq H k)
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub (show k≤H by omega)] using h'
  have hphys := collision_identity b k
  rw [hv,hc k (by omega),hc (k+1) hk] at hphys
  have he : (H.choose k:ℂ)*(H:ℂ)*(d (k+1)-v*d k) =
      ((k:ℂ)*(H.choose k:ℂ))*d (k+1)-repeatedTerm b k := by
    linear_combination -hphys - d (k+1)*hch
  have hN := norm_sub_le (((k:ℂ)*(H.choose k:ℂ))*d (k+1)) (repeatedTerm b k)
  rw [←he,norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_natCast,Complex.norm_natCast] at hN
  have hr := repeatedTerm_bound b k hA hb
  change ‖repeatedTerm b k‖ ≤ (k:ℝ)*A*(H.choose k:ℝ)*x^k at hr
  have hd : ‖d (k+1)‖ ≤ x^(k+1) := collisionMean_abs b hk
  rw [pow_succ] at hd
  change ‖d (k+1)-v*d k‖ ≤ (k:ℝ)*x^k*(x+A)/H
  apply (le_div_iff₀ hH).mpr
  apply (mul_le_mul_iff_left₀ hC).mp
  nlinarith only [hN,hr,mul_le_mul_of_nonneg_left hd (show 0≤(k:ℝ)*(H.choose k:ℝ) by positivity)]

/-- The finite without-replacement beta coefficients differ from the powers of
the common mean by the collision cost in the archived resummation. -/
theorem collision_power_bound {H : ℕ} (b : Fin H → ℂ) (k : ℕ) (hk : k+1≤H)
    {A : ℝ} (hA : 0≤A) (hb : ∀i,‖b i‖≤A) :
    let v := (∑ i,b i)/(H:ℂ)
    let x := (∑ i,‖b i‖)/(H:ℝ)
    ‖collisionMean b (k+1)-v^(k+1)‖ ≤ ((k:ℝ)*((k:ℝ)+1)/2)*(x+A)/H*x^k := by
  let v := (∑ i,b i)/(H:ℂ)
  let x := (∑ i,‖b i‖)/(H:ℝ)
  have hH : 0<(H:ℝ) := by exact_mod_cast (show 0<H by omega)
  have hx : 0≤x := by dsimp [x]; positivity
  have hv : ‖v‖≤x := by
    dsimp [v,x]; rw [norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_sum_le _ _) hH.le
  change ‖collisionMean b (k+1)-v^(k+1)‖ ≤ ((k:ℝ)*((k:ℝ)+1)/2)*(x+A)/H*x^k
  induction k with
  | zero =>
    have hfirst : collisionMean b 1=v := by
      simp [collisionMean,betaSymmetric,v,Finset.powersetCard_one]
    simp [hfirst]
  | succ k ih =>
    have hi := ih (by omega)
    have hstep := collision_step b (k:=k+1) hk hA hb
    change ‖collisionMean b (k+1+1)-v*collisionMean b (k+1)‖ ≤ ((k+1:ℕ):ℝ)*x^(k+1)*(x+A)/H at hstep
    have he : collisionMean b (k+1+1)-v^(k+1+1) =
        (collisionMean b (k+1+1)-v*collisionMean b (k+1)) + v*(collisionMean b (k+1)-v^(k+1)) := by ring
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    apply (add_le_add hstep (mul_le_mul hv hi (norm_nonneg _) hx)).trans
    push_cast
    exact le_of_eq (by ring)


end Borcea
