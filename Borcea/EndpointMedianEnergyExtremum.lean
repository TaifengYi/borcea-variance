import Borcea.EndpointMedianEnergyScalar
import Mathlib.Data.Fin.Tuple.Sort

namespace Borcea.MedianEnergy
open Finset Set

noncomputable def signedOmit {n : ℕ} (S : Finset (Fin n)) (t r : Fin n → ℝ) : ℝ :=
  ∑ i ∈ S, t i * ∏ j ∈ S.erase i, r j

noncomputable def energy {n : ℕ} (t r : Fin n → ℝ) : ℝ :=
  (∏ i, r i)^2 + (signedOmit univ t r)^2 / n

private theorem omit_insert {n : ℕ} (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S)
    (t r : Fin n → ℝ) :
    signedOmit (insert i S) t r = t i*(∏ j ∈ S,r j) + r i*signedOmit S t r := by
  unfold signedOmit
  rw [sum_insert hi,erase_insert hi,mul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [erase_insert_of_ne (show i ≠ j by rintro rfl;exact hi hj),
    prod_insert (show i ∉ S.erase j from fun h => hi (mem_of_mem_erase h))]
  ring

def radii (n : ℕ) : Set (Fin n → ℝ) :=
  {r | (∀ j, 0≤r j) ∧ ∑ j,r j=n}

private theorem compact_radii (n : ℕ) : IsCompact (radii n) := by
  apply (isCompact_Icc (α:=Fin n → ℝ) (a:=0) (b:=fun _ => (n:ℝ))).of_isClosed_subset
  · apply IsClosed.inter
    · change IsClosed {r : Fin n → ℝ | ∀ j, 0 ≤ r j}
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
    · exact isClosed_eq (by fun_prop) continuous_const
  · intro r hr
    exact ⟨hr.1,fun j => (single_le_sum (fun k _ => hr.1 k) (mem_univ j)).trans_eq hr.2⟩

theorem energy_boundary {n : ℕ} (hn : 7≤n) (t r : Fin n → ℝ) (ht : ∀ j, |t j|≤1)
    (hr : r∈radii n) {i : Fin n} (hi : r i=0) : energy t r ≤ 1 := by
  let S := (univ : Finset (Fin n)).erase i
  have hD : signedOmit univ t r = t i * ∏ j ∈ S,r j := by
    unfold signedOmit
    rw [sum_eq_single i]
    · intro j _ hj
      rw [prod_eq_zero (mem_erase.mpr ⟨hj.symm,mem_univ i⟩) hi,mul_zero]
    · simp
  have hp : ∏ j,r j=0 := prod_eq_zero (mem_univ i) hi
  have h0 : 0≤∏j∈S,r j := prod_nonneg (fun j _ => hr.1 j)
  have habs : |t i*(∏j∈S,r j)|≤∏j∈S,r j := by
    rw [abs_mul,abs_of_nonneg h0]
    exact mul_le_of_le_one_left h0 (ht i)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [sq_abs] at hsq
  have hc : S.card=n-1 := by simp [S]
  have hcut : (∑j∈S,r j)=(n:ℝ) := by
    simpa only [S,hi,zero_add] using (add_sum_erase univ r (mem_univ i)).trans hr.2
  have he : ∏j∈S,r j ≤ Real.exp 1 := by
    calc
      _ ≤ ∏j∈S,Real.exp (r j-1) := prod_le_prod (fun j _ => hr.1 j)
        (fun j _ => by linarith only [Real.add_one_le_exp (r j-1)])
      _ = _ := by rw [←Real.exp_sum,sum_sub_distrib,hcut];simp [hc,Nat.cast_sub (by omega : 1≤n)]
  have bound : (∏j∈S,r j)^2≤(n:ℝ) := by
    by_cases h7 : n=7
    · subst n
      have h := prod_le_mean_pow S r (by omega) (fun j _ => hr.1 j)
      rw [hcut,hc] at h
      norm_num at h ⊢
      nlinarith only [pow_le_pow_left₀ h0 h 2]
    · have he' : Real.exp 1 ≤ 11/4 := by linarith only [Real.exp_one_lt_d9]
      have hd : (8:ℝ)≤n := by exact_mod_cast (show 8≤n by omega)
      nlinarith only [pow_le_pow_left₀ h0 (he.trans he') 2,hd]
  unfold energy
  rw [hp,hD,zero_pow (by decide : 2≠0),zero_add,div_le_one (by exact_mod_cast (show 0<n by omega))]
  exact hsq.trans bound

/-- At an interior maximum the radii of two coordinates with the same
signed derivative weight coincide. -/
theorem same_weight_same_radius {n : ℕ} (t r : Fin n → ℝ) (hr : r∈radii n)
    (hrp : ∀ j, 0<r j) (hmax : ∀ s∈radii n, energy t s ≤ energy t r)
    (i j : Fin n) (ht : t i=t j) : r i=r j := by
  by_contra hne
  have hij : i≠j := fun h => hne (congrArg r h)
  have hn : 0<(n:ℝ) := by exact_mod_cast (show 0<n from Nat.zero_lt_of_lt i.isLt)
  let S := (Finset.univ.erase i).erase j
  have hjS : j ∉ S := notMem_erase _ _
  have hiS : i ∉ S := fun h => (notMem_erase _ _ : i ∉ Finset.univ.erase i) (mem_of_mem_erase h)
  have hijS : i ∉ insert j S := by simp [hij,hiS]
  have hat : insert i (insert j S)=Finset.univ := by
    dsimp only [S]
    rw [insert_erase (s:=Finset.univ.erase i) (mem_erase.mpr ⟨hij.symm,mem_univ j⟩),insert_erase (mem_univ i)]
  let B := ∏ l∈S,r l
  let H := signedOmit S t r
  let T := r i+r j
  let F (v : ℝ) := (B*v)^2 + (H*v+B*t i*T)^2/n
  have hpB : 0<B := prod_pos (fun l _ => hrp l)
  have expression (s : Fin n → ℝ) (hs : ∀ l∈S,s l=r l) (hT : s i+s j=T) :
      energy t s=F (s i*s j) := by
    have hP := prod_congr (s₁:=S) rfl hs
    have hO : signedOmit S t s=H := by
      unfold signedOmit H
      apply sum_congr rfl
      intro l hl
      rw [prod_congr (s₁:=S.erase l) rfl (fun k hk => hs k (mem_of_mem_erase hk))]
    unfold energy
    rw [←hat,prod_insert hijS,prod_insert hjS,omit_insert _ _ hijS,omit_insert _ _ hjS,
      prod_insert hjS,hP,hO,←ht]
    dsimp only [F,B]
    rw [←hT]
    ring
  let pair (x y : ℝ) (l : Fin n) := if l=i then x else if l=j then y else r l
  have pairS (x y : ℝ) (l : Fin n) (hl : l∈S) : pair x y l=r l := by
    simp [pair,(mem_erase.mp hl).1,(mem_erase.mp (mem_of_mem_erase hl)).1]
  have pairI (x y : ℝ) : pair x y i=x := by simp [pair]
  have pairJ (x y : ℝ) : pair x y j=y := by simp [pair,hij.symm]
  have maxF (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (hxy : x+y=T) :
      F (x*y)≤F (r i*r j) := by
    have mem : pair x y∈radii n := by
      constructor
      · intro l; dsimp only [pair]; split_ifs <;> first | exact hx | exact hy | exact hr.1 l
      · rw [←hr.2,←hat,sum_insert hijS,sum_insert hjS,sum_insert hijS,sum_insert hjS,
          pairI,pairJ,sum_congr (s₁:=S) rfl (pairS x y)]
        linarith only [hxy]
    have h := hmax _ mem
    rw [expression _ (pairS x y) (by simpa only [pairI,pairJ] using hxy),
      pairI,pairJ,expression r (fun _ _ => rfl) rfl] at h
    exact h
  let p := r i*r j
  let u := (T/2)*(T/2)
  have hp : 0<p := mul_pos (hrp i) (hrp j)
  have hpu : p<u := by dsimp [p,u,T];nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  have hT : 0≤T := add_nonneg (hr.1 _) (hr.1 _)
  have h0 := maxF 0 T le_rfl hT (zero_add _)
  rw [zero_mul] at h0
  have hU := maxF (T/2) (T/2) (by positivity) (by positivity) (by ring)
  change F 0 ≤ F p at h0
  change F u ≤ F p at hU
  have av := add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hpu.le))
    (mul_le_mul_of_nonneg_left hU hp.le)
  have hcoef : 0<B^2+H^2/(n:ℝ) := add_pos_of_pos_of_nonneg (sq_pos_of_pos hpB) (by positivity)
  have hpos := mul_pos (mul_pos (mul_pos hcoef hp) (hp.trans hpu)) (sub_pos.mpr hpu)
  have gap : (u-p)*F 0+p*F u-((u-p)*F p+p*F p)=(B^2+H^2/n)*p*u*(u-p) := by
    dsimp only [F]; ring
  linarith only [av,gap,hpos]

theorem maximal_radii {n : ℕ} (t r : Fin n → ℝ) (hr : r∈radii n) :
    ∃ y∈radii n, energy t r≤energy t y ∧
      ((∃ i,y i=0) ∨ (∀ i, 0<y i) ∧ ∀ i j, t i=t j → y i=y j) := by
  have hcont : Continuous (energy t) := by unfold energy signedOmit; fun_prop
  obtain ⟨y,hy,hmax⟩ := (compact_radii n).exists_isMaxOn ⟨r,hr⟩ hcont.continuousOn
  refine ⟨y,hy,hmax hr,?_⟩
  by_cases h : ∃ i,y i=0
  · exact Or.inl h
  · have hp (i) : 0<y i := lt_of_le_of_ne (hy.1 i) (Ne.symm (fun e => h ⟨i,e⟩))
    exact Or.inr ⟨hp,same_weight_same_radius t y hy hp (fun s hs=>hmax hs)⟩

end Borcea.MedianEnergy
