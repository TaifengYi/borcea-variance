import Borcea.EndpointMedianEnergyGroups

namespace Borcea.MedianEnergy
open Finset

private theorem energy_grouped {n : ℕ} (hn : 7≤n) (d r : Fin n→ℝ)
    (ht : ∀ i,d i=1 ∨ d i= -1 ∨ d i=0) (hzero : ∑ i,d i=0)
    (huniq : ∀ i j,d i=0 → d j=0 → i=j)
    (hr : r∈radii n) (hp : ∀ i,0<r i) (hsame : ∀ i j,d i=d j → r i=r j) :
    energy d r ≤ 1 := by
  classical
  let A := univ.filter (fun i => d i=1)
  let B := univ.filter (fun i => d i= -1)
  let C := univ.filter (fun i => d i=0)
  have hA i : i∈A ↔ d i=1 := by simp [A]
  have hB i : i∈B ↔ d i= -1 := by simp [B]
  have hC i : i∈C ↔ d i=0 := by simp [C]
  have fill : A∪B∪C=univ := by
    ext i
    simp only [mem_union,hA,hB,hC,mem_univ,iff_true,or_assoc]
    exact ht i
  have hab : Disjoint A B := disjoint_left.mpr (fun i hi hj => by linarith only [(hA i).mp hi,(hB i).mp hj])
  have hc : Disjoint (A∪B) C := by
    apply disjoint_left.mpr
    intro i hi h
    rcases mem_union.mp hi with hi|hi <;> first
      | linarith only [(hA i).mp hi,(hC i).mp h]
      | linarith only [(hB i).mp hi,(hC i).mp h]
  have sums (f : Fin n→ℝ) : ∑ i,f i=(∑i∈A,f i)+(∑i∈B,f i)+(∑i∈C,f i) := by
    rw [←sum_union hab,←sum_union hc,fill]
  have constsum (s : Finset (Fin n)) (f : Fin n→ℝ) (v : ℝ) (h : ∀i∈s,f i=v) :
      ∑i∈s,f i=s.card*v := by rw [sum_congr rfl h];simp
  have constprod (s : Finset (Fin n)) (v : ℝ) (h : ∀i∈s,r i=v) :
      ∏i∈s,r i=v^s.card := by rw [prod_congr rfl h,prod_const]
  have card : A.card+B.card+C.card=n := by
    rw [←card_union_of_disjoint hab,←card_union_of_disjoint hc,fill,card_univ,Fintype.card_fin]
  have eqcard : B.card=A.card := by
    have h := sums d
    rw [hzero,constsum A d 1 (fun i => (hA i).mp),constsum B d (-1) (fun i => (hB i).mp),
      constsum C d 0 (fun i => (hC i).mp)] at h
    exact_mod_cast (show (B.card:ℝ)=A.card by linarith only [h])
  let b := ∏i∈C,r i
  let v := ∑i∈C,r i
  have neutral : (C.card=0 ∧ b=1 ∧ v=0) ∨ (C.card=1 ∧ b=v) := by
    rcases C.eq_empty_or_nonempty with he | ⟨i,hi⟩
    · simp [b,v,he]
    · have eq : C={i} := by
        ext j
        simp only [mem_singleton]
        exact ⟨fun hj => huniq j i ((hC j).mp hj) ((hC i).mp hi),fun h=>h ▸ hi⟩
      simp [b,v,eq]
  have hle : C.card≤1 := by rcases neutral with h|h <;> omega
  let k := A.card
  have hk : 2≤k := by dsimp [k];omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<A.card by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0<B.card by omega)
  let x := r i
  let y := r j
  have xa (l : Fin n) (hl : l∈A) : r l=x := hsame l i (((hA l).mp hl).trans ((hA i).mp hi).symm)
  have yb (l : Fin n) (hl : l∈B) : r l=y := hsame l j (((hB l).mp hl).trans ((hB j).mp hj).symm)
  have hx : 0<x := hp i
  have hy : 0<y := hp j
  have hkp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hb0 : 0≤b := prod_nonneg (fun i _=> (hp i).le)
  have hsum : (k:ℝ)*(x+y)+v=n := by
    have h := sums r
    rw [hr.2,constsum A r x xa,constsum B r y yb,eqcard] at h
    change (n:ℝ) = (k:ℝ)*x+(k:ℝ)*y+v at h
    linarith only [h]
  have hP : ∏i,r i=b*(x*y)^k := by
    rw [←fill,prod_union hc,prod_union hab,constprod A x xa,constprod B y yb,eqcard,mul_pow]
    ring
  have hS : ∑ i,d i/r i=(k:ℝ)*(1/x-1/y) := by
    rw [sums,constsum A _ (1/x) (fun l hl => by rw [(hA l).mp hl,xa l hl]),
      constsum B _ (-1/y) (fun l hl => by rw [(hB l).mp hl,yb l hl]),
      constsum C _ 0 (fun l hl => by rw [(hC l).mp hl,zero_div]),eqcard]
    dsimp only [k];ring
  have hD : signedOmit univ d r = b*(k:ℝ)*(y-x)*(x*y)^(k-1) := by
    have he : signedOmit univ d r=(∑ i,d i/r i)*(∏i,r i) := by
      unfold signedOmit
      rw [sum_mul]
      apply sum_congr rfl
      intro l _
      rw [←mul_prod_erase univ r (mem_univ l)]
      field_simp [(hp l).ne']
    rw [he,hP,hS,show (x*y)^k=(x*y)^(k-1)*(x*y) by rw [←pow_succ,show k-1+1=k by omega]]
    field_simp <;> ring
  unfold energy
  rw [hP,hD]
  rcases neutral with ⟨hz,hb,hv⟩|⟨hz,hb⟩
  · have hnk : (n:ℝ)=2*(k:ℝ) := by exact_mod_cast (show n=2*k by dsimp [k];omega)
    rw [hv,add_zero,hnk] at hsum
    have hxy : x+y=2 := by
      apply (mul_left_cancel₀ hkp.ne')
      linarith only [hsum]
    simpa only [hb,one_mul,hnk] using (balanced_pair k hk hx.le hy.le hxy)
  · have hnk : (n:ℝ)=2*(k:ℝ)+1 := by exact_mod_cast (show n=2*k+1 by dsimp [k];omega)
    rw [hnk]
    exact balanced_with_neutral k hk hx hy hb0 (by linarith only [hsum,hb,hnk])

/-- The real signed median energy on the radius simplex for every n ≥ 7. -/
theorem real_energy {n : ℕ} (hn : 7≤n) (r t : Fin n→ℝ) (hr : r∈radii n)
    (ht : ∀i, |t i|≤1) (htsum : ∑ i,t i=0) :
    energy t r ≤ 1 := by
  let a := signedOmit univ t r
  let sgn : ℝ := if 0≤a then 1 else -1
  let t' i := sgn*t i
  have habs : |sgn|=1 := by dsimp only [sgn];split <;> norm_num
  have hsgn : sgn*a=|a| := by
    dsimp only [sgn];split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  obtain ⟨d,hd,hds,hu,hlin⟩ := extremal_signs (by omega : 0<n) t'
    (fun i=>∏j∈univ.erase i,r j) (fun i => by simpa [t',abs_mul,habs] using ht i)
    (by simp [t',←mul_sum,htsum])
  change (∑i,t' i*(∏j∈univ.erase i,r j)) ≤ signedOmit univ d r at hlin
  simp only [t',mul_assoc,←mul_sum] at hlin
  change sgn*a ≤ signedOmit univ d r at hlin
  rw [hsgn] at hlin
  have hsquare := pow_le_pow_left₀ (abs_nonneg a) hlin 2
  rw [sq_abs] at hsquare
  have he : energy t r≤energy d r := add_le_add le_rfl
    (div_le_div_of_nonneg_right hsquare (Nat.cast_nonneg n))
  obtain ⟨y,hy,hmax,hycase⟩ := maximal_radii d r hr
  apply (he.trans hmax).trans
  rcases hycase with ⟨i,hi⟩|⟨hp,hs⟩
  · exact energy_boundary hn d y (fun j => by rcases hd j with h|h|h <;> norm_num [h]) hy hi
  · exact energy_grouped hn d y hd hds hu hy hp hs

end Borcea.MedianEnergy
