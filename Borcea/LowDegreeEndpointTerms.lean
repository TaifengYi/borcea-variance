import Borcea.LowDegreeQuadrature
import Borcea.SeventeenTenths
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Module

namespace Borcea.LowDegreeCover.EndpointTerms
open BorceaVariance Polynomial FiniteExclusions FiniteCells Finset

/-- Discrete weak log-majorization. Summation by parts uses the order of the
omitted products; the comparison tuple need not be sorted. -/
theorem sum_of_prefix_products {n : ℕ} (hn : 0<n) (x y : ℕ → ℝ)
    (hx : ∀ i<n, 0<x i) (hy : ∀ i<n, 0<y i)
    (mono : ∀ i, i+1<n → x (i+1)≤x i)
    (partialBound : ∀ k≤n, (∏i∈range k,x i)≤∏i∈range k,y i) :
    (∑i∈range n, x i)≤∑i∈range n,y i := by
  let g := fun i => Real.log (x i) - Real.log (y i)
  have acc (k : ℕ) (hk : k≤n) : (∑i∈range k, g i)≤0 := by
    have xp (i : ℕ) (hi : i∈range k) := hx i ((mem_range.mp hi).trans_le hk)
    have yp (i : ℕ) (hi : i∈range k) := hy i ((mem_range.mp hi).trans_le hk)
    rw [show (∑i∈range k,g i)=(∑i∈range k,Real.log (x i))-(∑i∈range k,Real.log (y i)) by
      simp only [g,sum_sub_distrib], ← Real.log_prod (fun i hi => (xp i hi).ne'),
      ← Real.log_prod (fun i hi => (yp i hi).ne')]
    exact sub_nonpos.mpr (Real.log_le_log (prod_pos xp) (partialBound k hk))
  have parts := Finset.sum_range_by_parts x g (n:=n)
  simp only [smul_eq_mul] at parts
  have pos : 0≤∑i∈range (n-1),(x (i+1)-x i)*(∑j∈range (i+1),g j) := by
    apply sum_nonneg
    intro i hi
    have hi' := mem_range.mp hi
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (mono i (by omega))) (acc _ (by omega))
  have neg : (∑i∈range n,x i*g i)≤0 := parts.trans_le
    (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (hx _ (by omega)).le (acc _ le_rfl)).trans pos))
  have tangent : (∑i∈range n,(x i-y i))≤∑i∈range n,x i*g i := by
    apply sum_le_sum
    intro i hi
    have a := hx i (mem_range.mp hi)
    have b := hy i (mem_range.mp hi)
    have eqn := Real.log_le_sub_one_of_pos (div_pos b a)
    rw [Real.log_div b.ne' a.ne'] at eqn
    have hh := mul_le_mul_of_nonneg_right eqn a.le
    dsimp [g]
    field_simp [a.ne'] at hh
    nlinarith only [hh]
  rw [sum_sub_distrib] at tangent
  linarith only [tangent,neg]

/-- An exact rational certificate bounds the product on any subset of a
family whose 11/7 powers sum to at most n. -/
theorem subset_product {ι : Type*} (s : Finset ι) (r : ι → ℝ) (hr : ∀ i∈s,0≤r i)
    {n : ℕ} {U : ℚ} (hu : 0<U)
    (hs : ∑i∈s,(r i)^(11/7:ℝ)≤n)
    (check : (n:ℚ)^(7*s.card)≤U^11*(s.card:ℚ)^(7*s.card)) :
    (∏i∈s,r i)≤(U:ℝ) := by
  by_cases he : s=∅
  · subst s
    simp at check ⊢
    exact_mod_cast (one_le_pow_iff_of_nonneg hu.le (by decide : 11≠0)).mp check
  have hc : 0<s.card := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
  have hp (i : ι) (hi : i∈s) := Real.rpow_nonneg (hr i hi) (11/7:ℝ)
  have am := Sendov.Multiset.prod_le_mean_pow (s.val.map (fun i => (r i)^(11/7:ℝ))) (by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hb
    exact hp i hi)
  simp only [Multiset.card_map, ← Finset.prod_eq_multiset_prod, ← Finset.sum_eq_multiset_sum,
    ← Finset.card_def] at am
  have cs : (0:ℝ)<s.card := by exact_mod_cast hc
  have ar := am.trans (pow_le_pow_left₀ (div_nonneg (sum_nonneg hp) cs.le)
    (div_le_div_of_nonneg_right hs cs.le) s.card)
  have hn := pow_le_pow_left₀ (prod_nonneg hp) ar 7
  have rewriteP : (∏i∈s,(r i)^(11/7:ℝ))^7=(∏i∈s,r i)^11 := by
    rw [← prod_pow,← prod_pow]
    apply prod_congr rfl
    intro i hi
    rw [← Real.rpow_natCast ((r i)^(11/7:ℝ)) 7, ←Real.rpow_mul (hr i hi),
      show (11/7:ℝ)*(7:ℕ)=((11:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  rw [rewriteP,←pow_mul,div_pow] at hn
  apply le_of_pow_le_pow_left₀ (by decide : (11:ℕ)≠0) (by exact_mod_cast hu.le)
  apply hn.trans
  apply (div_le_iff₀ (pow_pos cs _)).mpr
  rw [Nat.mul_comm]
  exact_mod_cast check

/-- The k-th comparison factor is given as a rational, with a rational
eleventh-power test for every partialBound. -/
structure Comparison (n : ℕ) where
  v : ℕ → ℚ
  positive : ∀ i : Fin n, 0<v i
  partialBound : ∀ j : Fin n, let k := j.val+1
    (n:ℚ)^(7*(n-k)) ≤ (∏i∈range k,v i)^11*((n-k:ℕ):ℚ)^(7*(n-k))

def Comparison.head (T : Comparison n) : ℚ := T.v 0
def Comparison.tail (T : Comparison n) : ℚ := ∑ i ∈ Ico 1 n, T.v i

private theorem sorted_estimate {n : ℕ} (hn : 0<n) (T : Comparison n) (r : ℕ → ℝ)
    (hr : ∀ i<n,0<r i) (mono : ∀ i, i+1<n → r i≤r (i+1))
    (budget : ∑i∈range n,(r i)^(11/7:ℝ)≤n) :
    let M := ∏i∈range n,r i
    (∑i∈range n,M/r i)≤(T.head:ℝ)+(T.tail:ℝ)*M := by
  let M := ∏i∈range n,r i
  change (∑i∈range n,M/r i)≤_
  have hp : 0<M := prod_pos (fun i hi => hr i (mem_range.mp hi))
  let y := fun i : ℕ => if i=0 then (T.v i:ℝ) else M*(T.v i:ℝ)
  have vpos i (hi : i<n) : (0:ℝ)<(T.v i:ℝ) := by exact_mod_cast T.positive ⟨i,hi⟩
  have yp i (hi : i<n) : 0<y i := by dsimp [y]; split_ifs <;> positivity [vpos i hi]
  have partialBound (k : ℕ) (hk : k≤n) : (∏i∈range k,M/r i)≤∏i∈range k,y i := by
    rcases k with _|j
    · simp
    have posj : j<n := by omega
    have hq : 0<∏i∈range (j+1),T.v i := prod_pos (fun i hi =>
      T.positive ⟨i,(mem_range.mp hi).trans_le hk⟩)
    have hsum : (∑i∈Ico (j+1) n,(r i)^(11/7:ℝ))≤n := by
      apply le_trans _ budget
      rw [← sum_range_add_sum_Ico (fun i => (r i)^(11/7:ℝ)) hk]
      exact le_add_of_nonneg_left (sum_nonneg (fun i hi => Real.rpow_nonneg (hr i ((mem_range.mp hi).trans_le hk)).le _))
    have check := T.partialBound ⟨j,posj⟩
    have rem := subset_product (Ico (j+1) n) r (fun i hi => (hr i (mem_Ico.mp hi).2).le)
      hq hsum (by simpa using check)
    have part := prod_range_mul_prod_Ico r hk
    have pp : 0<∏i∈range (j+1),r i := prod_pos (fun i hi => hr i ((mem_range.mp hi).trans_le hk))
    have yl : (∏i∈range (j+1),y i)=M^j*(∏i∈range (j+1),(T.v i:ℝ)) := by
      rw [prod_range_succ',prod_range_succ']
      simp only [y,Nat.succ_ne_zero,ite_false,ite_true,prod_mul_distrib,prod_const,card_range]
      ring
    rw [yl,Finset.prod_div_distrib,prod_const,card_range]
    rw [div_le_iff₀ pp]
    rw [pow_succ]
    have mEq : M=(∏i∈range (j+1),r i)*(∏i∈Ico (j+1) n,r i) := part.symm
    push_cast at rem
    calc
      M^j*M = M^j*((∏i∈range (j+1),r i)*(∏i∈Ico (j+1) n,r i)) := congrArg _ mEq
      _ ≤ M^j*((∏i∈range (j+1),r i)*(∏i∈range (j+1),(T.v i:ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left rem pp.le) (pow_nonneg hp.le _)
      _ = _ := by ring
  have major := sum_of_prefix_products hn (fun i => M/r i) y
    (fun i hi => div_pos hp (hr i hi)) yp (fun i hi =>
      div_le_div_of_nonneg_left hp.le (hr i (by omega)) (mono i hi)) partialBound
  apply major.trans_eq
  rw [sum_range_eq_add_Ico y hn]
  have yy : (∑i∈Ico 1 n,y i) = ∑i∈Ico 1 n,M*(T.v i:ℝ) := sum_congr rfl (fun i hi =>
    if_neg (by have := (mem_Ico.mp hi).1; omega))
  rw [yy,←mul_sum]
  simp [Comparison.head,Comparison.tail,y,M,mul_comm]
theorem omitted_sum_le {n : ℕ} (hn : 0<n) (T : Comparison n) (r : Fin n → ℝ)
    (hr : ∀i, 0≤r i) (budget : ∑i,(r i)^(11/7:ℝ)≤n) :
    (∑i,∏j∈univ.erase i,r j)≤(T.head:ℝ)+(T.tail:ℝ)*(∏i,r i) := by
  classical
  by_cases hrp : ∀ i, 0<r i
  · let e := Tuple.sort r
    let R (k : ℕ) := if hk : k<n then r (e ⟨k,hk⟩) else 1
    have val (i : Fin n) : R i = r (e i) := by simp [R,i.isLt]
    have sumEq (f : ℝ → ℝ) : (∑k∈range n,f (R k))=∑i,f (r i) := by
      rw [←Fin.sum_univ_eq_sum_range]
      simp only [val]
      exact Equiv.sum_comp e (fun i => f (r i))
    have prodEq : (∏k∈range n,R k)=∏i,r i := by
      rw [←Fin.prod_univ_eq_prod_range]
      simp only [val]
      exact Equiv.prod_comp e r
    have budget' := (sumEq (fun x => x^(11/7:ℝ))).trans_le budget
    have res := sorted_estimate hn T R (fun i hi => by simpa [R,hi] using hrp (e ⟨i,hi⟩))
      (fun i hi => by
        simpa [R,hi,show i<n by omega,Function.comp_def] using
          (Tuple.monotone_sort r (a:=⟨i,by omega⟩) (b:=⟨i+1,hi⟩) (show (⟨i,by omega⟩ : Fin n) ≤ ⟨i+1,hi⟩ from Nat.le_succ i))) budget'
    dsimp only at res
    rw [prodEq, sumEq (fun x => (∏i,r i)/x)] at res
    convert res using 2 with i
    exact (eq_div_iff (hrp i).ne').mpr (prod_erase_mul _ r (mem_univ i))
  · push_neg at hrp
    obtain ⟨i,hi⟩ := hrp
    have hz : r i=0 := le_antisymm hi (hr i)
    have pm : (∏j,r j)=0 := prod_eq_zero (mem_univ i) hz
    rw [pm,mul_zero,add_zero,sum_eq_single i]
    · have test := T.partialBound ⟨0,hn⟩
      have same : (univ.erase i).card=n-1 := by simp
      apply subset_product _ _ (fun j _ => hr j) (T.positive ⟨0,hn⟩)
      · exact (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun j _ _ => Real.rpow_nonneg (hr j) _)).trans budget
      · simpa [same,Comparison.head] using test
    · intro j _ hji
      exact prod_eq_zero (mem_erase.mpr ⟨Ne.symm hji,mem_univ i⟩) hz
    · simp

theorem derivative_bound {n : ℕ} (hn : 0<n) (T : Comparison n) (z : Fin n → ℂ)
    (budget : ∑i,‖z i‖^(11/7:ℝ)≤n) :
    ‖(rootPoly z).derivative.eval 0‖ ≤ (T.head:ℝ)+(T.tail:ℝ)*(∏i,‖z i‖) := by
  unfold rootPoly
  rw [Polynomial.derivative_prod_finset,Polynomial.eval_finsetSum]
  apply (norm_sum_le _ _).trans
  simpa [Polynomial.eval_prod,norm_prod,Polynomial.derivative_X_sub_C] using
    omitted_sum_le hn T (fun j=>‖z j‖) (fun j=>norm_nonneg _) budget
end Borcea.LowDegreeCover.EndpointTerms