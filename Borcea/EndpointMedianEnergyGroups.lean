import Borcea.EndpointMedianEnergyExtremum

namespace Borcea.MedianEnergy
open Finset

theorem balanced_with_neutral (k : ℕ) (hk : 2≤k) {x y b : ℝ}
    (hx : 0<x) (hy : 0<y) (hb : 0≤b) (hsum : b+(k:ℝ)*(x+y)=2*(k:ℝ)+1) :
    (b*(x*y)^k)^2+(b*(k:ℝ)*(y-x)*(x*y)^(k-1))^2/(2*k+1)≤1 := by
  let s := (x+y)/2
  have hs : 0<s := by dsimp [s]; positivity
  let X := x/s
  let Y := y/s
  have hex : X*s=x := div_mul_cancel₀ _ hs.ne'
  have hey : Y*s=y := div_mul_cancel₀ _ hs.ne'
  have hxy : X+Y=2 := by dsimp [X,Y,s]; field_simp
  have hbal := balanced_pair k hk (div_pos hx hs).le (div_pos hy hs).le hxy
  have hnscale : b+((2*k:ℕ):ℝ)*s=(2*k:ℕ)+1 := by push_cast;dsimp [s];linarith only [hsum]
  obtain ⟨h1,h2⟩ := neutral_scales (N:=2*k) (by omega) hb hs.le hnscale
  push_cast at h2
  let P := (X*Y)^k
  let D := (k:ℝ)*(Y-X)*(X*Y)^(k-1)
  have hprod (j : ℕ) : (x*y)^j=s^(2*j)*(X*Y)^j := by
    rw [←hex,←hey,show X*s*(Y*s)=s^2*(X*Y) by ring,mul_pow,pow_mul]
  have hdiff : y-x=s*(Y-X) := by rw [←hex,←hey];ring
  have hP : b*(x*y)^k=(b*s^(2*k))*P := by rw [hprod];ring
  have hD : b*(k:ℝ)*(y-x)*(x*y)^(k-1)=(b*s^(2*k-1))*D := by
    rw [hprod,hdiff,show 2*k-1=2*(k-1)+1 by omega,pow_succ]
    dsimp [D];ring
  rw [hD,hP,mul_pow (b*s^(2*k)) P,mul_pow (b*s^(2*k-1)) D]
  have hp : (b*s^(2*k))^2 ≤ 1 := by simpa using pow_le_pow_left₀ (mul_nonneg hb (pow_nonneg hs.le _)) h1 2
  have hc : (0:ℝ)<2*k := by exact_mod_cast (show 0<2*k by omega)
  have hd : (b*s^(2*k-1))^2*D^2 / (2*k+1) ≤ D^2/(2*k) := by
    rw [div_le_div_iff₀ (by positivity) hc]
    nlinarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg D)]
  change P^2+D^2/(2*k)≤1 at hbal
  linarith only [hbal,hd,mul_le_mul_of_nonneg_right hp (sq_nonneg P)]

/-- Choose the signs that maximize the directional omitted product. Their
sum vanishes and at most the median coordinate is neutral. -/
theorem extremal_signs {n : ℕ} (hn : 0<n) (t f : Fin n→ℝ)
    (ht : ∀i, |t i|≤1) (htsum : ∑ i,t i=0) :
    ∃ d : Fin n→ℝ, (∀ i,d i=1 ∨ d i= -1 ∨ d i=0) ∧
      (∑ i,d i)=0 ∧ (∀ i j,d i=0 → d j=0 → i=j) ∧
      (∑ i,t i*f i) ≤ ∑ i,d i*f i := by
  classical
  let e := Tuple.sort f
  let c : Fin n := ⟨n/2,by omega⟩
  let sign (i : Fin n) : ℝ := if i < i.rev then -1 else if i.rev < i then 1 else 0
  let d i := sign (e.symm i)
  have rev (i : Fin n) : sign i.rev = -sign i := by
    simp only [sign,Fin.rev_rev]
    rcases lt_trichotomy i i.rev with h|h|h
    · simp [h,not_lt.mpr h.le]
    · rw [←h];simp
    · simp [h,not_lt.mpr h.le]
  have sum0 : (∑ i,sign i)=0 := by
    have eq := Equiv.sum_comp (Fin.revPerm (n:=n)) sign
    change ∑ i : Fin n,sign i.rev=∑i,sign i at eq
    simp_rw [rev,Finset.sum_neg_distrib] at eq
    linarith only [eq]
  have d0 : (∑ i,d i)=0 := (Equiv.sum_comp e.symm sign).trans sum0
  have mid (i : Fin n) (h : sign i=0) : i=c := by
    dsimp only [sign] at h
    split_ifs at h with h1 h2 <;> try norm_num at h
    apply Fin.ext
    have e' : i=i.rev := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
    have := congrArg Fin.val e'
    simp only [Fin.val_rev] at this
    dsimp only [c];omega
  refine ⟨d,(fun i => by dsimp only [d,sign];split_ifs <;> simp),d0,?_,?_⟩
  · intro i j hi hj
    exact e.symm.injective ((mid (e.symm i) hi).trans (mid (e.symm j) hj).symm)
  let med := f (e c)
  have bound (i : Fin n) : t i*(f i-med)≤d i*(f i-med) := by
    let j := e.symm i
    have he : e j=i := e.apply_symm_apply _
    have hmono : Monotone (f ∘ e) := Tuple.monotone_sort f
    change _ ≤ sign j*(f i-med)
    rcases lt_trichotomy j j.rev with h|h|h
    · have hj : j≤c := by change j.val≤n/2;have hh : j.val < j.rev.val := h;rw [Fin.val_rev] at hh;omega
      have hm : f i≤med := (congrArg f he).symm.le.trans (hmono hj)
      simpa [sign,h] using mul_le_mul_of_nonpos_right (abs_le.mp (ht i)).1 (sub_nonpos.mpr hm)
    · have hz : sign j=0 := by
        simp only [sign,if_neg (not_lt.mpr h.ge),if_neg (not_lt.mpr h.le)]
      have hc := mid j hz
      have hf : f i=med := (congrArg f he).symm.trans (congrArg (fun l => f (e l)) hc)
      simp [hf]
    · have hj : c≤j := by change n/2≤j.val;have hh : j.rev.val < j.val := h;rw [Fin.val_rev] at hh;omega
      have hm : med≤f i := (hmono hj).trans (congrArg f he).le
      simpa [sign,h,not_lt.mpr h.le] using mul_le_mul_of_nonneg_right (abs_le.mp (ht i)).2 (sub_nonneg.mpr hm)
  have h := sum_le_sum (s:=univ) (fun i _ => bound i)
  simpa only [mul_sub,sum_sub_distrib,←sum_mul,htsum,d0,zero_mul,sub_zero] using h

end Borcea.MedianEnergy
