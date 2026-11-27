import Borcea.LargeDegree

namespace Borcea.MedianEnergy

/-- The two sign groups, after normalizing their common mean radius. -/
theorem balanced_factor (N : ℕ) (hN : 3 ≤ N) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    w^N + (N:ℝ)*(1-w)*w^(N-2) ≤ 1 := by
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le hN
  have en : N=k+3 := by omega
  rw [en,show k+3-2=k+1 by omega]
  push_cast
  clear hN e en N
  induction k with
  | zero =>
    norm_num
    nlinarith only [mul_nonneg (sq_nonneg (1-w)) (sub_nonneg.mpr hw')]
  | succ k ih =>
    have hprop := mul_nonneg (mul_nonneg (sq_nonneg (1-w)) (pow_nonneg hw (k+1)))
      (show 0 ≤ ((k:ℝ)+3)-w by linarith [Nat.cast_nonneg (α:=ℝ) k])
    simp only [Nat.cast_succ, pow_succ] at ih hprop ⊢
    nlinarith only [ih,hprop]

theorem balanced_pair (k : ℕ) (hk : 2 ≤ k) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y=2) :
    ((x*y)^k)^2 + ((k:ℝ)*(y-x)*(x*y)^(k-1))^2/(2*k) ≤ 1 := by
  have hk' : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  let w := x*y
  have hw : 0 ≤ w := mul_nonneg hx hy
  have hw' : w ≤ 1 := by dsimp [w]; nlinarith only [sq_nonneg (x-y),congrArg (fun v:ℝ=>v^2) hxy]
  have hd : (y-x)^2=4*(1-w) := by dsimp [w]; nlinarith only [congrArg (fun v:ℝ=>v^2) hxy]
  have h := balanced_factor (k*2) (by omega) hw hw'
  change (w^k)^2 + ((k:ℝ)*(y-x)*w^(k-1))^2/(2*k) ≤ 1
  rw [mul_pow ((k:ℝ)*(y-x)),mul_pow (k:ℝ) (y-x),←pow_mul,←pow_mul,hd]
  rw [show (k-1)*2=k*2-2 by omega]
  push_cast at h
  field_simp
  linarith only [h]

private theorem amgm_one {k : ℕ} {b s : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s) :
    b*s^k ≤ ((b+k*s)/(k+1))^(k+1) := by
  let f : Fin (k+1) → ℝ := Fin.cons (α:=fun _ => ℝ) b (fun _ : Fin k => s)
  have h := prod_le_mean_pow Finset.univ f (by simp)
    (fun j _ => Fin.cases hb (fun _ => hs) j)
  simpa [f,Fin.prod_univ_succ,Fin.sum_univ_succ] using h

/-- The odd-degree neutral radius costs at most the ratio of the total and
nonneutral multiplicities in the squared derivative. -/
theorem neutral_scales {N : ℕ} (hN : 3 ≤ N) {b s : ℝ}
    (hb : 0 ≤ b) (hs : 0 ≤ s) (hsum : b+N*s=N+1) :
    b*s^N ≤ 1 ∧ (N:ℝ)*(b*s^(N-1))^2 ≤ (N:ℝ)+1 := by
  have hp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  constructor
  · have h := amgm_one (k:=N) hb hs
    simpa [hsum,show (N:ℝ)+1 ≠ 0 by positivity] using h
  let d : ℝ := N
  have hd : 3 ≤ d := by change (3:ℝ)≤N; exact_mod_cast hN
  have hc : ((N-1:ℕ):ℝ)=d-1 := by simp [d,Nat.cast_sub (by omega : 1≤N)]
  let S := s*d/(d-1)
  let M := (d+1)/d
  let A := 1-1/d^2
  have hs0 : 0 ≤ S := div_nonneg (mul_nonneg hs hp.le) (by linarith)
  have h := amgm_one (k:=N-1) hb hs0
  rw [hc,show N-1+1=N by omega] at h
  have hrew : (b+(d-1)*S)/(d-1+1)=M := by
    dsimp only [S,M]
    change b+d*s=d+1 at hsum
    rw [sub_add_cancel]
    congr 1
    rw [←hsum]
    field_simp [show d-1 ≠ 0 by linarith]
  rw [hrew] at h
  have hd0 : 0<d := hp
  have ha0 : 0≤A := by
    dsimp [A]; apply sub_nonneg.mpr; rw [div_le_one (by positivity)]; nlinarith
  have hA : M*((d-1)/d)=A := by dsimp [M,A]; field_simp; ring
  have hS : S*((d-1)/d)=s := by dsimp [S]; field_simp [show d-1 ≠ 0 by linarith]
  have hM : 0≤M := div_nonneg (by linarith) hp.le
  have hpow := mul_le_mul_of_nonneg_right h (pow_nonneg (div_nonneg (show 0≤d-1 by linarith) hp.le) (N-1))
  rw [mul_assoc,←mul_pow,hS,show M^N = M*M^(N-1) by rw [←pow_succ',show N-1+1=N by omega],
    mul_assoc,←mul_pow,hA] at hpow
  have hden : 1 ≤ (1+1/d^2)^((N-1)*2) * (1/(1+1/d)) := by
    rw [mul_one_div,le_div_iff₀ (by positivity),one_mul]
    have hbnd := one_add_mul_le_pow (show -(2:ℝ) ≤ 1/d^2 by linarith [show 0≤1/d^2 by positivity]) ((N-1)*2)
    push_cast at hbnd
    rw [hc] at hbnd
    apply le_trans _ hbnd
    field_simp
    nlinarith
  have hcprod : A*(1+1/d^2) ≤ 1 := by dsimp [A]; nlinarith only [sq_nonneg (1/d^2)]
  have hcPow := pow_le_pow_left₀ (mul_nonneg ha0 (by positivity)) hcprod ((N-1)*2)
  rw [mul_pow,one_pow] at hcPow
  have hbd : 1+1/d ≤ (1+1/d^2)^((N-1)*2) := by
    rwa [mul_one_div,le_div_iff₀ (by positivity),one_mul] at hden
  have hAA := (mul_le_mul_of_nonneg_left hbd (pow_nonneg ha0 _)).trans hcPow
  have hsquared := pow_le_pow_left₀ (mul_nonneg hb (pow_nonneg hs _)) hpow 2
  rw [mul_pow M,←pow_mul] at hsquared
  have hMM : d*M^2=(d+1)*(1+1/d) := by dsimp [M];field_simp
  change d*(b*s^(N-1))^2 ≤ d+1
  calc
    _ ≤ d*(M^2*A^((N-1)*2)) := mul_le_mul_of_nonneg_left hsquared hp.le
    _ = (d+1)*(A^((N-1)*2)*(1+1/d)) := by rw [←mul_assoc,hMM];ring
    _ ≤ (d+1)*1 := mul_le_mul_of_nonneg_left hAA (by positivity)
    _ = _ := mul_one _

end Borcea.MedianEnergy
