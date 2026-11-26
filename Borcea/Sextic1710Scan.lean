import Borcea.Sextic1710Variance
import Mathlib.Tactic.Rify

namespace Borcea.VarianceScan

structure Row where
  height : ℚ
  plus : ℚ
  minus : ℚ
  middle : ℚ

def rowOK (n : ℕ) (cap l u : ℚ) (r : Row) : Bool :=
  let N : ℚ := n
  let A := (N-2)*u/2
  let a := (N-2)*l/2
  let loss := max 0 (r.height-a)
  let total := r.plus+(N-2)*r.middle+r.minus
  decide (0≤r.height ∧ N/2-N*(N-2)*l^2/4≤r.height^2 ∧
    (r.height+A)^17≤r.plus^7 ∧ 0≤r.plus ∧ loss^17≤r.minus^7 ∧ 0≤r.minus ∧
    u^17≤r.middle^7 ∧ 0≤r.middle ∧ total^14≤N^14*cap^17)

inductive Tree where
  | outside
  | leaf (r : Row)
  | split (left right : Tree)

def accepts (n : ℕ) (cap : ℚ) : Tree → ℚ → ℚ → Bool
  | .outside,l,_ => decide (1 < ((n:ℚ)-1)*l^2)
  | .leaf r,l,u => rowOK n cap l u r
  | .split left right,l,u =>
    accepts n cap left l ((l+u)/2) && accepts n cap right ((l+u)/2) u

private theorem root_power_le {x y : ℝ} (hx : 0≤x) (hy : 0≤y) (h : x^17≤y^7) : x^(17/7:ℝ)≤y := by
  apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hx _) hy (by decide : (7:ℕ)≠0)).mp
  rw [← Real.rpow_mul_natCast hx]; norm_num; simpa using h

private theorem total_le {n cap t : ℝ} (hn : 0≤n) (hc : 0≤cap) (ht : 0≤t)
    (h : t^14 ≤ n^14*cap^17) : t ≤ n*cap^(17/14:ℝ) := by
  apply (pow_le_pow_iff_left₀ ht (mul_nonneg hn (Real.rpow_nonneg hc _)) (by decide : (14:ℕ)≠0)).mp
  rw [mul_pow,← Real.rpow_mul_natCast hc]; norm_num; simpa using h

private theorem row_sound {n : ℕ} (hn : 3≤n) {cap l u : ℚ} (hcap : 0≤cap) (hl : 0≤l)
    (r : Row) (h : rowOK n cap l u r = true) {w : ℝ} (hw : (n:ℝ)-1≥0)
    (hwn : ((n:ℝ)-1)*w^2≤1) (hlw : (l:ℝ)≤|w|) (hwu : |w|≤u) :
    let A := ((n:ℝ)-2)*w/2
    let H := Real.sqrt ((n:ℝ)/2-(n:ℝ)*((n:ℝ)-2)*w^2/4)
    |-A-H|^(17/7:ℝ)+((n:ℝ)-2)*|w|^(17/7:ℝ)+|-A+H|^(17/7:ℝ) ≤ (n:ℝ)*(cap:ℝ)^(17/14:ℝ) := by
  intro A H
  let N : ℝ := n
  have hN : 3≤N := by dsimp [N]; exact_mod_cast hn
  have h' : 0≤(r.height:ℝ) ∧ N/2-N*(N-2)*(l:ℝ)^2/4≤(r.height:ℝ)^2 ∧
      ((r.height:ℝ)+(N-2)*(u:ℝ)/2)^17≤(r.plus:ℝ)^7 ∧ 0≤(r.plus:ℝ) ∧
      (max 0 ((r.height:ℝ)-(N-2)*(l:ℝ)/2))^17≤(r.minus:ℝ)^7 ∧ 0≤(r.minus:ℝ) ∧
      (u:ℝ)^17≤(r.middle:ℝ)^7 ∧ 0≤(r.middle:ℝ) ∧
      ((r.plus:ℝ)+(N-2)*(r.middle:ℝ)+(r.minus:ℝ))^14 ≤ N^14*(cap:ℝ)^17 := by
    dsimp only [rowOK] at h
    have hh := of_decide_eq_true h
    rify at hh; exact hh
  rcases h' with ⟨hh0,hh,hplus,hp0,hminus,hm0,hwPow,hmw0,htotal⟩
  have hn2 : 0≤N-2 := by linarith
  have hl0 : 0≤(l:ℝ) := by exact_mod_cast hl
  have hu0 := (abs_nonneg w).trans hwu
  have hdiff : 0≤N/2-N*(N-2)*w^2/4-((N-2)*w/2)^2 := by
    change (N-1)*w^2≤1 at hwn
    nlinarith only [mul_le_mul_of_nonneg_left hwn hn2]
  have hrad : 0≤N/2-N*(N-2)*w^2/4 := by nlinarith only [hdiff,sq_nonneg ((N-2)*w/2)]
  have hHsq : H^2=N/2-N*(N-2)*w^2/4 := Real.sq_sqrt hrad
  have hA : |A|=(N-2)*|w|/2 := by dsimp only [A]; rw [abs_div,abs_mul,abs_of_nonneg hn2,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hH0 : 0≤H := Real.sqrt_nonneg _
  have hAH : |A|≤H := by
    apply (sq_le_sq₀ (abs_nonneg _) hH0).mp; rw [sq_abs,hHsq]; exact sub_nonneg.mp hdiff
  have hH : H≤(r.height:ℝ) := by
    apply (Real.sqrt_le_left hh0).2
    have hl2 := pow_le_pow_left₀ hl0 hlw 2
    rw [sq_abs] at hl2
    nlinarith only [hh,mul_le_mul_of_nonneg_left hl2 (mul_nonneg (by linarith : 0≤N) hn2)]
  have plus : (H+|A|)^(17/7:ℝ) ≤ (r.plus:ℝ) := by
    apply (Real.rpow_le_rpow (add_nonneg hH0 (abs_nonneg _)) _ (by norm_num : 0≤(17/7:ℝ))).trans
      (root_power_le (x:=(r.height:ℝ)+(N-2)*u/2) (by positivity) hp0 hplus)
    rw [hA]; linarith only [hH,mul_le_mul_of_nonneg_left hwu hn2]
  have minus : (H-|A|)^(17/7:ℝ) ≤ (r.minus:ℝ) := by
    apply (Real.rpow_le_rpow (sub_nonneg.mpr hAH) _ (by norm_num : 0≤(17/7:ℝ))).trans
      (root_power_le (le_max_left _ _) hm0 hminus)
    apply le_trans _ (le_max_right _ _)
    rw [hA]; linarith only [hH,mul_le_mul_of_nonneg_left hlw hn2]
  have middle := (Real.rpow_le_rpow (abs_nonneg _) hwu (by norm_num : 0≤(17/7:ℝ))).trans
    (root_power_le hu0 hmw0 hwPow)
  have total := total_le (n:=N) (by linarith) (by exact_mod_cast hcap)
    (show 0≤(r.plus:ℝ)+(N-2)*(r.middle:ℝ)+(r.minus:ℝ) by positivity) htotal
  have hs : |-A-H|^(17/7:ℝ)+|-A+H|^(17/7:ℝ)=(H+|A|)^(17/7:ℝ)+(H-|A|)^(17/7:ℝ) := by
    have ha' : -H≤A ∧ A≤H := abs_le.mp hAH
    rw [abs_of_nonpos (by linarith : -A-H≤0),abs_of_nonneg (by linarith : 0≤-A+H)]
    rcases le_total 0 A with ha | ha
    · rw [abs_of_nonneg ha]; congr 2 <;> ring
    · rw [abs_of_nonpos ha,add_comm (_^_),show -(-A-H)=H+A by ring,show -A+H=H-A by ring]; ring_nf
  change _ ≤ N*(cap:ℝ)^(17/14:ℝ)
  change |-A-H|^(17/7:ℝ)+ (N-2)*|w|^(17/7:ℝ)+|-A+H|^(17/7:ℝ) ≤ _
  linarith only [hs,plus,minus,mul_le_mul_of_nonneg_left middle hn2,total]

private theorem scan_sound {n : ℕ} (hn : 3≤n) (cap : ℚ) (hcap : 0≤cap) (tree : Tree)
    (w : ℝ) (hw : ((n:ℝ)-1)*w^2≤1) {l u : ℚ} (hl : 0≤l) (hlu : l≤u)
    (hlw : (l:ℝ)≤|w|) (hwu : |w|≤u) (h : accepts n cap tree l u = true) :
    let A := ((n:ℝ)-2)*w/2
    let H := Real.sqrt ((n:ℝ)/2-(n:ℝ)*((n:ℝ)-2)*w^2/4)
    |-A-H|^(17/7:ℝ)+((n:ℝ)-2)*|w|^(17/7:ℝ)+|-A+H|^(17/7:ℝ) ≤ (n:ℝ)*(cap:ℝ)^(17/14:ℝ) := by
  have hn1 : 0≤(n:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1≤n by omega))
  induction tree generalizing l u with
  | outside =>
    have he := of_decide_eq_true h
    have he' : 1<((n:ℝ)-1)*(l:ℝ)^2 := by exact_mod_cast he
    have hs := pow_le_pow_left₀ (by exact_mod_cast hl : 0≤(l:ℝ)) hlw 2
    rw [sq_abs] at hs
    exact False.elim (he'.not_ge ((mul_le_mul_of_nonneg_left hs hn1).trans hw))
  | leaf r => exact row_sound hn hcap hl r h hn1 hw hlw hwu
  | split ltree rtree ihl ihr =>
    obtain ⟨hL,hR⟩ := Bool.and_eq_true_iff.mp h
    let d := (l+u)/2
    have hd1 : l≤d := by dsimp [d]; linarith
    have hd2 : d≤u := by dsimp [d]; linarith
    rcases le_total |w| (d:ℝ) with he | he
    · exact ihl hl hd1 hlw he hL
    · exact ihr (hl.trans hd1) hd2 he hwu hR

/-- Every accepted rational partition certifies its quadratic cap at 17/10. -/
theorem physical_of_accepts {n : ℕ} (hn : 3≤n) {cap : ℚ} (hcap : 1≤cap) (tree : Tree)
    (h : accepts n cap tree 0 1=true) (z : Fin n → ℂ) (hz : ∑ j,z j=0)
    (hv : variance (17/10) z < 1) : (∑ j, ‖z j‖^2)/(n:ℝ) ≤ (cap:ℝ) := by
  apply ordinary_variance_of_scan hn z hz hv (by exact_mod_cast hcap)
  intro w hw
  have hn' : 3≤(n:ℝ) := by exact_mod_cast hn
  have h1 : 1≤Real.sqrt ((n:ℝ)-1) := (Real.le_sqrt (by norm_num) (by linarith)).2 (by linarith)
  have hsq := Real.sq_sqrt (by linarith : 0≤(n:ℝ)-1)
  have hp : 0<Real.sqrt ((n:ℝ)-1) := zero_lt_one.trans_le h1
  have hu : |w| ≤ 1 := hw.trans ((div_le_one hp).2 h1)
  have ht := (le_div_iff₀ hp).mp hw
  have hs := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hp.le) ht 2
  rw [mul_pow,sq_abs,hsq,one_pow,mul_comm] at hs
  exact scan_sound hn cap (le_trans (by norm_num) hcap) tree w hs (l:=0) (u:=1) (by norm_num) (by norm_num)
    (by simp) (by simpa using hu) h
end Borcea.VarianceScan