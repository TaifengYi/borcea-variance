import Borcea.EndpointOuterPadePhysical
import Borcea.EndpointOuterPadeBudget
import Borcea.EndpointOuterPadeBoundary

namespace Borcea.OuterPade
open BorceaVariance MeasureTheory

theorem excludes {m : ℕ} (hm : 299≤m) (mhi : m≤10000) {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ}
    (V : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 7/2≤a) (hA : a≤6) (hμ : 1/100≤(mean (reciprocalFamily a ζ)).re)
    {L U : ℚ} (cov : Covers ⟨L,U,0,2,0,1⟩) (hl : (L:ℝ)≤a) (hu : a≤(U:ℝ)) : False := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let S := Real.sqrt ((m:ℝ)*a)
  let ρ := a/S
  let k := a*s
  let W := ∑j,‖q j‖^2
  let X := ∑j,(q j).re
  let J := ∑j,(q j).im^2
  let R := ρ*X
  obtain ⟨b,v,ok,f,dn,dh,cd,ca⟩ := physical_box hm V ζ hζ ha hA hμ cov hl hu
  change Scaled q a b v S ρ k R at f
  change a^2*s≤(b.au:ℝ)*b.ku at cd
  change a^3*s≤(b.au:ℝ)^2*b.ku at ca
  obtain ⟨_,_,_,_,_,_,_,_,_,cases⟩ := ok
  have ap := V.radius_pos
  rcases cases with directCase|angleCase
  · have budget := total_moment hm mhi V ζ hζ ha hA b v f 1 (fun _=>1) continuous_const (fun _=>zero_le_one)
      (fun _=>1) (fun _=>zero_le_one) (C:=(b.ku:ℝ)) (U:=1) (fun _ _ _ _ _ _=>by norm_num)
      (fun _ _=>le_rfl) (by simpa using f.mass.le.trans f.ku) cd
    have floor := EndpointShape.direct_outer_floor hm V ζ hζ (by linarith only [ha])
    have ck := Rat.cast_lt (K:=ℝ) |>.mpr directCase
    dsimp only [direct] at ck
    simp only [Nat.reduceAdd,pow_one,mul_one] at budget
    push_cast at budget ck
    linarith only [floor,budget,ck]
  obtain ⟨cp,ru,rl,gp,rootMax,rootMin,gs,mw,ac,price⟩ := angleCase
  have gr := Rat.cast_le (K:=ℝ) |>.mpr gs
  push_cast at gr
  have wf : WeightFits b v := ⟨by exact_mod_cast cp,by exact_mod_cast ru,by exact_mod_cast rl,
    by exact_mod_cast gp,gr⟩
  have kn := f.k0.trans f.kl
  have kL : (v.rootL:ℝ)≤Real.sqrt k :=
    (Real.le_sqrt (by exact_mod_cast rl) kn).mpr ((by exact_mod_cast rootMin : (v.rootL:ℝ)^2≤b.kl).trans f.kl)
  have kU : Real.sqrt k≤(v.rootU:ℝ) := (Real.sqrt_le_left (by exact_mod_cast ru.le)).mpr
    (f.ku.trans (by exact_mod_cast rootMax))
  let N := a^2*W
  let M := ∑j,(a:ℂ)*q j
  let Q := ∑j,((a:ℂ)*q j)^2
  let H := Real.sqrt N+‖M‖
  let K := markedGaussianAdjoint M Q
  let G (t:ℝ) := H*‖K t‖
  have Gn (t : ℝ) : 0≤G t := mul_nonneg (add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  have cK : Continuous K := continuous_iff_continuousAt.mpr fun t => (markedGaussianAdjoint_deriv M Q t).continuousAt
  have cG : Continuous G := continuous_const.mul cK.norm
  have hm0 : 0<m := by omega
  have np : 0<N := mul_pos (sq_pos_of_pos ap) f.wp
  have mIdent : M=(a:ℂ)*∑j,q j := by dsimp only [M];rw [Finset.mul_sum]
  have mreal : S*R=M.re := by
    rw [mIdent,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum]
    rw [←f.drift,←f.ρS];ring
  have mp : 0≤M.re := by rw [←mreal];exact mul_nonneg f.Sp.le (f.d0.trans f.dR)
  have qIdent : Q=((a^2:ℝ):ℂ)*∑j,q j^2 := by dsimp only [Q];push_cast;simp [mul_pow,Finset.mul_sum]
  obtain ⟨_,_,_,_,qe,qn,_⟩ := V.gaussian_reciprocal_moments hm0 ζ hζ
  have qreal : (curve b:ℝ)*N≤Q.re := by
    rw [qIdent,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,qe]
    dsimp only [N,W]
    nlinarith only [mul_le_mul_of_nonneg_left f.jHi (sq_nonneg a)]
  have qnorm : ‖Q‖≤N := by
    rw [qIdent,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left qn (sq_nonneg a)
  have sqN : S*Real.sqrt k=Real.sqrt N := by
    have n : N=S^2*k := by dsimp only [N,W];rw [←f.mass,←f.ρS];ring
    rw [n,Real.sqrt_mul (sq_nonneg S),Real.sqrt_sq f.Sp.le]
  have w (l:ℚ) (ln : 0≤(l:ℝ)) (t x : ℝ) (tp : 0≤t) (xt : S*t=x) (lx : (l:ℝ)≤x) :
      G t≤(weight b v l:ℝ) := by
    apply weight_upper b v wf np M Q mp qreal qnorm tp l
    exact normalized_den b v wf np f.Sp tp xt sqN M Q mreal qreal f.d0 f.dR kL kU l ln lx
  have unif (t : ℝ) (tp : 0≤t) : G t≤(maxWeight b v:ℝ) :=
    (w 0 (by norm_num) t (S*t) tp rfl (by simpa using mul_nonneg f.Sp.le tp)).trans
      (Rat.cast_le.mpr (weight_le_max b v 0))
  have Zn (i : ℕ) : 0≤weight b v (node i) := by
    have pos : 0≤maxWeight b v := by unfold maxWeight;positivity
    unfold weight
    split_ifs with d
    · exact le_min pos (by positivity)
    · exact pos
  have cubic : ρ^(2+1)*W≤(b.ku:ℝ)*v.rho := by
    have h : ρ^(2+1)*W=k*ρ := by change ρ^3*W=_;rw [←f.mass];ring
    rw [h]
    exact mul_le_mul f.ku f.hρ f.ρp.le (kn.trans f.ku)
  have budget := total_moment hm mhi V ζ hζ ha hA b v f 2 G cG Gn (fun j=>weight b v (node j)) Zn
    (U:=(maxWeight b v:ℝ)) (fun j _ x lx _ _=>w _ (node_nonneg j) (x/S) x
      (div_nonneg ((node_nonneg j).trans lx) f.Sp.le) (by field_simp [f.Sp.ne']) lx)
    (fun t ht=>unif t (by linarith only [ht.1])) cubic ca
  let r := min 1 (drift b:ℝ)
  have low := V.marked_unit_sector hm0 ζ hζ (r:=r) (c:=(curve b:ℝ)) (le_min zero_le_one dn)
    (min_le_left _ _) ((min_le_right _ _).trans dh) (by exact_mod_cast cp) (sector_of_check b dn ac) f.jHi
  change 1≤H*‖K 0‖ at low
  have floor := necessary_weighted hm V ζ hζ (by linarith only [ha]) hA hμ low
    ((unif 1 (by norm_num)).trans (by exact_mod_cast mw))
  change 99/100≤a^3*(∫t in (0:ℝ)..1,t^2*(directMajorant q a t*G t)) at floor
  have ck := Rat.cast_lt (K:=ℝ) |>.mpr price
  dsimp only [adjoint] at ck
  simp only [Nat.reduceAdd] at budget
  push_cast at ck budget
  linarith only [ck,budget,floor]

end Borcea.OuterPade
