import Borcea.EndpointOuterChordGrid

namespace Borcea.OuterChord


theorem panel_upper (b : Box) (ok : Admissible b) (l h : ℚ) {a r X x u t F : ℝ}
    (af : b.radius.Contains a) (rf : b.ratio.Contains r) (X0 : (b.root:ℝ)≤X)
    (hl : 0≤(l:ℝ)) (xl : (l:ℝ)≤x) (xh : x≤(h:ℝ)) (tt : 0≤t) (t1 : t≤1)
    (ue : u=a*t) (xe : x=u*X)
    (first : F≤33/20*Real.exp (-(r*a*X)*x+x^2/2))
    (second : F≤9/2*Real.exp (-((1/2-r)*x^2/(1+u))-(r*a*X)*x*(1-t)/(1+u)^2)) :
    F≤(nodePrice b l h:ℝ) := by
  rcases ok with ⟨a1,_,rn,Rh,rootp,_⟩
  have al : 0<(b.radius.lo:ℝ) := Rat.cast_pos.mpr (lt_trans (by decide) a1)
  have ap := al.trans_le af.1
  have rr : 0≤(b.ratio.lo:ℝ) := Rat.cast_nonneg.mpr rn
  have rp := rr.trans rf.1
  have RU : (b.ratio.hi:ℝ)≤1/2 := by simpa using (Rat.cast_le (K:=ℝ)).mpr Rh
  have XP : 0<(b.root:ℝ) := Rat.cast_pos.mpr rootp
  have xp := XP.trans_le X0
  let U : ℝ := min (b.radius.hi:ℝ) ((h:ℝ)/b.root)
  let G : ℝ := (b.ratio.lo:ℝ)*b.radius.lo*b.root
  have un : 0≤u := ue ▸ mul_nonneg ap.le tt
  have xn := hl.trans xl
  have UU : u≤U := le_min ((ue ▸ mul_le_of_le_one_right ap.le t1).trans af.2)
    ((le_div_iff₀ XP).mpr ((mul_le_mul_of_nonneg_left X0 un).trans (xe ▸ xh)))
  have U0 := un.trans UU
  have g0 : 0≤G := mul_nonneg (mul_nonneg rr al.le) XP.le
  have gcap : G≤r*a*X := mul_le_mul (mul_le_mul rf.1 af.1 al.le rp) X0 XP.le (mul_nonneg rp ap.le)
  have lead := mul_le_mul gcap xl hl (g0.trans gcap)
  have dt : max 0 (1-U/(b.radius.lo:ℝ)) ≤ 1-t := by
    apply max_le (sub_nonneg.mpr t1)
    apply sub_le_sub_left
    apply (le_div_iff₀ al).mpr
    exact (mul_le_mul_of_nonneg_left af.1 tt).trans (by simpa only [mul_comm t a,←ue] using UU)
  have gap0 : 0≤1/2-(b.ratio.hi:ℝ) := sub_nonneg.mpr RU
  have cr := mul_le_mul (sub_le_sub_left rf.2 (1/2)) (pow_le_pow_left₀ hl xl 2)
    (sq_nonneg _) (gap0.trans (sub_le_sub_left rf.2 _))
  have denom : 1+u≤1+U := by linarith only [UU]
  have co := div_le_div₀ (mul_nonneg (sub_nonneg.mpr (rf.2.trans RU)) (sq_nonneg x)) cr
    (show 0<1+u by linarith only [un]) denom
  have bc := mul_le_mul lead dt (le_max_left _ _) (mul_nonneg (g0.trans gcap) xn)
  have drift := div_le_div₀ (mul_nonneg (mul_nonneg (g0.trans gcap) xn) (sub_nonneg.mpr t1)) bc
    (sq_pos_of_pos (by linarith only [un] : 0<1+u)) (pow_le_pow_left₀ (by linarith only [un]) denom 2)
  let ur := min b.radius.hi (h/b.root)
  let gr := b.ratio.lo*b.radius.lo*b.root
  let c := (1/2-b.ratio.hi)*l^2/(1+ur)+gr*l*max 0 (1-ur/b.radius.lo)/(1+ur)^2
  let e := gr*l-h^2/2
  have cz : 0≤c := by
    have ul : 0≤ur := Rat.cast_nonneg.mp (by simpa [ur,U] using U0 : 0≤(ur:ℝ))
    dsimp only [c,gr];positivity [sub_nonneg.mpr Rh,Rat.cast_nonneg.mp hl,le_of_lt rootp,le_of_lt (lt_trans (by decide : (0:ℚ)<1) a1)]
  have cg : (c:ℝ)≤(1/2-r)*x^2/(1+u)+(r*a*X)*x*(1-t)/(1+u)^2 := by
    simpa [c,ur,gr,U,G] using add_le_add co drift
  have cexp := FockArithmetic.expUp_sound (-c) (by linarith only [cz])
  have cap : F≤(9/2:ℝ)*(FockArithmetic.expUp (-c):ℝ) := by
    apply second.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hneg : -((1/2-r)*x^2/(1+u))-(r*a*X)*x*(1-t)/(1+u)^2 ≤ -(c:ℝ) := by linarith only [cg]
    exact (Real.exp_le_exp.mpr hneg).trans (by simpa using cexp)
  change F≤((if 0≤e then min ((9/2)*FockArithmetic.expUp (-c)) ((33/20)*FockArithmetic.expUp (-e)) else (9/2)*FockArithmetic.expUp (-c) : ℚ):ℝ)
  split_ifs with hE
  · rw [Rat.cast_min];apply le_min (by simpa using cap)
    have ex := FockArithmetic.expUp_sound (-e) (by linarith only [hE])
    apply first.trans
    push_cast
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have : (e:ℝ) = G*(l:ℝ)-(h:ℝ)^2/2 := by simp [e,gr,G]
    have nexp : -(r*a*X)*x+x^2/2 ≤ -(e:ℝ) := by linarith only [lead,pow_le_pow_left₀ xn xh 2,this]
    exact (Real.exp_le_exp.mpr nexp).trans (by simpa using ex)
  · simpa using cap

end Borcea.OuterChord