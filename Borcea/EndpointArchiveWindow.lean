import Borcea.EndpointArchiveScalar

namespace Borcea.ArchiveSymbol

/-- Closed box in K=n/a and y=1/a, with a chosen reciprocal cutoff and a
uniform upper bound on the normalized signed drift. -/
structure Window (α : Type) where
  kl : α
  ku : α
  yl : α
  yu : α
  tau : α
  drift : α

namespace Window

def valid (w : Window ℚ) : Bool :=
  decide (0<w.kl ∧ w.kl≤w.ku ∧ 0≤w.yl ∧ w.yl≤w.yu ∧
    w.yu<w.tau ∧ w.tau≤1 ∧ w.yu<1 ∧ 0≤w.drift)

def real (w : Window ℚ) : Window ℝ := ⟨w.kl,w.ku,w.yl,w.yu,w.tau,w.drift⟩

def cap {α : Type} [Field α] [LinearOrder α] (w : Window α) :=
  min (w.tau/(w.tau-w.yu)) ((1+w.drift*w.yu/(w.tau-w.yu))/(1+w.yl))

def ik {α : Type} [Field α] [LinearOrder α] (w : Window α) (p : ℕ) :=
  min (1/w.kl) (w.cap/(p:α))

def rlo {α : Type} [Field α] (w : Window α) (p : ℕ) := (p:α)/w.ku

def rhi {α : Type} [Field α] [LinearOrder α] (w : Window α) (p : ℕ) :=
  min ((p:α)/w.kl) w.cap

def hlo {α : Type} [Field α] [LinearOrder α] (w : Window α) (p : ℕ) :=
  1-((p:α)+1)*w.yu*w.ik p

def hhi {α : Type} [Field α] (w : Window α) (p : ℕ) :=
  1-((p:α)+1)*w.yl/w.ku

def xU {α : Type} [Field α] [LinearOrder α] (w : Window α) (p : ℕ) :=
  let T := w.hhi p-w.rlo p
  min ((w.tau*(1-w.rlo p)+w.rlo p*w.yu)/w.hlo p)
    (((max ((w.tau-w.yl)*T) ((w.tau-w.yu)*T))+w.drift*w.yu)/((1-w.yu)*w.hlo p))

def argU {α : Type} [Field α] [LinearOrder α] (w : Window α) (p : ℕ) :=
  w.rhi p/(1-((p:α)-1)*w.yu*w.ik p)

def deltaU {α : Type} [Field α] [LinearOrder α] (w : Window α) (p : ℕ) :=
  let X := w.xU p
  X*(X*(w.yu*w.ik p/w.hlo p)+min X ((w.tau+w.yu)*w.ik p/w.hlo p))

@[simp, norm_cast] theorem cast_cap (w : Window ℚ) : (w.cap:ℝ)=w.real.cap := by
  simp [cap,real]
@[simp, norm_cast] theorem cast_ik (w : Window ℚ) (p : ℕ) : (w.ik p:ℝ)=w.real.ik p := by
  simp [ik,real]
@[simp, norm_cast] theorem cast_rlo (w : Window ℚ) (p : ℕ) : (w.rlo p:ℝ)=w.real.rlo p := by
  simp [rlo,real]
@[simp, norm_cast] theorem cast_rhi (w : Window ℚ) (p : ℕ) : (w.rhi p:ℝ)=w.real.rhi p := by
  simp [rhi,real]
@[simp, norm_cast] theorem cast_hlo (w : Window ℚ) (p : ℕ) : (w.hlo p:ℝ)=w.real.hlo p := by
  simp [hlo,real]
@[simp, norm_cast] theorem cast_hhi (w : Window ℚ) (p : ℕ) : (w.hhi p:ℝ)=w.real.hhi p := by
  simp [hhi,real]
@[simp, norm_cast] theorem cast_xU (w : Window ℚ) (p : ℕ) : (w.xU p:ℝ)=w.real.xU p := by
  simp [xU,real]
@[simp, norm_cast] theorem cast_argU (w : Window ℚ) (p : ℕ) : (w.argU p:ℝ)=w.real.argU p := by
  simp [argU,real]
@[simp, norm_cast] theorem cast_deltaU (w : Window ℚ) (p : ℕ) : (w.deltaU p:ℝ)=w.real.deltaU p := by
  simp [deltaU,real]

/-- The physical normalized quantities entering the two cutoff budgets. -/
structure Feasible (w : Window ℝ) (K y h r x : ℝ) : Prop where
  kl : w.kl≤K
  ku : K≤w.ku
  yl : w.yl≤y
  yu : y≤w.yu
  h0 : 0≤h
  x0 : 0≤x
  r0 : 0≤r
  unsigned : h*x≤w.tau*(1-r)+r*y
  signed : (1-y)*h*x≤(w.tau-y)*(h-r)+w.drift*y
  count : r≤(1+w.drift*y/(w.tau-y))/(1+y)

structure Shape (w : Window ℝ) : Prop where
  kl : 0<w.kl
  ku : w.kl≤w.ku
  yl : 0≤w.yl
  yu : w.yl≤w.yu
  tau : w.yu<w.tau
  tau1 : w.tau≤1
  yu1 : w.yu<1
  drift : 0≤w.drift

theorem valid_shape {w : Window ℚ} (hw : w.valid=true) : w.real.Shape := by
  simp [valid] at hw
  rcases hw with ⟨a,b,c,d,e,f,g,h⟩
  constructor <;> dsimp [real] <;> exact_mod_cast ‹_›

theorem Feasible.r_le_cap {w : Window ℝ} {K y h r x : ℝ} (hw : w.Shape)
    (hp : w.Feasible K y h r x) : r≤w.cap := by
  have hy := hw.yl.trans hp.yl
  have hτ := sub_pos.mpr hw.tau
  have hty : 0<w.tau-y := by linarith only [hw.tau,hp.yu]
  apply le_min
  · apply (le_div_iff₀ hτ).mpr
    nlinarith only [hp.unsigned,mul_nonneg hp.h0 hp.x0,mul_le_mul_of_nonneg_left hp.yu hp.r0]
  · apply hp.count.trans
    have hdu := hw.drift
    have hyl := hw.yl
    have hyu := hy.trans hp.yu
    gcongr <;> first | exact hp.yu | exact hp.yl | positivity

theorem Feasible.geometry {w : Window ℝ} {K y h r x : ℝ} (hw : w.Shape)
    (hp : w.Feasible K y h r x) (p : ℕ) (hp0 : 0<(p:ℝ)) (hr : r=(p:ℝ)/K)
    (hh : h=1-((p:ℝ)+1)*y/K) :
    1/K≤w.ik p ∧ w.rlo p≤r ∧ r≤w.rhi p ∧ w.hlo p≤h ∧ h≤w.hhi p := by
  have hK := hw.kl.trans_le hp.kl
  have hy := hw.yl.trans hp.yl
  have hCap := hp.r_le_cap hw
  have hi : 1/K≤w.ik p := by
    apply le_min (one_div_le_one_div_of_le hw.kl hp.kl)
    apply (le_div_iff₀ hp0).mpr
    rw [hr] at hCap
    calc
      (1/K)*(p:ℝ)=(p:ℝ)/K := by ring
      _ ≤ _ := hCap
  have hilo : w.rlo p≤r := hr ▸ div_le_div_of_nonneg_left hp0.le hK hp.ku
  have hihi := le_min (hr ▸ div_le_div_of_nonneg_left hp0.le hw.kl hp.kl) hCap
  have hyu := hy.trans hp.yu
  refine ⟨hi,hilo,hihi,?_,?_⟩
  · unfold hlo; rw [hh,div_eq_mul_inv,←one_div K]
    gcongr <;> first | exact hp.yu | positivity
  · unfold hhi; rw [hh]
    gcongr <;> first | exact hp.yl | exact hp.ku

theorem Feasible.x_le {w : Window ℝ} {K y h r x : ℝ} (hw : w.Shape)
    (hp : w.Feasible K y h r x) (p : ℕ) (hlo0 : 0<w.hlo p)
    (hrl : w.rlo p≤r) (hhl : w.hlo p≤h) (hhu : h≤w.hhi p) :
    x≤w.xU p := by
  let T := w.hhi p-w.rlo p
  have hy0 := hw.yl.trans hp.yl
  have hty : 0≤w.tau-y := by linarith only [hp.yu,hw.tau]
  apply le_min
  · apply (le_div_iff₀ hlo0).mpr
    have hlo := mul_le_mul_of_nonneg_right hhl hp.x0
    nlinarith only [hp.unsigned,hlo,mul_le_mul_of_nonneg_left hp.yu hp.r0,
      mul_nonneg (sub_nonneg.mpr hrl) (sub_nonneg.mpr hw.tau.le)]
  · apply (le_div_iff₀ (mul_pos (sub_pos.mpr hw.yu1) hlo0)).mpr
    have hpre := mul_le_mul_of_nonneg_right (mul_le_mul (by linarith only [hp.yu] : 1-w.yu≤1-y)
      hhl hlo0.le (by linarith only [hw.yu1,hp.yu])) hp.x0
    have hdiff := mul_le_mul_of_nonneg_left (show h-r≤T by dsimp [T]; linarith only [hrl,hhu]) hty
    have hT : (w.tau-y)*T ≤ max ((w.tau-w.yl)*T) ((w.tau-w.yu)*T) := by
      rcases le_total 0 T with ht|ht
      · exact (mul_le_mul_of_nonneg_right (by linarith only [hp.yl]) ht).trans (le_max_left _ _)
      · exact (mul_le_mul_of_nonpos_right (by linarith only [hp.yu]) ht).trans (le_max_right _ _)
    linarith only [hp.signed,hpre,hdiff,hT,mul_le_mul_of_nonneg_left hp.yu hw.drift]

theorem Feasible.arg_le {w : Window ℝ} {K y h r x : ℝ} (hw : w.Shape)
    (hp : w.Feasible K y h r x) (p : ℕ) (hp1 : 1≤(p:ℝ)) (hi : 1/K≤w.ik p)
    (hr : r≤w.rhi p) (hden : 0<1-((p:ℝ)-1)*w.yu*w.ik p) :
    r/(1-((p:ℝ)-1)*y/K) ≤ w.argU p := by
  have hK := hw.kl.trans_le hp.kl
  have hy := hw.yl.trans hp.yl
  have hyu := hy.trans hp.yu
  have hpp := sub_nonneg.mpr hp1
  have hh : ((p:ℝ)-1)*y/K ≤ ((p:ℝ)-1)*w.yu*w.ik p := by
    rw [div_eq_mul_inv,←one_div K]; gcongr <;> first | exact hp.yu | positivity
  unfold argU
  exact div_le_div₀ (hp.r0.trans hr) hr hden (by linarith only [hh])

theorem Feasible.delta_le {w : Window ℝ} {K y h r x : ℝ} (hw : w.Shape)
    (hp : w.Feasible K y h r x) (p : ℕ) (hi : 1/K≤w.ik p) (hhl : w.hlo p≤h)
    (hden : 0<w.hlo p) (hx : x≤w.xU p) :
    x*(x*(y/(K*h))+min x ((w.tau+y)/(K*h)))≤w.deltaU p := by
  have hK := hw.kl.trans_le hp.kl
  have hy := hw.yl.trans hp.yl
  have hh0 := hden.trans_le hhl
  have htau : 0≤w.tau := hw.yl.trans (hw.yu.trans hw.tau.le)
  have hi0 : 0≤w.ik p := (one_div_nonneg.mpr hK.le).trans hi
  have hX := hp.x0.trans hx
  have hpY (q Q : ℝ) (hq : 0≤q) (hqQ : q≤Q) : q/(K*h)≤Q*w.ik p/w.hlo p := by
    have hQ := hq.trans hqQ
    rw [show q/(K*h)=q*(1/K)/h by ring]
    exact div_le_div₀ (by positivity) (mul_le_mul hqQ hi (by positivity) (hq.trans hqQ)) hden hhl
  have hyI := hpY y w.yu hy hp.yu
  have haI := hpY (w.tau+y) (w.tau+w.yu) (by positivity) (by linarith only [hp.yu])
  unfold deltaU
  have hpos : 0≤x*(y/(K*h))+min x ((w.tau+y)/(K*h)) :=
    add_nonneg (mul_nonneg hp.x0 (by positivity)) (le_min hp.x0 (by positivity))
  exact mul_le_mul hx (add_le_add (mul_le_mul hx hyI (by positivity) hX) (min_le_min hx haI)) hpos hX

end Window
end Borcea.ArchiveSymbol

