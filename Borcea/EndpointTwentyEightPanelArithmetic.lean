import Borcea.EndpointInnerTwentyPanels
namespace Borcea.TwentyEightPanels
abbrev node := InnerTwentyPanels.node

structure Row where
  au : ℚ
  xl : ℚ
  xu : ℚ
  rootBound : ℚ
  prim : ℚ
  deriving DecidableEq

def lower (high : Bool) : ℚ := if high then 29/80 else 0
def upper (high : Bool) : ℚ := if high then 2/5 else 29/80
def coeff (b : Row) (j : ℚ) (t : ℚ) : ℚ := j/(2*(1+b.au))*t+(1/2-j)*t^2
def early (b : Row) (t : ℚ) : ℚ :=
  min (t^2/2) (min (coeff b (3/10) t) ((29/80)/(1219/500)*t+(1/2-29/80)*t^2))
def phase (b : Row) (high : Bool) (l : ℚ) : ℚ :=
  b.xl*(if high then min (coeff b (lower high) l) (coeff b (upper high) l) else early b l)
def cone (b : Row) (high : Bool) : ℚ := if high then 2*(1+b.au) else 1219/500
def remainder (b : Row) (h : ℚ) : ℚ := b.xu*b.au*h^3/(3*(1-b.au*h))
def deficit (s : ℚ) : ℚ := if 16≤s then 1 else InnerTwentyPanels.deficit s
def panel (b : Row) (high : Bool) (i : ℕ) : ℚ :=
  let s := remainder b (node (i+1))
  let E := phase b high (node i)
  if high then SmallMassGrid.negExp E*InnerTwentyPanels.ceil6 s else SmallMassGrid.negExp (max 0 (E-s))*deficit s
def slope (b : Row) (high : Bool) : ℚ := upper high/cone b high+1-2*upper high
def stop (b : Row) (high : Bool) : ℚ := upper high/cone b high+1/2-upper high
def cost (b : Row) (high : Bool) : ℚ :=
  (241/200+b.rootBound-(9/4)/b.xu)*(b.prim+(b.xu/128)*(∑i∈Finset.range 128,panel b high i)+
    SmallMassGrid.negExp (stop b high*b.xl)/slope b high)

end Borcea.TwentyEightPanels
