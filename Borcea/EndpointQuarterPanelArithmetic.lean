import Borcea.EndpointInnerTwentyPanels
namespace Borcea.QuarterPanels
abbrev node := InnerTwentyPanels.node

structure Row where
  au : ℚ
  xl : ℚ
  xu : ℚ
  rootBound : ℚ
  prim : ℚ
  deriving DecidableEq

def lower (high : Bool) : ℚ := if high then 71/200 else 0
def upper (high : Bool) : ℚ := if high then 393/1000 else 71/200
def coeff (b : Row) (j : ℚ) (t : ℚ) : ℚ := j/(2*(1+b.au))*t+(1/2-j)*t^2
def phase (b : Row) (high : Bool) (l : ℚ) : ℚ := b.xl*min (coeff b (lower high) l) (coeff b (upper high) l)
def remainder (b : Row) (h : ℚ) : ℚ := b.xu*b.au*h^3/(3*(1-b.au*h))
def deficit (s : ℚ) : ℚ := if 16≤s then 1 else InnerTwentyPanels.deficit s
def panel (b : Row) (high : Bool) (i : ℕ) : ℚ :=
  let s := remainder b (node (i+1))
  let E := phase b high (node i)
  if high then SmallMassGrid.negExp E*InnerTwentyPanels.ceil6 s else SmallMassGrid.negExp (max 0 (E-s))*deficit s
def slope (b : Row) (high : Bool) : ℚ := upper high/(2*(1+b.au))+1-2*upper high
def stop (b : Row) (high : Bool) : ℚ := upper high/(2*(1+b.au))+1/2-upper high
def cost (b : Row) (high : Bool) : ℚ :=
  (23/20+b.rootBound-(13/10)/b.xu)*(b.prim+(b.xu/128)*(∑i∈Finset.range 128,panel b high i)+
    SmallMassGrid.negExp (stop b high*b.xl)/slope b high)

end Borcea.QuarterPanels
