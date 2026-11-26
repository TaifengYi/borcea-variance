import Borcea.QuarticScalar

namespace Borcea.LowDegreeCover.QuarticScalar

open FiniteCells
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def row0 : LogRow := ⟨1,0,by decide +kernel⟩
def row1 : LogRow := ⟨40,4,by decide +kernel⟩
def row2 : LogRow := ⟨(1/2),(-47632711535/68719476736),by decide +kernel⟩
def row3 : LogRow := ⟨(3/4),(-19769361471/68719476736),by decide +kernel⟩
def row4 : LogRow := ⟨(5/8),(-8074600863/17179869184),by decide +kernel⟩
def row5 : LogRow := ⟨(11/16),(-3218592221/8589934592),by decide +kernel⟩
def row6 : LogRow := ⟨(7/8),(-9176207415/68719476736),by decide +kernel⟩
def row7 : LogRow := ⟨(15/16),(-1108763347/17179869184),by decide +kernel⟩
def row8 : LogRow := ⟨(13/16),(-14268868483/68719476736),by decide +kernel⟩
def row9 : LogRow := ⟨(25/32),(-2120511921/8589934592),by decide +kernel⟩
def row10 : LogRow := ⟨(31/32),(-2181753921/68719476736),by decide +kernel⟩
def row11 : LogRow := ⟨(63/64),(-270554709/17179869184),by decide +kernel⟩
def row12 : LogRow := ⟨(61/64),(-3299168407/68719476736),by decide +kernel⟩
def row13 : LogRow := ⟨(127/128),(-538979037/68719476736),by decide +kernel⟩
def row14 : LogRow := ⟨(27/32),(-2918843223/17179869184),by decide +kernel⟩
def row15 : LogRow := ⟨(29/32),(-6764750279/68719476736),by decide +kernel⟩
def row16 : LogRow := ⟨(1/4),(-23816355771/17179869184),by decide +kernel⟩
def row17 : LogRow := ⟨(3/8),(-16850518255/17179869184),by decide +kernel⟩
def row18 : LogRow := ⟨(9/16),(-9884680739/17179869184),by decide +kernel⟩
def row19 : LogRow := ⟨yBound (5/4),(2744970465/2147483648),by decide +kernel⟩
def row20 : LogRow := ⟨yBound (5/8),(48580204897/68719476736),by decide +kernel⟩
def row21 : LogRow := ⟨yBound (15/16),(67714251261/68719476736),by decide +kernel⟩
def row22 : LogRow := ⟨yBound (35/32),(77793358875/68719476736),by decide +kernel⟩
def row23 : LogRow := ⟨yBound (75/64),(82832274501/68719476736),by decide +kernel⟩
def row24 : LogRow := ⟨yBound (155/128),(10667610187/8589934592),by decide +kernel⟩
def row25 : LogRow := ⟨yBound (25/32),(57853836583/68719476736),by decide +kernel⟩
def row26 : LogRow := ⟨yBound (55/64),(62736667133/68719476736),by decide +kernel⟩
def row27 : LogRow := ⟨yBound (65/64),(36372336379/34359738368),by decide +kernel⟩
def row28 : LogRow := ⟨yBound (145/128),(20078889627/17179869184),by decide +kernel⟩
def row29 : LogRow := ⟨yBound (115/128),(65216415431/68719476736),by decide +kernel⟩
def row30 : LogRow := ⟨yBound (225/256),(15993487413/17179869184),by decide +kernel⟩
def row31 : LogRow := ⟨yBound (235/256),(16615848887/17179869184),by decide +kernel⟩

end Borcea.LowDegreeCover.QuarticScalar
