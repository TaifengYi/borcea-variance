import Borcea.EndpointInterior300Prices

namespace Borcea.ScaledDrift.Interior300
open Borcea.ScaledDrift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def box151 : Box := ⟨(1429/1000), (1543/1000), (127/10), (58/125)⟩
theorem price151 : Adjoint box151 (2/5) (23/20) (17/20) := by decide +kernel

def box152 : Box := ⟨(1429/1000), (1543/1000), (62/5), (233/500)⟩
theorem price152 : Adjoint box152 (2/5) (6/5) (17/20) := by decide +kernel

def box153 : Box := ⟨(263/200), (1543/1000), (57/5), (271/500)⟩

def box154 : Box := ⟨(263/200), (1543/1000), (64/5), (443/1000)⟩
theorem price154 : Adjoint box154 (2/5) (49/40) (17/20) := by decide +kernel

def box155 : Box := ⟨(263/200), (1543/1000), (63/5), (89/200)⟩
theorem price155 : Adjoint box155 (2/5) (5/4) (17/20) := by decide +kernel

def box156 : Box := ⟨(263/200), (1429/1000), (119/10), (433/1000)⟩
theorem price156 : Adjoint box156 (2/5) (13/10) (17/20) := by decide +kernel

def box157 : Box := ⟨(1429/1000), (1543/1000), (117/10), (19/40)⟩
theorem price157 : Direct box157 := by decide +kernel

def box158 : Box := ⟨(263/200), (1429/1000), (23/2), (11/25)⟩
theorem price158 : Adjoint box158 (2/5) (27/20) (17/20) := by decide +kernel

def box159 : Box := ⟨(1429/1000), (1543/1000), (57/5), (479/1000)⟩
theorem price159 : Direct box159 := by decide +kernel

def box160 : Box := ⟨(263/200), (1429/1000), (119/10), (419/1000)⟩
theorem price160 : Adjoint box160 (2/5) (11/8) (17/20) := by decide +kernel

def box161 : Box := ⟨(263/200), (1429/1000), (117/10), (211/500)⟩
theorem price161 : Adjoint box161 (2/5) (7/5) (17/20) := by decide +kernel

def box162 : Box := ⟨(1429/1000), (1543/1000), 11, (19/40)⟩
theorem price162 : Direct box162 := by decide +kernel

def box163 : Box := ⟨(1429/1000), (1543/1000), (57/5), (59/125)⟩

def box164 : Box := ⟨(1429/1000), (1543/1000), 12, (56/125)⟩

def box165 : Box := ⟨(263/200), (1543/1000), (101/10), (153/250)⟩

def box166 : Box := ⟨(1543/1000), (443/250), (129/10), (11/20)⟩
theorem price166 : Direct box166 := by decide +kernel

def box167 : Box := ⟨(1543/1000), (443/250), (29/2), (72/125)⟩
theorem price167 : Direct box167 := by decide +kernel

def box168 : Box := ⟨(1543/1000), (443/250), (147/10), (287/500)⟩
theorem price168 : Direct box168 := by decide +kernel

def box169 : Box := ⟨(1543/1000), (443/250), (73/5), (277/500)⟩
theorem price169 : Direct box169 := by decide +kernel

def box170 : Box := ⟨(1543/1000), (443/250), (143/10), (68/125)⟩

def box171 : Box := ⟨(1543/1000), (443/250), (141/10), (533/1000)⟩

def box172 : Box := ⟨(443/250), 2, (63/5), (651/1000)⟩
theorem price172 : Direct box172 := by decide +kernel

def box173 : Box := ⟨(1543/1000), 2, (63/5), (651/1000)⟩

def box174 : Box := ⟨(1543/1000), (829/500), (66/5), (129/250)⟩
theorem price174 : Direct box174 := by decide +kernel

def box175 : Box := ⟨(1543/1000), (829/500), (129/10), (513/1000)⟩
theorem price175 : Direct box175 := by decide +kernel

def box176 : Box := ⟨(1543/1000), (829/500), (63/5), (511/1000)⟩
theorem price176 : Direct box176 := by decide +kernel

def box177 : Box := ⟨(1543/1000), (829/500), (61/5), (103/200)⟩
theorem price177 : Direct box177 := by decide +kernel

def box178 : Box := ⟨(829/500), (443/250), (121/10), (301/500)⟩
theorem price178 : Direct box178 := by decide +kernel

def box179 : Box := ⟨(829/500), (443/250), (62/5), (111/200)⟩
theorem price179 : Direct box179 := by decide +kernel

def box180 : Box := ⟨(829/500), (443/250), 12, (14/25)⟩
theorem price180 : Direct box180 := by decide +kernel

def box181 : Box := ⟨(1543/1000), (443/250), (113/10), (161/250)⟩

def box182 : Box := ⟨(1543/1000), (829/500), (59/5), (521/1000)⟩
theorem price182 : Direct box182 := by decide +kernel

def box183 : Box := ⟨(829/500), (443/250), (117/10), (11/20)⟩
theorem price183 : Direct box183 := by decide +kernel

def box184 : Box := ⟨(1543/1000), (443/250), (25/2), (21/40)⟩

def box185 : Box := ⟨(1543/1000), (829/500), (23/2), (523/1000)⟩
theorem price185 : Direct box185 := by decide +kernel

def box186 : Box := ⟨(829/500), (443/250), (113/10), (11/20)⟩
theorem price186 : Direct box186 := by decide +kernel

def box187 : Box := ⟨(1543/1000), (443/250), (121/10), (531/1000)⟩

def box188 : Box := ⟨(1543/1000), (829/500), (59/5), (1/2)⟩
theorem price188 : Direct box188 := by decide +kernel

def box189 : Box := ⟨(1543/1000), (829/500), (58/5), (63/125)⟩
theorem price189 : Direct box189 := by decide +kernel

def box190 : Box := ⟨(829/500), (443/250), 11, (11/20)⟩
theorem price190 : Direct box190 := by decide +kernel

def box191 : Box := ⟨(1543/1000), (443/250), (117/10), (539/1000)⟩

def box192 : Box := ⟨(1543/1000), (829/500), (57/5), (127/250)⟩
theorem price192 : Direct box192 := by decide +kernel

def box193 : Box := ⟨(1543/1000), (829/500), (56/5), (64/125)⟩
theorem price193 : Direct box193 := by decide +kernel

def box194 : Box := ⟨(829/500), (443/250), (53/5), (11/20)⟩
theorem price194 : Direct box194 := by decide +kernel

def box195 : Box := ⟨(1543/1000), (443/250), (113/10), (547/1000)⟩

def box196 : Box := ⟨(1543/1000), (443/250), (99/10), (663/1000)⟩

def box197 : Box := ⟨(443/250), (943/500), (129/10), (601/1000)⟩
theorem price197 : Direct box197 := by decide +kernel

def box198 : Box := ⟨(443/250), (943/500), (63/5), (597/1000)⟩
theorem price198 : Direct box198 := by decide +kernel

def box199 : Box := ⟨(443/250), (943/500), (61/5), (601/1000)⟩
theorem price199 : Direct box199 := by decide +kernel

def box200 : Box := ⟨(443/250), (943/500), (119/10), (601/1000)⟩
theorem price200 : Direct box200 := by decide +kernel

end Borcea.ScaledDrift.Interior300
