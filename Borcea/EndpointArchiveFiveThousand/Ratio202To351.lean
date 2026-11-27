import Borcea.EndpointArchiveCutTree

namespace Borcea.ArchiveSymbol.FiveThousand.Ratio202To351

open ExteriorArchiveBoxes

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def budget (b : Box) : ℚ := 15/(b.kl/(10^10:ℚ))

private def leaf0box : Box := ⟨2020000000000,2765000000000,0,175500000⟩
private theorem leaf0p0 : Passes (boxWindow leaf0box 6 (budget leaf0box)) (1/1000) 0 32 :=
  passes_of_list (by decide +kernel)
private theorem leaf0p32 : Passes (boxWindow leaf0box 6 (budget leaf0box)) (1/1000) 32 64 :=
  passes_of_list (by decide +kernel)
private theorem leaf0p64 : Passes (boxWindow leaf0box 6 (budget leaf0box)) (1/1000) 64 96 :=
  passes_of_list (by decide +kernel)
private theorem leaf0p96 : Passes (boxWindow leaf0box 6 (budget leaf0box)) (1/1000) 96 128 :=
  passes_of_list (by decide +kernel)
private theorem leaf0p128 : Passes (boxWindow leaf0box 6 (budget leaf0box)) (1/1000) 128 160 :=
  passes_of_list (by decide +kernel)
private theorem leaf0p160 : Passes (boxWindow leaf0box 6 (budget leaf0box)) (1/1000) 160 192 :=
  passes_of_list (by decide +kernel)
private theorem leaf0p192 : Passes (boxWindow leaf0box 6 (budget leaf0box)) (1/1000) 192 224 :=
  passes_of_list (by decide +kernel)
private theorem leaf0p224 : Passes (boxWindow leaf0box 6 (budget leaf0box)) (1/1000) 224 256 :=
  passes_of_list (by decide +kernel)
private theorem leaf0p256 : Passes (boxWindow leaf0box 6 (budget leaf0box)) (1/1000) 256 285 :=
  passes_of_list (by decide +kernel)
private theorem leaf0 : LeafOK (boxWindow leaf0box 6 (budget leaf0box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=285) (by decide +kernel) (Passes.prefix (Passes.join (Passes.join (Passes.join (Passes.join leaf0p0 leaf0p32) leaf0p64) (Passes.join leaf0p96 leaf0p128)) (Passes.join (Passes.join leaf0p160 leaf0p192) (Passes.join leaf0p224 leaf0p256))))

private def leaf1box : Box := ⟨2020000000000,2392500000000,175500000,351000000⟩
private theorem leaf1p0 : Passes (boxWindow leaf1box 11 (budget leaf1box)) (1/1000) 0 32 :=
  passes_of_list (by decide +kernel)
private theorem leaf1p32 : Passes (boxWindow leaf1box 11 (budget leaf1box)) (1/1000) 32 64 :=
  passes_of_list (by decide +kernel)
private theorem leaf1p64 : Passes (boxWindow leaf1box 11 (budget leaf1box)) (1/1000) 64 96 :=
  passes_of_list (by decide +kernel)
private theorem leaf1p96 : Passes (boxWindow leaf1box 11 (budget leaf1box)) (1/1000) 96 128 :=
  passes_of_list (by decide +kernel)
private theorem leaf1p128 : Passes (boxWindow leaf1box 11 (budget leaf1box)) (1/1000) 128 160 :=
  passes_of_list (by decide +kernel)
private theorem leaf1p160 : Passes (boxWindow leaf1box 11 (budget leaf1box)) (1/1000) 160 192 :=
  passes_of_list (by decide +kernel)
private theorem leaf1p192 : Passes (boxWindow leaf1box 11 (budget leaf1box)) (1/1000) 192 224 :=
  passes_of_list (by decide +kernel)
private theorem leaf1p224 : Passes (boxWindow leaf1box 11 (budget leaf1box)) (1/1000) 224 244 :=
  passes_of_list (by decide +kernel)
private theorem leaf1 : LeafOK (boxWindow leaf1box 11 (budget leaf1box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=244) (by decide +kernel) (Passes.prefix (Passes.join (Passes.join (Passes.join leaf1p0 leaf1p32) (Passes.join leaf1p64 leaf1p96)) (Passes.join (Passes.join leaf1p128 leaf1p160) (Passes.join leaf1p192 leaf1p224))))

private def leaf2box : Box := ⟨2392500000000,2765000000000,175500000,351000000⟩
private theorem leaf2p0 : Passes (boxWindow leaf2box 12 (budget leaf2box)) (1/1000) 0 32 :=
  passes_of_list (by decide +kernel)
private theorem leaf2p32 : Passes (boxWindow leaf2box 12 (budget leaf2box)) (1/1000) 32 64 :=
  passes_of_list (by decide +kernel)
private theorem leaf2p64 : Passes (boxWindow leaf2box 12 (budget leaf2box)) (1/1000) 64 96 :=
  passes_of_list (by decide +kernel)
private theorem leaf2p96 : Passes (boxWindow leaf2box 12 (budget leaf2box)) (1/1000) 96 128 :=
  passes_of_list (by decide +kernel)
private theorem leaf2p128 : Passes (boxWindow leaf2box 12 (budget leaf2box)) (1/1000) 128 160 :=
  passes_of_list (by decide +kernel)
private theorem leaf2p160 : Passes (boxWindow leaf2box 12 (budget leaf2box)) (1/1000) 160 192 :=
  passes_of_list (by decide +kernel)
private theorem leaf2p192 : Passes (boxWindow leaf2box 12 (budget leaf2box)) (1/1000) 192 224 :=
  passes_of_list (by decide +kernel)
private theorem leaf2p224 : Passes (boxWindow leaf2box 12 (budget leaf2box)) (1/1000) 224 256 :=
  passes_of_list (by decide +kernel)
private theorem leaf2p256 : Passes (boxWindow leaf2box 12 (budget leaf2box)) (1/1000) 256 279 :=
  passes_of_list (by decide +kernel)
private theorem leaf2 : LeafOK (boxWindow leaf2box 12 (budget leaf2box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=279) (by decide +kernel) (Passes.prefix (Passes.join (Passes.join (Passes.join (Passes.join leaf2p0 leaf2p32) leaf2p64) (Passes.join leaf2p96 leaf2p128)) (Passes.join (Passes.join leaf2p160 leaf2p192) (Passes.join leaf2p224 leaf2p256))))

private def leaf3box : Box := ⟨2765000000000,3510000000000,0,175500000⟩
private theorem leaf3p0 : Passes (boxWindow leaf3box 6 (budget leaf3box)) (1/1000) 0 32 :=
  passes_of_list (by decide +kernel)
private theorem leaf3p32 : Passes (boxWindow leaf3box 6 (budget leaf3box)) (1/1000) 32 64 :=
  passes_of_list (by decide +kernel)
private theorem leaf3p64 : Passes (boxWindow leaf3box 6 (budget leaf3box)) (1/1000) 64 96 :=
  passes_of_list (by decide +kernel)
private theorem leaf3p96 : Passes (boxWindow leaf3box 6 (budget leaf3box)) (1/1000) 96 128 :=
  passes_of_list (by decide +kernel)
private theorem leaf3p128 : Passes (boxWindow leaf3box 6 (budget leaf3box)) (1/1000) 128 160 :=
  passes_of_list (by decide +kernel)
private theorem leaf3p160 : Passes (boxWindow leaf3box 6 (budget leaf3box)) (1/1000) 160 192 :=
  passes_of_list (by decide +kernel)
private theorem leaf3p192 : Passes (boxWindow leaf3box 6 (budget leaf3box)) (1/1000) 192 224 :=
  passes_of_list (by decide +kernel)
private theorem leaf3p224 : Passes (boxWindow leaf3box 6 (budget leaf3box)) (1/1000) 224 256 :=
  passes_of_list (by decide +kernel)
private theorem leaf3p256 : Passes (boxWindow leaf3box 6 (budget leaf3box)) (1/1000) 256 288 :=
  passes_of_list (by decide +kernel)
private theorem leaf3p288 : Passes (boxWindow leaf3box 6 (budget leaf3box)) (1/1000) 288 320 :=
  passes_of_list (by decide +kernel)
private theorem leaf3p320 : Passes (boxWindow leaf3box 6 (budget leaf3box)) (1/1000) 320 352 :=
  passes_of_list (by decide +kernel)
private theorem leaf3p352 : Passes (boxWindow leaf3box 6 (budget leaf3box)) (1/1000) 352 359 :=
  passes_of_list (by decide +kernel)
private theorem leaf3 : LeafOK (boxWindow leaf3box 6 (budget leaf3box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=359) (by decide +kernel) (Passes.prefix (Passes.join (Passes.join (Passes.join (Passes.join leaf3p0 leaf3p32) leaf3p64) (Passes.join (Passes.join leaf3p96 leaf3p128) leaf3p160)) (Passes.join (Passes.join (Passes.join leaf3p192 leaf3p224) leaf3p256) (Passes.join (Passes.join leaf3p288 leaf3p320) leaf3p352))))

private def leaf4box : Box := ⟨2765000000000,3137500000000,175500000,351000000⟩
private theorem leaf4p0 : Passes (boxWindow leaf4box 11 (budget leaf4box)) (1/1000) 0 32 :=
  passes_of_list (by decide +kernel)
private theorem leaf4p32 : Passes (boxWindow leaf4box 11 (budget leaf4box)) (1/1000) 32 64 :=
  passes_of_list (by decide +kernel)
private theorem leaf4p64 : Passes (boxWindow leaf4box 11 (budget leaf4box)) (1/1000) 64 96 :=
  passes_of_list (by decide +kernel)
private theorem leaf4p96 : Passes (boxWindow leaf4box 11 (budget leaf4box)) (1/1000) 96 128 :=
  passes_of_list (by decide +kernel)
private theorem leaf4p128 : Passes (boxWindow leaf4box 11 (budget leaf4box)) (1/1000) 128 160 :=
  passes_of_list (by decide +kernel)
private theorem leaf4p160 : Passes (boxWindow leaf4box 11 (budget leaf4box)) (1/1000) 160 192 :=
  passes_of_list (by decide +kernel)
private theorem leaf4p192 : Passes (boxWindow leaf4box 11 (budget leaf4box)) (1/1000) 192 224 :=
  passes_of_list (by decide +kernel)
private theorem leaf4p224 : Passes (boxWindow leaf4box 11 (budget leaf4box)) (1/1000) 224 256 :=
  passes_of_list (by decide +kernel)
private theorem leaf4p256 : Passes (boxWindow leaf4box 11 (budget leaf4box)) (1/1000) 256 288 :=
  passes_of_list (by decide +kernel)
private theorem leaf4p288 : Passes (boxWindow leaf4box 11 (budget leaf4box)) (1/1000) 288 317 :=
  passes_of_list (by decide +kernel)
private theorem leaf4 : LeafOK (boxWindow leaf4box 11 (budget leaf4box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=317) (by decide +kernel) (Passes.prefix (Passes.join (Passes.join (Passes.join (Passes.join leaf4p0 leaf4p32) leaf4p64) (Passes.join leaf4p96 leaf4p128)) (Passes.join (Passes.join (Passes.join leaf4p160 leaf4p192) leaf4p224) (Passes.join leaf4p256 leaf4p288))))

private def leaf5box : Box := ⟨3137500000000,3510000000000,175500000,351000000⟩
private theorem leaf5p0 : Passes (boxWindow leaf5box 10 (budget leaf5box)) (1/1000) 0 32 :=
  passes_of_list (by decide +kernel)
private theorem leaf5p32 : Passes (boxWindow leaf5box 10 (budget leaf5box)) (1/1000) 32 64 :=
  passes_of_list (by decide +kernel)
private theorem leaf5p64 : Passes (boxWindow leaf5box 10 (budget leaf5box)) (1/1000) 64 96 :=
  passes_of_list (by decide +kernel)
private theorem leaf5p96 : Passes (boxWindow leaf5box 10 (budget leaf5box)) (1/1000) 96 128 :=
  passes_of_list (by decide +kernel)
private theorem leaf5p128 : Passes (boxWindow leaf5box 10 (budget leaf5box)) (1/1000) 128 160 :=
  passes_of_list (by decide +kernel)
private theorem leaf5p160 : Passes (boxWindow leaf5box 10 (budget leaf5box)) (1/1000) 160 192 :=
  passes_of_list (by decide +kernel)
private theorem leaf5p192 : Passes (boxWindow leaf5box 10 (budget leaf5box)) (1/1000) 192 224 :=
  passes_of_list (by decide +kernel)
private theorem leaf5p224 : Passes (boxWindow leaf5box 10 (budget leaf5box)) (1/1000) 224 256 :=
  passes_of_list (by decide +kernel)
private theorem leaf5p256 : Passes (boxWindow leaf5box 10 (budget leaf5box)) (1/1000) 256 288 :=
  passes_of_list (by decide +kernel)
private theorem leaf5p288 : Passes (boxWindow leaf5box 10 (budget leaf5box)) (1/1000) 288 320 :=
  passes_of_list (by decide +kernel)
private theorem leaf5p320 : Passes (boxWindow leaf5box 10 (budget leaf5box)) (1/1000) 320 352 :=
  passes_of_list (by decide +kernel)
private theorem leaf5p352 : Passes (boxWindow leaf5box 10 (budget leaf5box)) (1/1000) 352 354 :=
  passes_of_list (by decide +kernel)
private theorem leaf5 : LeafOK (boxWindow leaf5box 10 (budget leaf5box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=354) (by decide +kernel) (Passes.prefix (Passes.join (Passes.join (Passes.join (Passes.join leaf5p0 leaf5p32) leaf5p64) (Passes.join (Passes.join leaf5p96 leaf5p128) leaf5p160)) (Passes.join (Passes.join (Passes.join leaf5p192 leaf5p224) leaf5p256) (Passes.join (Passes.join leaf5p288 leaf5p320) leaf5p352))))

private def leaf6box : Box := ⟨2020000000000,2066562500000,351000000,702000000⟩
private theorem leaf6p0 : Passes (boxWindow leaf6box 24 (budget leaf6box)) (1/1000) 0 32 :=
  passes_of_list (by decide +kernel)
private theorem leaf6p32 : Passes (boxWindow leaf6box 24 (budget leaf6box)) (1/1000) 32 64 :=
  passes_of_list (by decide +kernel)
private theorem leaf6p64 : Passes (boxWindow leaf6box 24 (budget leaf6box)) (1/1000) 64 96 :=
  passes_of_list (by decide +kernel)
private theorem leaf6p96 : Passes (boxWindow leaf6box 24 (budget leaf6box)) (1/1000) 96 128 :=
  passes_of_list (by decide +kernel)
private theorem leaf6p128 : Passes (boxWindow leaf6box 24 (budget leaf6box)) (1/1000) 128 160 :=
  passes_of_list (by decide +kernel)
private theorem leaf6p160 : Passes (boxWindow leaf6box 24 (budget leaf6box)) (1/1000) 160 192 :=
  passes_of_list (by decide +kernel)
private theorem leaf6p192 : Passes (boxWindow leaf6box 24 (budget leaf6box)) (1/1000) 192 206 :=
  passes_of_list (by decide +kernel)
private theorem leaf6 : LeafOK (boxWindow leaf6box 24 (budget leaf6box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=206) (by decide +kernel) (Passes.prefix (Passes.join (Passes.join (Passes.join leaf6p0 leaf6p32) (Passes.join leaf6p64 leaf6p96)) (Passes.join (Passes.join leaf6p128 leaf6p160) leaf6p192)))

private def leaf7box : Box := ⟨2066562500000,2113125000000,351000000,702000000⟩
private theorem leaf7p0 : Passes (boxWindow leaf7box 24 (budget leaf7box)) (1/1000) 0 32 :=
  passes_of_list (by decide +kernel)
private theorem leaf7p32 : Passes (boxWindow leaf7box 24 (budget leaf7box)) (1/1000) 32 64 :=
  passes_of_list (by decide +kernel)
private theorem leaf7p64 : Passes (boxWindow leaf7box 24 (budget leaf7box)) (1/1000) 64 96 :=
  passes_of_list (by decide +kernel)
private theorem leaf7p96 : Passes (boxWindow leaf7box 24 (budget leaf7box)) (1/1000) 96 128 :=
  passes_of_list (by decide +kernel)
private theorem leaf7p128 : Passes (boxWindow leaf7box 24 (budget leaf7box)) (1/1000) 128 160 :=
  passes_of_list (by decide +kernel)
private theorem leaf7p160 : Passes (boxWindow leaf7box 24 (budget leaf7box)) (1/1000) 160 192 :=
  passes_of_list (by decide +kernel)
private theorem leaf7p192 : Passes (boxWindow leaf7box 24 (budget leaf7box)) (1/1000) 192 211 :=
  passes_of_list (by decide +kernel)
private theorem leaf7 : LeafOK (boxWindow leaf7box 24 (budget leaf7box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=211) (by decide +kernel) (Passes.prefix (Passes.join (Passes.join (Passes.join leaf7p0 leaf7p32) (Passes.join leaf7p64 leaf7p96)) (Passes.join (Passes.join leaf7p128 leaf7p160) leaf7p192)))

private def leaf8box : Box := ⟨2113125000000,2206250000000,351000000,526500000⟩
private theorem leaf8p0 : Passes (boxWindow leaf8box 15 (budget leaf8box)) (1/1000) 0 32 :=
  passes_of_list (by decide +kernel)
private theorem leaf8p32 : Passes (boxWindow leaf8box 15 (budget leaf8box)) (1/1000) 32 64 :=
  passes_of_list (by decide +kernel)
private theorem leaf8p64 : Passes (boxWindow leaf8box 15 (budget leaf8box)) (1/1000) 64 96 :=
  passes_of_list (by decide +kernel)
private theorem leaf8p96 : Passes (boxWindow leaf8box 15 (budget leaf8box)) (1/1000) 96 128 :=
  passes_of_list (by decide +kernel)
private theorem leaf8p128 : Passes (boxWindow leaf8box 15 (budget leaf8box)) (1/1000) 128 160 :=
  passes_of_list (by decide +kernel)
private theorem leaf8p160 : Passes (boxWindow leaf8box 15 (budget leaf8box)) (1/1000) 160 192 :=
  passes_of_list (by decide +kernel)
private theorem leaf8p192 : Passes (boxWindow leaf8box 15 (budget leaf8box)) (1/1000) 192 222 :=
  passes_of_list (by decide +kernel)
private theorem leaf8 : LeafOK (boxWindow leaf8box 15 (budget leaf8box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=222) (by decide +kernel) (Passes.prefix (Passes.join (Passes.join (Passes.join leaf8p0 leaf8p32) (Passes.join leaf8p64 leaf8p96)) (Passes.join (Passes.join leaf8p128 leaf8p160) leaf8p192)))

private def leaf9box : Box := ⟨2113125000000,2206250000000,526500000,702000000⟩
private theorem leaf9p0 : Passes (boxWindow leaf9box 22 (budget leaf9box)) (1/1000) 0 32 :=
  passes_of_list (by decide +kernel)
private theorem leaf9p32 : Passes (boxWindow leaf9box 22 (budget leaf9box)) (1/1000) 32 64 :=
  passes_of_list (by decide +kernel)
private theorem leaf9p64 : Passes (boxWindow leaf9box 22 (budget leaf9box)) (1/1000) 64 96 :=
  passes_of_list (by decide +kernel)
private theorem leaf9p96 : Passes (boxWindow leaf9box 22 (budget leaf9box)) (1/1000) 96 128 :=
  passes_of_list (by decide +kernel)
private theorem leaf9p128 : Passes (boxWindow leaf9box 22 (budget leaf9box)) (1/1000) 128 160 :=
  passes_of_list (by decide +kernel)
private theorem leaf9p160 : Passes (boxWindow leaf9box 22 (budget leaf9box)) (1/1000) 160 192 :=
  passes_of_list (by decide +kernel)
private theorem leaf9p192 : Passes (boxWindow leaf9box 22 (budget leaf9box)) (1/1000) 192 217 :=
  passes_of_list (by decide +kernel)
private theorem leaf9 : LeafOK (boxWindow leaf9box 22 (budget leaf9box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=217) (by decide +kernel) (Passes.prefix (Passes.join (Passes.join (Passes.join leaf9p0 leaf9p32) (Passes.join leaf9p64 leaf9p96)) (Passes.join (Passes.join leaf9p128 leaf9p160) leaf9p192)))

private def leaf10box : Box := ⟨2206250000000,2392500000000,351000000,526500000⟩
private theorem leaf10p0 : Passes (boxWindow leaf10box 16 (budget leaf10box)) (1/1000) 0 32 :=
  passes_of_list (by decide +kernel)
private theorem leaf10p32 : Passes (boxWindow leaf10box 16 (budget leaf10box)) (1/1000) 32 64 :=
  passes_of_list (by decide +kernel)
private theorem leaf10p64 : Passes (boxWindow leaf10box 16 (budget leaf10box)) (1/1000) 64 96 :=
  passes_of_list (by decide +kernel)
private theorem leaf10p96 : Passes (boxWindow leaf10box 16 (budget leaf10box)) (1/1000) 96 128 :=
  passes_of_list (by decide +kernel)
private theorem leaf10p128 : Passes (boxWindow leaf10box 16 (budget leaf10box)) (1/1000) 128 160 :=
  passes_of_list (by decide +kernel)
private theorem leaf10p160 : Passes (boxWindow leaf10box 16 (budget leaf10box)) (1/1000) 160 192 :=
  passes_of_list (by decide +kernel)
private theorem leaf10p192 : Passes (boxWindow leaf10box 16 (budget leaf10box)) (1/1000) 192 224 :=
  passes_of_list (by decide +kernel)
private theorem leaf10p224 : Passes (boxWindow leaf10box 16 (budget leaf10box)) (1/1000) 224 239 :=
  passes_of_list (by decide +kernel)
private theorem leaf10 : LeafOK (boxWindow leaf10box 16 (budget leaf10box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=239) (by decide +kernel) (Passes.prefix (Passes.join (Passes.join (Passes.join leaf10p0 leaf10p32) (Passes.join leaf10p64 leaf10p96)) (Passes.join (Passes.join leaf10p128 leaf10p160) (Passes.join leaf10p192 leaf10p224))))

private def leaf11box : Box := ⟨2206250000000,2299375000000,526500000,702000000⟩
private theorem leaf11p0 : Passes (boxWindow leaf11box 21 (budget leaf11box)) (1/1000) 0 32 :=
  passes_of_list (by decide +kernel)
private theorem leaf11p32 : Passes (boxWindow leaf11box 21 (budget leaf11box)) (1/1000) 32 64 :=
  passes_of_list (by decide +kernel)
private theorem leaf11p64 : Passes (boxWindow leaf11box 21 (budget leaf11box)) (1/1000) 64 96 :=
  passes_of_list (by decide +kernel)
private theorem leaf11p96 : Passes (boxWindow leaf11box 21 (budget leaf11box)) (1/1000) 96 128 :=
  passes_of_list (by decide +kernel)
private theorem leaf11p128 : Passes (boxWindow leaf11box 21 (budget leaf11box)) (1/1000) 128 160 :=
  passes_of_list (by decide +kernel)
private theorem leaf11p160 : Passes (boxWindow leaf11box 21 (budget leaf11box)) (1/1000) 160 192 :=
  passes_of_list (by decide +kernel)
private theorem leaf11p192 : Passes (boxWindow leaf11box 21 (budget leaf11box)) (1/1000) 192 224 :=
  passes_of_list (by decide +kernel)
private theorem leaf11p224 : Passes (boxWindow leaf11box 21 (budget leaf11box)) (1/1000) 224 226 :=
  passes_of_list (by decide +kernel)
private theorem leaf11 : LeafOK (boxWindow leaf11box 21 (budget leaf11box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=226) (by decide +kernel) (Passes.prefix (Passes.join (Passes.join (Passes.join leaf11p0 leaf11p32) (Passes.join leaf11p64 leaf11p96)) (Passes.join (Passes.join leaf11p128 leaf11p160) (Passes.join leaf11p192 leaf11p224))))

private def leaf12box : Box := ⟨2299375000000,2392500000000,526500000,702000000⟩
private theorem leaf12p0 : Passes (boxWindow leaf12box 21 (budget leaf12box)) (1/1000) 0 32 :=
  passes_of_list (by decide +kernel)
private theorem leaf12p32 : Passes (boxWindow leaf12box 21 (budget leaf12box)) (1/1000) 32 64 :=
  passes_of_list (by decide +kernel)
private theorem leaf12p64 : Passes (boxWindow leaf12box 21 (budget leaf12box)) (1/1000) 64 96 :=
  passes_of_list (by decide +kernel)
private theorem leaf12p96 : Passes (boxWindow leaf12box 21 (budget leaf12box)) (1/1000) 96 128 :=
  passes_of_list (by decide +kernel)
private theorem leaf12p128 : Passes (boxWindow leaf12box 21 (budget leaf12box)) (1/1000) 128 160 :=
  passes_of_list (by decide +kernel)
private theorem leaf12p160 : Passes (boxWindow leaf12box 21 (budget leaf12box)) (1/1000) 160 192 :=
  passes_of_list (by decide +kernel)
private theorem leaf12p192 : Passes (boxWindow leaf12box 21 (budget leaf12box)) (1/1000) 192 224 :=
  passes_of_list (by decide +kernel)
private theorem leaf12p224 : Passes (boxWindow leaf12box 21 (budget leaf12box)) (1/1000) 224 235 :=
  passes_of_list (by decide +kernel)
private theorem leaf12 : LeafOK (boxWindow leaf12box 21 (budget leaf12box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=235) (by decide +kernel) (Passes.prefix (Passes.join (Passes.join (Passes.join leaf12p0 leaf12p32) (Passes.join leaf12p64 leaf12p96)) (Passes.join (Passes.join leaf12p128 leaf12p160) (Passes.join leaf12p192 leaf12p224))))

private def leaf13box : Box := ⟨2392500000000,2578750000000,351000000,526500000⟩
private theorem leaf13p0 : Passes (boxWindow leaf13box 16 (budget leaf13box)) (1/1000) 0 32 :=
  passes_of_list (by decide +kernel)
private theorem leaf13p32 : Passes (boxWindow leaf13box 16 (budget leaf13box)) (1/1000) 32 64 :=
  passes_of_list (by decide +kernel)
private theorem leaf13p64 : Passes (boxWindow leaf13box 16 (budget leaf13box)) (1/1000) 64 96 :=
  passes_of_list (by decide +kernel)
private theorem leaf13p96 : Passes (boxWindow leaf13box 16 (budget leaf13box)) (1/1000) 96 128 :=
  passes_of_list (by decide +kernel)
private theorem leaf13p128 : Passes (boxWindow leaf13box 16 (budget leaf13box)) (1/1000) 128 160 :=
  passes_of_list (by decide +kernel)
private theorem leaf13p160 : Passes (boxWindow leaf13box 16 (budget leaf13box)) (1/1000) 160 192 :=
  passes_of_list (by decide +kernel)
private theorem leaf13p192 : Passes (boxWindow leaf13box 16 (budget leaf13box)) (1/1000) 192 224 :=
  passes_of_list (by decide +kernel)
private theorem leaf13p224 : Passes (boxWindow leaf13box 16 (budget leaf13box)) (1/1000) 224 256 :=
  passes_of_list (by decide +kernel)
private theorem leaf13p256 : Passes (boxWindow leaf13box 16 (budget leaf13box)) (1/1000) 256 257 :=
  passes_of_list (by decide +kernel)
private theorem leaf13 : LeafOK (boxWindow leaf13box 16 (budget leaf13box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=257) (by decide +kernel) (Passes.prefix (Passes.join (Passes.join (Passes.join (Passes.join leaf13p0 leaf13p32) leaf13p64) (Passes.join leaf13p96 leaf13p128)) (Passes.join (Passes.join leaf13p160 leaf13p192) (Passes.join leaf13p224 leaf13p256))))

private def leaf14box : Box := ⟨2578750000000,2765000000000,351000000,526500000⟩
private theorem leaf14p0 : Passes (boxWindow leaf14box 16 (budget leaf14box)) (1/1000) 0 32 :=
  passes_of_list (by decide +kernel)
private theorem leaf14p32 : Passes (boxWindow leaf14box 16 (budget leaf14box)) (1/1000) 32 64 :=
  passes_of_list (by decide +kernel)
private theorem leaf14p64 : Passes (boxWindow leaf14box 16 (budget leaf14box)) (1/1000) 64 96 :=
  passes_of_list (by decide +kernel)
private theorem leaf14p96 : Passes (boxWindow leaf14box 16 (budget leaf14box)) (1/1000) 96 128 :=
  passes_of_list (by decide +kernel)
private theorem leaf14p128 : Passes (boxWindow leaf14box 16 (budget leaf14box)) (1/1000) 128 160 :=
  passes_of_list (by decide +kernel)
private theorem leaf14p160 : Passes (boxWindow leaf14box 16 (budget leaf14box)) (1/1000) 160 192 :=
  passes_of_list (by decide +kernel)
private theorem leaf14p192 : Passes (boxWindow leaf14box 16 (budget leaf14box)) (1/1000) 192 224 :=
  passes_of_list (by decide +kernel)
private theorem leaf14p224 : Passes (boxWindow leaf14box 16 (budget leaf14box)) (1/1000) 224 256 :=
  passes_of_list (by decide +kernel)
private theorem leaf14p256 : Passes (boxWindow leaf14box 16 (budget leaf14box)) (1/1000) 256 275 :=
  passes_of_list (by decide +kernel)
private theorem leaf14 : LeafOK (boxWindow leaf14box 16 (budget leaf14box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=275) (by decide +kernel) (Passes.prefix (Passes.join (Passes.join (Passes.join (Passes.join leaf14p0 leaf14p32) leaf14p64) (Passes.join leaf14p96 leaf14p128)) (Passes.join (Passes.join leaf14p160 leaf14p192) (Passes.join leaf14p224 leaf14p256))))

private def leaf15box : Box := ⟨2392500000000,2485625000000,526500000,702000000⟩
private theorem leaf15p0 : Passes (boxWindow leaf15box 19 (budget leaf15box)) (1/1000) 0 32 :=
  passes_of_list (by decide +kernel)
private theorem leaf15p32 : Passes (boxWindow leaf15box 19 (budget leaf15box)) (1/1000) 32 64 :=
  passes_of_list (by decide +kernel)
private theorem leaf15p64 : Passes (boxWindow leaf15box 19 (budget leaf15box)) (1/1000) 64 96 :=
  passes_of_list (by decide +kernel)
private theorem leaf15p96 : Passes (boxWindow leaf15box 19 (budget leaf15box)) (1/1000) 96 128 :=
  passes_of_list (by decide +kernel)
private theorem leaf15p128 : Passes (boxWindow leaf15box 19 (budget leaf15box)) (1/1000) 128 160 :=
  passes_of_list (by decide +kernel)
private theorem leaf15p160 : Passes (boxWindow leaf15box 19 (budget leaf15box)) (1/1000) 160 192 :=
  passes_of_list (by decide +kernel)
private theorem leaf15p192 : Passes (boxWindow leaf15box 19 (budget leaf15box)) (1/1000) 192 224 :=
  passes_of_list (by decide +kernel)
private theorem leaf15p224 : Passes (boxWindow leaf15box 19 (budget leaf15box)) (1/1000) 224 245 :=
  passes_of_list (by decide +kernel)
private theorem leaf15 : LeafOK (boxWindow leaf15box 19 (budget leaf15box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=245) (by decide +kernel) (Passes.prefix (Passes.join (Passes.join (Passes.join leaf15p0 leaf15p32) (Passes.join leaf15p64 leaf15p96)) (Passes.join (Passes.join leaf15p128 leaf15p160) (Passes.join leaf15p192 leaf15p224))))

private def leaf16box : Box := ⟨2485625000000,2578750000000,526500000,702000000⟩
private theorem leaf16p0 : Passes (boxWindow leaf16box 20 (budget leaf16box)) (1/1000) 0 32 :=
  passes_of_list (by decide +kernel)
private theorem leaf16p32 : Passes (boxWindow leaf16box 20 (budget leaf16box)) (1/1000) 32 64 :=
  passes_of_list (by decide +kernel)
private theorem leaf16p64 : Passes (boxWindow leaf16box 20 (budget leaf16box)) (1/1000) 64 96 :=
  passes_of_list (by decide +kernel)
private theorem leaf16p96 : Passes (boxWindow leaf16box 20 (budget leaf16box)) (1/1000) 96 128 :=
  passes_of_list (by decide +kernel)
private theorem leaf16p128 : Passes (boxWindow leaf16box 20 (budget leaf16box)) (1/1000) 128 160 :=
  passes_of_list (by decide +kernel)
private theorem leaf16p160 : Passes (boxWindow leaf16box 20 (budget leaf16box)) (1/1000) 160 192 :=
  passes_of_list (by decide +kernel)
private theorem leaf16p192 : Passes (boxWindow leaf16box 20 (budget leaf16box)) (1/1000) 192 224 :=
  passes_of_list (by decide +kernel)
private theorem leaf16p224 : Passes (boxWindow leaf16box 20 (budget leaf16box)) (1/1000) 224 253 :=
  passes_of_list (by decide +kernel)
private theorem leaf16 : LeafOK (boxWindow leaf16box 20 (budget leaf16box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=253) (by decide +kernel) (Passes.prefix (Passes.join (Passes.join (Passes.join leaf16p0 leaf16p32) (Passes.join leaf16p64 leaf16p96)) (Passes.join (Passes.join leaf16p128 leaf16p160) (Passes.join leaf16p192 leaf16p224))))

private def leaf17box : Box := ⟨2578750000000,2765000000000,526500000,702000000⟩
private theorem leaf17p0 : Passes (boxWindow leaf17box 22 (budget leaf17box)) (1/1000) 0 32 :=
  passes_of_list (by decide +kernel)
private theorem leaf17p32 : Passes (boxWindow leaf17box 22 (budget leaf17box)) (1/1000) 32 64 :=
  passes_of_list (by decide +kernel)
private theorem leaf17p64 : Passes (boxWindow leaf17box 22 (budget leaf17box)) (1/1000) 64 96 :=
  passes_of_list (by decide +kernel)
private theorem leaf17p96 : Passes (boxWindow leaf17box 22 (budget leaf17box)) (1/1000) 96 128 :=
  passes_of_list (by decide +kernel)
private theorem leaf17p128 : Passes (boxWindow leaf17box 22 (budget leaf17box)) (1/1000) 128 160 :=
  passes_of_list (by decide +kernel)
private theorem leaf17p160 : Passes (boxWindow leaf17box 22 (budget leaf17box)) (1/1000) 160 192 :=
  passes_of_list (by decide +kernel)
private theorem leaf17p192 : Passes (boxWindow leaf17box 22 (budget leaf17box)) (1/1000) 192 224 :=
  passes_of_list (by decide +kernel)
private theorem leaf17p224 : Passes (boxWindow leaf17box 22 (budget leaf17box)) (1/1000) 224 256 :=
  passes_of_list (by decide +kernel)
private theorem leaf17p256 : Passes (boxWindow leaf17box 22 (budget leaf17box)) (1/1000) 256 270 :=
  passes_of_list (by decide +kernel)
private theorem leaf17 : LeafOK (boxWindow leaf17box 22 (budget leaf17box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=270) (by decide +kernel) (Passes.prefix (Passes.join (Passes.join (Passes.join (Passes.join leaf17p0 leaf17p32) leaf17p64) (Passes.join leaf17p96 leaf17p128)) (Passes.join (Passes.join leaf17p160 leaf17p192) (Passes.join leaf17p224 leaf17p256))))

private def leaf18box : Box := ⟨2765000000000,2951250000000,351000000,526500000⟩
private theorem leaf18p0 : Passes (boxWindow leaf18box 16 (budget leaf18box)) (1/1000) 0 32 :=
  passes_of_list (by decide +kernel)
private theorem leaf18p32 : Passes (boxWindow leaf18box 16 (budget leaf18box)) (1/1000) 32 64 :=
  passes_of_list (by decide +kernel)
private theorem leaf18p64 : Passes (boxWindow leaf18box 16 (budget leaf18box)) (1/1000) 64 96 :=
  passes_of_list (by decide +kernel)
private theorem leaf18p96 : Passes (boxWindow leaf18box 16 (budget leaf18box)) (1/1000) 96 128 :=
  passes_of_list (by decide +kernel)
private theorem leaf18p128 : Passes (boxWindow leaf18box 16 (budget leaf18box)) (1/1000) 128 160 :=
  passes_of_list (by decide +kernel)
private theorem leaf18p160 : Passes (boxWindow leaf18box 16 (budget leaf18box)) (1/1000) 160 192 :=
  passes_of_list (by decide +kernel)
private theorem leaf18p192 : Passes (boxWindow leaf18box 16 (budget leaf18box)) (1/1000) 192 224 :=
  passes_of_list (by decide +kernel)
private theorem leaf18p224 : Passes (boxWindow leaf18box 16 (budget leaf18box)) (1/1000) 224 256 :=
  passes_of_list (by decide +kernel)
private theorem leaf18p256 : Passes (boxWindow leaf18box 16 (budget leaf18box)) (1/1000) 256 288 :=
  passes_of_list (by decide +kernel)
private theorem leaf18p288 : Passes (boxWindow leaf18box 16 (budget leaf18box)) (1/1000) 288 293 :=
  passes_of_list (by decide +kernel)
private theorem leaf18 : LeafOK (boxWindow leaf18box 16 (budget leaf18box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=293) (by decide +kernel) (Passes.prefix (Passes.join (Passes.join (Passes.join (Passes.join leaf18p0 leaf18p32) leaf18p64) (Passes.join leaf18p96 leaf18p128)) (Passes.join (Passes.join (Passes.join leaf18p160 leaf18p192) leaf18p224) (Passes.join leaf18p256 leaf18p288))))

private def leaf19box : Box := ⟨2951250000000,3137500000000,351000000,526500000⟩
private theorem leaf19p0 : Passes (boxWindow leaf19box 16 (budget leaf19box)) (1/1000) 0 32 :=
  passes_of_list (by decide +kernel)
private theorem leaf19p32 : Passes (boxWindow leaf19box 16 (budget leaf19box)) (1/1000) 32 64 :=
  passes_of_list (by decide +kernel)
private theorem leaf19p64 : Passes (boxWindow leaf19box 16 (budget leaf19box)) (1/1000) 64 96 :=
  passes_of_list (by decide +kernel)
private theorem leaf19p96 : Passes (boxWindow leaf19box 16 (budget leaf19box)) (1/1000) 96 128 :=
  passes_of_list (by decide +kernel)
private theorem leaf19p128 : Passes (boxWindow leaf19box 16 (budget leaf19box)) (1/1000) 128 160 :=
  passes_of_list (by decide +kernel)
private theorem leaf19p160 : Passes (boxWindow leaf19box 16 (budget leaf19box)) (1/1000) 160 192 :=
  passes_of_list (by decide +kernel)
private theorem leaf19p192 : Passes (boxWindow leaf19box 16 (budget leaf19box)) (1/1000) 192 224 :=
  passes_of_list (by decide +kernel)
private theorem leaf19p224 : Passes (boxWindow leaf19box 16 (budget leaf19box)) (1/1000) 224 256 :=
  passes_of_list (by decide +kernel)
private theorem leaf19p256 : Passes (boxWindow leaf19box 16 (budget leaf19box)) (1/1000) 256 288 :=
  passes_of_list (by decide +kernel)
private theorem leaf19p288 : Passes (boxWindow leaf19box 16 (budget leaf19box)) (1/1000) 288 311 :=
  passes_of_list (by decide +kernel)
private theorem leaf19 : LeafOK (boxWindow leaf19box 16 (budget leaf19box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=311) (by decide +kernel) (Passes.prefix (Passes.join (Passes.join (Passes.join (Passes.join leaf19p0 leaf19p32) leaf19p64) (Passes.join leaf19p96 leaf19p128)) (Passes.join (Passes.join (Passes.join leaf19p160 leaf19p192) leaf19p224) (Passes.join leaf19p256 leaf19p288))))

private def leaf20box : Box := ⟨3137500000000,3323750000000,351000000,526500000⟩
private theorem leaf20p0 : Passes (boxWindow leaf20box 15 (budget leaf20box)) (1/1000) 0 32 :=
  passes_of_list (by decide +kernel)
private theorem leaf20p32 : Passes (boxWindow leaf20box 15 (budget leaf20box)) (1/1000) 32 64 :=
  passes_of_list (by decide +kernel)
private theorem leaf20p64 : Passes (boxWindow leaf20box 15 (budget leaf20box)) (1/1000) 64 96 :=
  passes_of_list (by decide +kernel)
private theorem leaf20p96 : Passes (boxWindow leaf20box 15 (budget leaf20box)) (1/1000) 96 128 :=
  passes_of_list (by decide +kernel)
private theorem leaf20p128 : Passes (boxWindow leaf20box 15 (budget leaf20box)) (1/1000) 128 160 :=
  passes_of_list (by decide +kernel)
private theorem leaf20p160 : Passes (boxWindow leaf20box 15 (budget leaf20box)) (1/1000) 160 192 :=
  passes_of_list (by decide +kernel)
private theorem leaf20p192 : Passes (boxWindow leaf20box 15 (budget leaf20box)) (1/1000) 192 224 :=
  passes_of_list (by decide +kernel)
private theorem leaf20p224 : Passes (boxWindow leaf20box 15 (budget leaf20box)) (1/1000) 224 256 :=
  passes_of_list (by decide +kernel)
private theorem leaf20p256 : Passes (boxWindow leaf20box 15 (budget leaf20box)) (1/1000) 256 288 :=
  passes_of_list (by decide +kernel)
private theorem leaf20p288 : Passes (boxWindow leaf20box 15 (budget leaf20box)) (1/1000) 288 320 :=
  passes_of_list (by decide +kernel)
private theorem leaf20p320 : Passes (boxWindow leaf20box 15 (budget leaf20box)) (1/1000) 320 330 :=
  passes_of_list (by decide +kernel)
private theorem leaf20 : LeafOK (boxWindow leaf20box 15 (budget leaf20box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=330) (by decide +kernel) (Passes.prefix (Passes.join (Passes.join (Passes.join (Passes.join leaf20p0 leaf20p32) leaf20p64) (Passes.join (Passes.join leaf20p96 leaf20p128) leaf20p160)) (Passes.join (Passes.join (Passes.join leaf20p192 leaf20p224) leaf20p256) (Passes.join leaf20p288 leaf20p320))))

private def leaf21box : Box := ⟨3323750000000,3510000000000,351000000,526500000⟩
private theorem leaf21p0 : Passes (boxWindow leaf21box 14 (budget leaf21box)) (1/1000) 0 32 :=
  passes_of_list (by decide +kernel)
private theorem leaf21p32 : Passes (boxWindow leaf21box 14 (budget leaf21box)) (1/1000) 32 64 :=
  passes_of_list (by decide +kernel)
private theorem leaf21p64 : Passes (boxWindow leaf21box 14 (budget leaf21box)) (1/1000) 64 96 :=
  passes_of_list (by decide +kernel)
private theorem leaf21p96 : Passes (boxWindow leaf21box 14 (budget leaf21box)) (1/1000) 96 128 :=
  passes_of_list (by decide +kernel)
private theorem leaf21p128 : Passes (boxWindow leaf21box 14 (budget leaf21box)) (1/1000) 128 160 :=
  passes_of_list (by decide +kernel)
private theorem leaf21p160 : Passes (boxWindow leaf21box 14 (budget leaf21box)) (1/1000) 160 192 :=
  passes_of_list (by decide +kernel)
private theorem leaf21p192 : Passes (boxWindow leaf21box 14 (budget leaf21box)) (1/1000) 192 224 :=
  passes_of_list (by decide +kernel)
private theorem leaf21p224 : Passes (boxWindow leaf21box 14 (budget leaf21box)) (1/1000) 224 256 :=
  passes_of_list (by decide +kernel)
private theorem leaf21p256 : Passes (boxWindow leaf21box 14 (budget leaf21box)) (1/1000) 256 288 :=
  passes_of_list (by decide +kernel)
private theorem leaf21p288 : Passes (boxWindow leaf21box 14 (budget leaf21box)) (1/1000) 288 320 :=
  passes_of_list (by decide +kernel)
private theorem leaf21p320 : Passes (boxWindow leaf21box 14 (budget leaf21box)) (1/1000) 320 349 :=
  passes_of_list (by decide +kernel)
private theorem leaf21 : LeafOK (boxWindow leaf21box 14 (budget leaf21box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=349) (by decide +kernel) (Passes.prefix (Passes.join (Passes.join (Passes.join (Passes.join leaf21p0 leaf21p32) leaf21p64) (Passes.join (Passes.join leaf21p96 leaf21p128) leaf21p160)) (Passes.join (Passes.join (Passes.join leaf21p192 leaf21p224) leaf21p256) (Passes.join leaf21p288 leaf21p320))))

private def leaf22box : Box := ⟨2765000000000,2951250000000,526500000,702000000⟩
private theorem leaf22p0 : Passes (boxWindow leaf22box 20 (budget leaf22box)) (1/1000) 0 32 :=
  passes_of_list (by decide +kernel)
private theorem leaf22p32 : Passes (boxWindow leaf22box 20 (budget leaf22box)) (1/1000) 32 64 :=
  passes_of_list (by decide +kernel)
private theorem leaf22p64 : Passes (boxWindow leaf22box 20 (budget leaf22box)) (1/1000) 64 96 :=
  passes_of_list (by decide +kernel)
private theorem leaf22p96 : Passes (boxWindow leaf22box 20 (budget leaf22box)) (1/1000) 96 128 :=
  passes_of_list (by decide +kernel)
private theorem leaf22p128 : Passes (boxWindow leaf22box 20 (budget leaf22box)) (1/1000) 128 160 :=
  passes_of_list (by decide +kernel)
private theorem leaf22p160 : Passes (boxWindow leaf22box 20 (budget leaf22box)) (1/1000) 160 192 :=
  passes_of_list (by decide +kernel)
private theorem leaf22p192 : Passes (boxWindow leaf22box 20 (budget leaf22box)) (1/1000) 192 224 :=
  passes_of_list (by decide +kernel)
private theorem leaf22p224 : Passes (boxWindow leaf22box 20 (budget leaf22box)) (1/1000) 224 256 :=
  passes_of_list (by decide +kernel)
private theorem leaf22p256 : Passes (boxWindow leaf22box 20 (budget leaf22box)) (1/1000) 256 288 :=
  passes_of_list (by decide +kernel)
private theorem leaf22p288 : Passes (boxWindow leaf22box 20 (budget leaf22box)) (1/1000) 288 289 :=
  passes_of_list (by decide +kernel)
private theorem leaf22 : LeafOK (boxWindow leaf22box 20 (budget leaf22box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=289) (by decide +kernel) (Passes.prefix (Passes.join (Passes.join (Passes.join (Passes.join leaf22p0 leaf22p32) leaf22p64) (Passes.join leaf22p96 leaf22p128)) (Passes.join (Passes.join (Passes.join leaf22p160 leaf22p192) leaf22p224) (Passes.join leaf22p256 leaf22p288))))

private def leaf23box : Box := ⟨2951250000000,3137500000000,526500000,702000000⟩
private theorem leaf23p0 : Passes (boxWindow leaf23box 21 (budget leaf23box)) (1/1000) 0 32 :=
  passes_of_list (by decide +kernel)
private theorem leaf23p32 : Passes (boxWindow leaf23box 21 (budget leaf23box)) (1/1000) 32 64 :=
  passes_of_list (by decide +kernel)
private theorem leaf23p64 : Passes (boxWindow leaf23box 21 (budget leaf23box)) (1/1000) 64 96 :=
  passes_of_list (by decide +kernel)
private theorem leaf23p96 : Passes (boxWindow leaf23box 21 (budget leaf23box)) (1/1000) 96 128 :=
  passes_of_list (by decide +kernel)
private theorem leaf23p128 : Passes (boxWindow leaf23box 21 (budget leaf23box)) (1/1000) 128 160 :=
  passes_of_list (by decide +kernel)
private theorem leaf23p160 : Passes (boxWindow leaf23box 21 (budget leaf23box)) (1/1000) 160 192 :=
  passes_of_list (by decide +kernel)
private theorem leaf23p192 : Passes (boxWindow leaf23box 21 (budget leaf23box)) (1/1000) 192 224 :=
  passes_of_list (by decide +kernel)
private theorem leaf23p224 : Passes (boxWindow leaf23box 21 (budget leaf23box)) (1/1000) 224 256 :=
  passes_of_list (by decide +kernel)
private theorem leaf23p256 : Passes (boxWindow leaf23box 21 (budget leaf23box)) (1/1000) 256 288 :=
  passes_of_list (by decide +kernel)
private theorem leaf23p288 : Passes (boxWindow leaf23box 21 (budget leaf23box)) (1/1000) 288 306 :=
  passes_of_list (by decide +kernel)
private theorem leaf23 : LeafOK (boxWindow leaf23box 21 (budget leaf23box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=306) (by decide +kernel) (Passes.prefix (Passes.join (Passes.join (Passes.join (Passes.join leaf23p0 leaf23p32) leaf23p64) (Passes.join leaf23p96 leaf23p128)) (Passes.join (Passes.join (Passes.join leaf23p160 leaf23p192) leaf23p224) (Passes.join leaf23p256 leaf23p288))))

private def leaf24box : Box := ⟨3137500000000,3323750000000,526500000,702000000⟩
private theorem leaf24p0 : Passes (boxWindow leaf24box 19 (budget leaf24box)) (1/1000) 0 32 :=
  passes_of_list (by decide +kernel)
private theorem leaf24p32 : Passes (boxWindow leaf24box 19 (budget leaf24box)) (1/1000) 32 64 :=
  passes_of_list (by decide +kernel)
private theorem leaf24p64 : Passes (boxWindow leaf24box 19 (budget leaf24box)) (1/1000) 64 96 :=
  passes_of_list (by decide +kernel)
private theorem leaf24p96 : Passes (boxWindow leaf24box 19 (budget leaf24box)) (1/1000) 96 128 :=
  passes_of_list (by decide +kernel)
private theorem leaf24p128 : Passes (boxWindow leaf24box 19 (budget leaf24box)) (1/1000) 128 160 :=
  passes_of_list (by decide +kernel)
private theorem leaf24p160 : Passes (boxWindow leaf24box 19 (budget leaf24box)) (1/1000) 160 192 :=
  passes_of_list (by decide +kernel)
private theorem leaf24p192 : Passes (boxWindow leaf24box 19 (budget leaf24box)) (1/1000) 192 224 :=
  passes_of_list (by decide +kernel)
private theorem leaf24p224 : Passes (boxWindow leaf24box 19 (budget leaf24box)) (1/1000) 224 256 :=
  passes_of_list (by decide +kernel)
private theorem leaf24p256 : Passes (boxWindow leaf24box 19 (budget leaf24box)) (1/1000) 256 288 :=
  passes_of_list (by decide +kernel)
private theorem leaf24p288 : Passes (boxWindow leaf24box 19 (budget leaf24box)) (1/1000) 288 320 :=
  passes_of_list (by decide +kernel)
private theorem leaf24p320 : Passes (boxWindow leaf24box 19 (budget leaf24box)) (1/1000) 320 325 :=
  passes_of_list (by decide +kernel)
private theorem leaf24 : LeafOK (boxWindow leaf24box 19 (budget leaf24box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=325) (by decide +kernel) (Passes.prefix (Passes.join (Passes.join (Passes.join (Passes.join leaf24p0 leaf24p32) leaf24p64) (Passes.join (Passes.join leaf24p96 leaf24p128) leaf24p160)) (Passes.join (Passes.join (Passes.join leaf24p192 leaf24p224) leaf24p256) (Passes.join leaf24p288 leaf24p320))))

private def leaf25box : Box := ⟨3323750000000,3510000000000,526500000,702000000⟩
private theorem leaf25p0 : Passes (boxWindow leaf25box 20 (budget leaf25box)) (1/1000) 0 32 :=
  passes_of_list (by decide +kernel)
private theorem leaf25p32 : Passes (boxWindow leaf25box 20 (budget leaf25box)) (1/1000) 32 64 :=
  passes_of_list (by decide +kernel)
private theorem leaf25p64 : Passes (boxWindow leaf25box 20 (budget leaf25box)) (1/1000) 64 96 :=
  passes_of_list (by decide +kernel)
private theorem leaf25p96 : Passes (boxWindow leaf25box 20 (budget leaf25box)) (1/1000) 96 128 :=
  passes_of_list (by decide +kernel)
private theorem leaf25p128 : Passes (boxWindow leaf25box 20 (budget leaf25box)) (1/1000) 128 160 :=
  passes_of_list (by decide +kernel)
private theorem leaf25p160 : Passes (boxWindow leaf25box 20 (budget leaf25box)) (1/1000) 160 192 :=
  passes_of_list (by decide +kernel)
private theorem leaf25p192 : Passes (boxWindow leaf25box 20 (budget leaf25box)) (1/1000) 192 224 :=
  passes_of_list (by decide +kernel)
private theorem leaf25p224 : Passes (boxWindow leaf25box 20 (budget leaf25box)) (1/1000) 224 256 :=
  passes_of_list (by decide +kernel)
private theorem leaf25p256 : Passes (boxWindow leaf25box 20 (budget leaf25box)) (1/1000) 256 288 :=
  passes_of_list (by decide +kernel)
private theorem leaf25p288 : Passes (boxWindow leaf25box 20 (budget leaf25box)) (1/1000) 288 320 :=
  passes_of_list (by decide +kernel)
private theorem leaf25p320 : Passes (boxWindow leaf25box 20 (budget leaf25box)) (1/1000) 320 342 :=
  passes_of_list (by decide +kernel)
private theorem leaf25 : LeafOK (boxWindow leaf25box 20 (budget leaf25box)) 390 (11/20) (1/1000) :=
  LeafOK.of_prefix (stop:=342) (by decide +kernel) (Passes.prefix (Passes.join (Passes.join (Passes.join (Passes.join leaf25p0 leaf25p32) leaf25p64) (Passes.join (Passes.join leaf25p96 leaf25p128) leaf25p160)) (Passes.join (Passes.join (Passes.join leaf25p192 leaf25p224) leaf25p256) (Passes.join leaf25p288 leaf25p320))))

def box : Box := ⟨2020000000000,3510000000000,0,702000000⟩
def tree : CutTree := (.splitY ((.splitK ((.splitY (.leaf 6) ((.splitK (.leaf 11) (.leaf 12))))) ((.splitY (.leaf 6) ((.splitK (.leaf 11) (.leaf 10))))))) ((.splitK ((.splitK ((.splitK ((.splitK ((.splitK (.leaf 24) (.leaf 24))) ((.splitY (.leaf 15) (.leaf 22))))) ((.splitY (.leaf 16) ((.splitK (.leaf 21) (.leaf 21))))))) ((.splitY ((.splitK (.leaf 16) (.leaf 16))) ((.splitK ((.splitK (.leaf 19) (.leaf 20))) (.leaf 22))))))) ((.splitY ((.splitK ((.splitK (.leaf 16) (.leaf 16))) ((.splitK (.leaf 15) (.leaf 14))))) ((.splitK ((.splitK (.leaf 20) (.leaf 21))) ((.splitK (.leaf 19) (.leaf 20))))))))))

theorem checked : TreeOK budget 390 (11/20) (1/1000) tree box := ⟨⟨⟨leaf0,⟨leaf1,leaf2⟩⟩,⟨leaf3,⟨leaf4,leaf5⟩⟩⟩,⟨⟨⟨⟨⟨leaf6,leaf7⟩,⟨leaf8,leaf9⟩⟩,⟨leaf10,⟨leaf11,leaf12⟩⟩⟩,⟨⟨leaf13,leaf14⟩,⟨⟨leaf15,leaf16⟩,leaf17⟩⟩⟩,⟨⟨⟨leaf18,leaf19⟩,⟨leaf20,leaf21⟩⟩,⟨⟨leaf22,leaf23⟩,⟨leaf24,leaf25⟩⟩⟩⟩⟩

end Borcea.ArchiveSymbol.FiveThousand.Ratio202To351
