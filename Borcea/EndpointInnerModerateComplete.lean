import Borcea.EndpointInnerModerateLeaves0
import Borcea.EndpointInnerModerateLeaves1
import Borcea.EndpointInnerModerateLeaves2
import Borcea.EndpointInnerModerateLeaves3
import Borcea.EndpointInnerModerateLeaves4
import Borcea.EndpointInnerModerateLeaves5

namespace Borcea.ScaledDrift.InnerModerate
open BorceaVariance Interior300
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem covers : Covers := by
  intro a X g j s _ joint sch al au gl gu jl ju
  norm_num at al au gl gu
  rcases le_total g ((1243/500):ℝ) with cut1|cut1
  ·
    rcases le_total j ((1/2):ℝ) with cut2|cut2
    ·
      rcases le_total g (2:ℝ) with cut3|cut3
      ·
        rcases le_total g ((7/5):ℝ) with cut4|cut4
        ·
          rcases le_total j ((23/100):ℝ) with cut5|cut5
          ·
            rcases le_total g ((393/500):ℝ) with cut6|cut6
            ·
              rcases le_total j ((23/200):ℝ) with cut7|cut7
              ·
                exact leaf1 s joint sch al au gl cut6 jl cut7
              ·
                rcases le_total g ((479/1000):ℝ) with cut8|cut8
                ·
                  rcases le_total g ((651/2000):ℝ) with cut9|cut9
                  ·
                    exact leaf2 s joint sch al au gl cut9 cut7 cut5
                  ·
                    exact leaf3 s joint sch al au cut9 cut8 cut7 cut5
                ·
                  exact leaf4 s joint sch al au cut8 cut6 cut7 cut5
            ·
              exact leaf5 s joint sch al au cut6 cut4 jl cut5
          ·
            rcases le_total g ((393/500):ℝ) with cut10|cut10
            ·
              rcases le_total g ((479/1000):ℝ) with cut11|cut11
              ·
                rcases le_total g ((651/2000):ℝ) with cut12|cut12
                ·
                  exact leaf6 s joint sch al au gl cut12 cut5 cut2
                ·
                  rcases le_total g ((4023/10000):ℝ) with cut13|cut13
                  ·
                    exact leaf7 s joint sch al au cut12 cut13 cut5 cut2
                  ·
                    rcases le_total g ((4407/10000):ℝ) with cut14|cut14
                    ·
                      rcases le_total g ((843/2000):ℝ) with cut15|cut15
                      ·
                        exact leaf8 s joint sch al au cut13 cut15 cut5 cut2
                      ·
                        exact leaf9 s joint sch al au cut15 cut14 cut5 cut2
                    ·
                      rcases le_total a ((17/50):ℝ) with cut16|cut16
                      ·
                        rcases le_total j ((73/200):ℝ) with cut17|cut17
                        ·
                          rcases le_total j ((119/400):ℝ) with cut18|cut18
                          ·
                            rcases le_total j ((1319/5000):ℝ) with cut19|cut19
                            ·
                              rcases le_total g ((4599/10000):ℝ) with cut20|cut20
                              ·
                                exact leaf10 s joint sch al cut16 cut14 cut20 cut5 cut19
                              ·
                                exact leaf11 s joint sch al cut16 cut20 cut11 cut5 cut19
                            ·
                              exact leaf12 s joint sch al cut16 cut14 cut11 cut19 cut18
                          ·
                            exact leaf13 s joint sch al cut16 cut14 cut11 cut18 cut17
                        ·
                          exact leaf14 s joint sch al cut16 cut14 cut11 cut17 cut2
                      ·
                        exact leaf15 s joint sch cut16 au cut14 cut11 cut5 cut2
              ·
                rcases le_total g ((253/400):ℝ) with cut21|cut21
                ·
                  rcases le_total j ((73/200):ℝ) with cut22|cut22
                  ·
                    rcases le_total g ((2779/5000):ℝ) with cut23|cut23
                    ·
                      rcases le_total g ((2587/5000):ℝ) with cut24|cut24
                      ·
                        exact leaf16 s joint sch al au cut11 cut24 cut5 cut22
                      ·
                        exact leaf17 s joint sch al au cut24 cut23 cut5 cut22
                    ·
                      rcases le_total g ((2971/5000):ℝ) with cut25|cut25
                      ·
                        rcases le_total a ((3/10):ℝ) with cut26|cut26
                        ·
                          exact leaf18 s joint sch al cut26 cut23 cut25 cut5 cut22
                        ·
                          exact leaf19 s joint sch cut26 au cut23 cut25 cut5 cut22
                      ·
                        rcases le_total a ((3/10):ℝ) with cut27|cut27
                        ·
                          rcases le_total j ((1/4):ℝ) with cut28|cut28
                          ·
                            exact leaf20 s joint sch al cut27 cut25 cut21 cut5 cut28
                          ·
                            rcases le_total j ((123/400):ℝ) with cut29|cut29
                            ·
                              exact leaf21 s joint sch al cut27 cut25 cut21 cut28 cut29
                            ·
                              exact leaf22 s joint sch al cut27 cut25 cut21 cut29 cut22
                        ·
                          exact leaf23 s joint sch cut27 au cut25 cut21 cut5 cut22
                  ·
                    exact leaf24 s joint sch al au cut11 cut21 cut22 cut2
                ·
                  rcases le_total j ((1/4):ℝ) with cut30|cut30
                  ·
                    exact leaf25 s joint sch al au cut21 cut10 cut5 cut30
                  ·
                    rcases le_total g ((1773/2500):ℝ) with cut31|cut31
                    ·
                      rcases le_total j ((2/5):ℝ) with cut32|cut32
                      ·
                        rcases le_total a ((17/50):ℝ) with cut33|cut33
                        ·
                          rcases le_total j ((13/40):ℝ) with cut34|cut34
                          ·
                            exact leaf26 s joint sch al cut33 cut21 cut31 cut30 cut34
                          ·
                            rcases le_total a ((31/100):ℝ) with cut35|cut35
                            ·
                              rcases le_total g ((1677/2500):ℝ) with cut36|cut36
                              ·
                                rcases le_total a ((59/200):ℝ) with cut37|cut37
                                ·
                                  rcases le_total j ((29/80):ℝ) with cut38|cut38
                                  ·
                                    rcases le_total g ((1629/2500):ℝ) with cut39|cut39
                                    ·
                                      exact leaf27 s joint sch al cut37 cut21 cut39 cut34 cut38
                                    ·
                                      exact leaf28 s joint sch al cut37 cut39 cut36 cut34 cut38
                                  ·
                                    exact leaf29 s joint sch al cut37 cut21 cut36 cut38 cut32
                                ·
                                  exact leaf30 s joint sch cut37 cut35 cut21 cut36 cut34 cut32
                              ·
                                rcases le_total g ((69/100):ℝ) with cut40|cut40
                                ·
                                  rcases le_total a ((59/200):ℝ) with cut41|cut41
                                  ·
                                    rcases le_total j ((29/80):ℝ) with cut42|cut42
                                    ·
                                      rcases le_total a ((23/80):ℝ) with cut43|cut43
                                      ·
                                        exact leaf31 s joint sch al cut43 cut36 cut40 cut34 cut42
                                      ·
                                        exact leaf32 s joint sch cut43 cut41 cut36 cut40 cut34 cut42
                                    ·
                                      exact leaf33 s joint sch al cut41 cut36 cut40 cut42 cut32
                                  ·
                                    exact leaf34 s joint sch cut41 cut35 cut36 cut40 cut34 cut32
                                ·
                                  rcases le_total a ((59/200):ℝ) with cut44|cut44
                                  ·
                                    rcases le_total a ((23/80):ℝ) with cut45|cut45
                                    ·
                                      rcases le_total j ((29/80):ℝ) with cut46|cut46
                                      ·
                                        exact leaf35 s joint sch al cut45 cut40 cut31 cut34 cut46
                                      ·
                                        exact leaf36 s joint sch al cut45 cut40 cut31 cut46 cut32
                                    ·
                                      exact leaf37 s joint sch cut45 cut44 cut40 cut31 cut34 cut32
                                  ·
                                    exact leaf38 s joint sch cut44 cut35 cut40 cut31 cut34 cut32
                            ·
                              exact leaf39 s joint sch cut35 cut33 cut21 cut31 cut34 cut32
                        ·
                          exact leaf40 s joint sch cut33 au cut21 cut31 cut30 cut32
                      ·
                        exact leaf41 s joint sch al au cut21 cut31 cut32 cut2
                    ·
                      rcases le_total a ((17/50):ℝ) with cut47|cut47
                      ·
                        rcases le_total j ((3/8):ℝ) with cut48|cut48
                        ·
                          rcases le_total j ((5/16):ℝ) with cut49|cut49
                          ·
                            exact leaf42 s joint sch al cut47 cut31 cut10 cut30 cut49
                          ·
                            rcases le_total j ((1719/5000):ℝ) with cut50|cut50
                            ·
                              exact leaf43 s joint sch al cut47 cut31 cut10 cut49 cut50
                            ·
                              rcases le_total g ((1869/2500):ℝ) with cut51|cut51
                              ·
                                rcases le_total a ((31/100):ℝ) with cut52|cut52
                                ·
                                  rcases le_total a ((3/10):ℝ) with cut53|cut53
                                  ·
                                    rcases le_total j ((1797/5000):ℝ) with cut54|cut54
                                    ·
                                      exact leaf44 s joint sch al cut53 cut31 cut51 cut50 cut54
                                    ·
                                      rcases le_total a ((29/100):ℝ) with cut55|cut55
                                      ·
                                        rcases le_total g ((1821/2500):ℝ) with cut56|cut56
                                        ·
                                          rcases le_total a ((57/200):ℝ) with cut57|cut57
                                          ·
                                            exact leaf45 s joint sch al cut57 cut31 cut56 cut54 cut48
                                          ·
                                            exact leaf46 s joint sch cut57 cut55 cut31 cut56 cut54 cut48
                                        ·
                                          exact leaf47 s joint sch al cut55 cut56 cut51 cut54 cut48
                                      ·
                                        rcases le_total g ((1821/2500):ℝ) with cut58|cut58
                                        ·
                                          exact leaf48 s joint sch cut55 cut53 cut31 cut58 cut54 cut48
                                        ·
                                          exact leaf49 s joint sch cut55 cut53 cut58 cut51 cut54 cut48
                                  ·
                                    exact leaf50 s joint sch cut53 cut52 cut31 cut51 cut50 cut48
                                ·
                                  exact leaf51 s joint sch cut52 cut47 cut31 cut51 cut50 cut48
                              ·
                                exact leaf52 s joint sch al cut47 cut51 cut10 cut50 cut48
                        ·
                          rcases le_total j ((7/16):ℝ) with cut59|cut59
                          ·
                            rcases le_total a ((31/100):ℝ) with cut60|cut60
                            ·
                              rcases le_total j ((4063/10000):ℝ) with cut61|cut61
                              ·
                                rcases le_total g ((1869/2500):ℝ) with cut62|cut62
                                ·
                                  rcases le_total a ((59/200):ℝ) with cut63|cut63
                                  ·
                                    rcases le_total g ((1821/2500):ℝ) with cut64|cut64
                                    ·
                                      exact leaf53 s joint sch al cut63 cut31 cut64 cut48 cut61
                                    ·
                                      rcases le_total a ((23/80):ℝ) with cut65|cut65
                                      ·
                                        rcases le_total a ((1419/5000):ℝ) with cut66|cut66
                                        ·
                                          exact leaf54 s joint sch al cut66 cut64 cut62 cut48 cut61
                                        ·
                                          exact leaf55 s joint sch cut66 cut65 cut64 cut62 cut48 cut61
                                      ·
                                        exact leaf56 s joint sch cut65 cut63 cut64 cut62 cut48 cut61
                                  ·
                                    exact leaf57 s joint sch cut63 cut60 cut31 cut62 cut48 cut61
                                ·
                                  rcases le_total a ((3/10):ℝ) with cut67|cut67
                                  ·
                                    rcases le_total a ((29/100):ℝ) with cut68|cut68
                                    ·
                                      rcases le_total j ((2/5):ℝ) with cut69|cut69
                                      ·
                                        rcases le_total g ((1917/2500):ℝ) with cut70|cut70
                                        ·
                                          rcases le_total a ((57/200):ℝ) with cut71|cut71
                                          ·
                                            rcases le_total a ((113/400):ℝ) with cut72|cut72
                                            ·
                                              exact leaf58 s joint sch al cut72 cut62 cut70 cut48 cut69
                                            ·
                                              exact leaf59 s joint sch cut72 cut71 cut62 cut70 cut48 cut69
                                          ·
                                            exact leaf60 s joint sch cut71 cut68 cut62 cut70 cut48 cut69
                                        ·
                                          rcases le_total a ((57/200):ℝ) with cut73|cut73
                                          ·
                                            rcases le_total g ((1941/2500):ℝ) with cut74|cut74
                                            ·
                                              rcases le_total a ((113/400):ℝ) with cut75|cut75
                                              ·
                                                exact leaf61 s joint sch al cut75 cut70 cut74 cut48 cut69
                                              ·
                                                exact leaf62 s joint sch cut75 cut73 cut70 cut74 cut48 cut69
                                            ·
                                              rcases le_total j ((31/80):ℝ) with cut76|cut76
                                              ·
                                                exact leaf63 s joint sch al cut73 cut74 cut10 cut48 cut76
                                              ·
                                                rcases le_total a ((113/400):ℝ) with cut77|cut77
                                                ·
                                                  exact leaf64 s joint sch al cut77 cut74 cut10 cut76 cut69
                                                ·
                                                  exact leaf65 s joint sch cut77 cut73 cut74 cut10 cut76 cut69
                                          ·
                                            rcases le_total g ((1941/2500):ℝ) with cut78|cut78
                                            ·
                                              exact leaf66 s joint sch cut73 cut68 cut70 cut78 cut48 cut69
                                            ·
                                              exact leaf67 s joint sch cut73 cut68 cut78 cut10 cut48 cut69
                                      ·
                                        exact leaf68 s joint sch al cut68 cut62 cut10 cut69 cut61
                                    ·
                                      rcases le_total g ((1917/2500):ℝ) with cut79|cut79
                                      ·
                                        exact leaf69 s joint sch cut68 cut67 cut62 cut79 cut48 cut61
                                      ·
                                        rcases le_total j ((3907/10000):ℝ) with cut80|cut80
                                        ·
                                          rcases le_total a ((59/200):ℝ) with cut81|cut81
                                          ·
                                            exact leaf70 s joint sch cut68 cut81 cut79 cut10 cut48 cut80
                                          ·
                                            exact leaf71 s joint sch cut81 cut67 cut79 cut10 cut48 cut80
                                        ·
                                          exact leaf72 s joint sch cut68 cut67 cut79 cut10 cut80 cut61
                                  ·
                                    exact leaf73 s joint sch cut67 cut60 cut62 cut10 cut48 cut61
                              ·
                                exact leaf74 s joint sch al cut60 cut31 cut10 cut61 cut59
                            ·
                              rcases le_total a ((13/40):ℝ) with cut82|cut82
                              ·
                                exact leaf75 s joint sch cut60 cut82 cut31 cut10 cut48 cut59
                              ·
                                exact leaf76 s joint sch cut82 cut47 cut31 cut10 cut48 cut59
                          ·
                            exact leaf77 s joint sch al cut47 cut31 cut10 cut59 cut2
                      ·
                        exact leaf78 s joint sch cut47 au cut31 cut10 cut30 cut2
            ·
              rcases le_total j ((1/4):ℝ) with cut83|cut83
              ·
                exact leaf79 s joint sch al au cut10 cut4 cut5 cut83
              ·
                rcases le_total j ((3/8):ℝ) with cut84|cut84
                ·
                  exact leaf80 s joint sch al au cut10 cut4 cut83 cut84
                ·
                  rcases le_total j ((7/16):ℝ) with cut85|cut85
                  ·
                    rcases le_total g ((1093/1000):ℝ) with cut86|cut86
                    ·
                      rcases le_total g ((1879/2000):ℝ) with cut87|cut87
                      ·
                        rcases le_total j ((2/5):ℝ) with cut88|cut88
                        ·
                          rcases le_total g ((2157/2500):ℝ) with cut89|cut89
                          ·
                            rcases le_total a ((17/50):ℝ) with cut90|cut90
                            ·
                              rcases le_total j ((31/80):ℝ) with cut91|cut91
                              ·
                                exact leaf81 s joint sch al cut90 cut10 cut89 cut84 cut91
                              ·
                                rcases le_total g ((2061/2500):ℝ) with cut92|cut92
                                ·
                                  rcases le_total a ((31/100):ℝ) with cut93|cut93
                                  ·
                                    rcases le_total a ((3/10):ℝ) with cut94|cut94
                                    ·
                                      rcases le_total j ((1969/5000):ℝ) with cut95|cut95
                                      ·
                                        rcases le_total a ((29/100):ℝ) with cut96|cut96
                                        ·
                                          exact leaf82 s joint sch al cut96 cut10 cut92 cut91 cut95
                                        ·
                                          exact leaf83 s joint sch cut96 cut94 cut10 cut92 cut91 cut95
                                      ·
                                        rcases le_total g ((2013/2500):ℝ) with cut97|cut97
                                        ·
                                          rcases le_total a ((29/100):ℝ) with cut98|cut98
                                          ·
                                            rcases le_total j ((3969/10000):ℝ) with cut99|cut99
                                            ·
                                              rcases le_total a ((57/200):ℝ) with cut100|cut100
                                              ·
                                                rcases le_total a ((113/400):ℝ) with cut101|cut101
                                                ·
                                                  exact leaf84 s joint sch al cut101 cut10 cut97 cut95 cut99
                                                ·
                                                  exact leaf85 s joint sch cut101 cut100 cut10 cut97 cut95 cut99
                                              ·
                                                rcases le_total a ((23/80):ℝ) with cut102|cut102
                                                ·
                                                  exact leaf86 s joint sch cut100 cut102 cut10 cut97 cut95 cut99
                                                ·
                                                  exact leaf87 s joint sch cut102 cut98 cut10 cut97 cut95 cut99
                                            ·
                                              rcases le_total g ((1989/2500):ℝ) with cut103|cut103
                                              ·
                                                rcases le_total a ((57/200):ℝ) with cut104|cut104
                                                ·
                                                  rcases le_total a ((113/400):ℝ) with cut105|cut105
                                                  ·
                                                    exact leaf88 s joint sch al cut105 cut10 cut103 cut99 cut88
                                                  ·
                                                    exact leaf89 s joint sch cut105 cut104 cut10 cut103 cut99 cut88
                                                ·
                                                  exact leaf90 s joint sch cut104 cut98 cut10 cut103 cut99 cut88
                                              ·
                                                rcases le_total a ((57/200):ℝ) with cut106|cut106
                                                ·
                                                  rcases le_total a ((113/400):ℝ) with cut107|cut107
                                                  ·
                                                    rcases le_total g ((2001/2500):ℝ) with cut108|cut108
                                                    ·
                                                      exact leaf91 s joint sch al cut107 cut103 cut108 cut99 cut88
                                                    ·
                                                      exact leaf92 s joint sch al cut107 cut108 cut97 cut99 cut88
                                                  ·
                                                    exact leaf93 s joint sch cut107 cut106 cut103 cut97 cut99 cut88
                                                ·
                                                  rcases le_total a ((23/80):ℝ) with cut109|cut109
                                                  ·
                                                    exact leaf94 s joint sch cut106 cut109 cut103 cut97 cut99 cut88
                                                  ·
                                                    exact leaf95 s joint sch cut109 cut98 cut103 cut97 cut99 cut88
                                          ·
                                            rcases le_total a ((59/200):ℝ) with cut110|cut110
                                            ·
                                              exact leaf96 s joint sch cut98 cut110 cut10 cut97 cut95 cut88
                                            ·
                                              exact leaf97 s joint sch cut110 cut94 cut10 cut97 cut95 cut88
                                        ·
                                          rcases le_total a ((29/100):ℝ) with cut111|cut111
                                          ·
                                            exact leaf98 s joint sch al cut111 cut97 cut92 cut95 cut88
                                          ·
                                            exact leaf99 s joint sch cut111 cut94 cut97 cut92 cut95 cut88
                                    ·
                                      exact leaf100 s joint sch cut94 cut93 cut10 cut92 cut91 cut88
                                  ·
                                    exact leaf101 s joint sch cut93 cut90 cut10 cut92 cut91 cut88
                                ·
                                  exact leaf102 s joint sch al cut90 cut92 cut89 cut91 cut88
                            ·
                              exact leaf103 s joint sch cut90 au cut10 cut89 cut84 cut88
                          ·
                            exact leaf104 s joint sch al au cut89 cut87 cut84 cut88
                        ·
                          rcases le_total a ((3/10):ℝ) with cut112|cut112
                          ·
                            rcases le_total j ((1047/2500):ℝ) with cut113|cut113
                            ·
                              rcases le_total j ((2047/5000):ℝ) with cut114|cut114
                              ·
                                rcases le_total j ((4047/10000):ℝ) with cut115|cut115
                                ·
                                  rcases le_total g ((2157/2500):ℝ) with cut116|cut116
                                  ·
                                    rcases le_total g ((2061/2500):ℝ) with cut117|cut117
                                    ·
                                      rcases le_total a ((29/100):ℝ) with cut118|cut118
                                      ·
                                        rcases le_total j ((503/1250):ℝ) with cut119|cut119
                                        ·
                                          rcases le_total g ((2013/2500):ℝ) with cut120|cut120
                                          ·
                                            rcases le_total a ((57/200):ℝ) with cut121|cut121
                                            ·
                                              rcases le_total g ((1989/2500):ℝ) with cut122|cut122
                                              ·
                                                exact leaf105 s joint sch al cut121 cut10 cut122 cut88 cut119
                                              ·
                                                rcases le_total a ((113/400):ℝ) with cut123|cut123
                                                ·
                                                  rcases le_total g ((2001/2500):ℝ) with cut124|cut124
                                                  ·
                                                    exact leaf106 s joint sch al cut123 cut122 cut124 cut88 cut119
                                                  ·
                                                    rcases le_total a ((2813/10000):ℝ) with cut125|cut125
                                                    ·
                                                      exact leaf107 s joint sch al cut125 cut124 cut120 cut88 cut119
                                                    ·
                                                      exact leaf108 s joint sch cut125 cut123 cut124 cut120 cut88 cut119
                                                ·
                                                  exact leaf109 s joint sch cut123 cut121 cut122 cut120 cut88 cut119
                                            ·
                                              exact leaf110 s joint sch cut121 cut118 cut10 cut120 cut88 cut119
                                          ·
                                            rcases le_total a ((57/200):ℝ) with cut126|cut126
                                            ·
                                              rcases le_total j ((1003/2500):ℝ) with cut127|cut127
                                              ·
                                                rcases le_total a ((113/400):ℝ) with cut128|cut128
                                                ·
                                                  rcases le_total j ((2003/5000):ℝ) with cut129|cut129
                                                  ·
                                                    rcases le_total g ((2037/2500):ℝ) with cut130|cut130
                                                    ·
                                                      exact leaf111 s joint sch al cut128 cut120 cut130 cut88 cut129
                                                    ·
                                                      exact leaf112 s joint sch al cut128 cut130 cut117 cut88 cut129
                                                  ·
                                                    exact leaf113 s joint sch al cut128 cut120 cut117 cut129 cut127
                                                ·
                                                  exact leaf114 s joint sch cut128 cut126 cut120 cut117 cut88 cut127
                                              ·
                                                exact leaf115 s joint sch al cut126 cut120 cut117 cut127 cut119
                                            ·
                                              rcases le_total a ((23/80):ℝ) with cut131|cut131
                                              ·
                                                rcases le_total g ((2037/2500):ℝ) with cut132|cut132
                                                ·
                                                  exact leaf116 s joint sch cut126 cut131 cut120 cut132 cut88 cut119
                                                ·
                                                  exact leaf117 s joint sch cut126 cut131 cut132 cut117 cut88 cut119
                                              ·
                                                rcases le_total g ((2037/2500):ℝ) with cut133|cut133
                                                ·
                                                  exact leaf118 s joint sch cut131 cut118 cut120 cut133 cut88 cut119
                                                ·
                                                  exact leaf119 s joint sch cut131 cut118 cut133 cut117 cut88 cut119
                                        ·
                                          exact leaf120 s joint sch al cut118 cut10 cut117 cut119 cut115
                                      ·
                                        rcases le_total g ((2013/2500):ℝ) with cut134|cut134
                                        ·
                                          exact leaf121 s joint sch cut118 cut112 cut10 cut134 cut88 cut115
                                        ·
                                          rcases le_total a ((59/200):ℝ) with cut135|cut135
                                          ·
                                            rcases le_total a ((117/400):ℝ) with cut136|cut136
                                            ·
                                              exact leaf122 s joint sch cut118 cut136 cut134 cut117 cut88 cut115
                                            ·
                                              exact leaf123 s joint sch cut136 cut135 cut134 cut117 cut88 cut115
                                          ·
                                            exact leaf124 s joint sch cut135 cut112 cut134 cut117 cut88 cut115
                                    ·
                                      rcases le_total a ((29/100):ℝ) with cut137|cut137
                                      ·
                                        exact leaf125 s joint sch al cut137 cut117 cut116 cut88 cut115
                                      ·
                                        rcases le_total a ((59/200):ℝ) with cut138|cut138
                                        ·
                                          exact leaf126 s joint sch cut137 cut138 cut117 cut116 cut88 cut115
                                        ·
                                          rcases le_total g ((2109/2500):ℝ) with cut139|cut139
                                          ·
                                            rcases le_total g ((417/500):ℝ) with cut140|cut140
                                            ·
                                              exact leaf127 s joint sch cut138 cut112 cut117 cut140 cut88 cut115
                                            ·
                                              exact leaf128 s joint sch cut138 cut112 cut140 cut139 cut88 cut115
                                          ·
                                            exact leaf129 s joint sch cut138 cut112 cut139 cut116 cut88 cut115
                                  ·
                                    exact leaf130 s joint sch al cut112 cut116 cut87 cut88 cut115
                                ·
                                  exact leaf131 s joint sch al cut112 cut10 cut87 cut115 cut114
                              ·
                                exact leaf132 s joint sch al cut112 cut10 cut87 cut114 cut113
                            ·
                              exact leaf133 s joint sch al cut112 cut10 cut87 cut113 cut85
                          ·
                            rcases le_total a ((7/20):ℝ) with cut141|cut141
                            ·
                              rcases le_total j ((1047/2500):ℝ) with cut142|cut142
                              ·
                                rcases le_total g ((2157/2500):ℝ) with cut143|cut143
                                ·
                                  rcases le_total a ((13/40):ℝ) with cut144|cut144
                                  ·
                                    rcases le_total g ((2061/2500):ℝ) with cut145|cut145
                                    ·
                                      rcases le_total a ((5/16):ℝ) with cut146|cut146
                                      ·
                                        exact leaf134 s joint sch cut112 cut146 cut10 cut145 cut88 cut142
                                      ·
                                        exact leaf135 s joint sch cut146 cut144 cut10 cut145 cut88 cut142
                                    ·
                                      rcases le_total a ((5/16):ℝ) with cut147|cut147
                                      ·
                                        exact leaf136 s joint sch cut112 cut147 cut145 cut143 cut88 cut142
                                      ·
                                        exact leaf137 s joint sch cut147 cut144 cut145 cut143 cut88 cut142
                                  ·
                                    exact leaf138 s joint sch cut144 cut141 cut10 cut143 cut88 cut142
                                ·
                                  rcases le_total j ((2047/5000):ℝ) with cut148|cut148
                                  ·
                                    exact leaf139 s joint sch cut112 cut141 cut143 cut87 cut88 cut148
                                  ·
                                    rcases le_total g ((2253/2500):ℝ) with cut149|cut149
                                    ·
                                      rcases le_total a ((13/40):ℝ) with cut150|cut150
                                      ·
                                        rcases le_total a ((5/16):ℝ) with cut151|cut151
                                        ·
                                          exact leaf140 s joint sch cut112 cut151 cut143 cut149 cut148 cut142
                                        ·
                                          rcases le_total a ((797/2500):ℝ) with cut152|cut152
                                          ·
                                            exact leaf141 s joint sch cut151 cut152 cut143 cut149 cut148 cut142
                                          ·
                                            exact leaf142 s joint sch cut152 cut150 cut143 cut149 cut148 cut142
                                      ·
                                        rcases le_total a ((27/80):ℝ) with cut153|cut153
                                        ·
                                          exact leaf143 s joint sch cut150 cut153 cut143 cut149 cut148 cut142
                                        ·
                                          exact leaf144 s joint sch cut153 cut141 cut143 cut149 cut148 cut142
                                    ·
                                      exact leaf145 s joint sch cut112 cut141 cut149 cut87 cut148 cut142
                              ·
                                exact leaf146 s joint sch cut112 cut141 cut10 cut87 cut142 cut85
                            ·
                              rcases le_total g ((2157/2500):ℝ) with cut154|cut154
                              ·
                                exact leaf147 s joint sch cut141 au cut10 cut154 cut88 cut85
                              ·
                                rcases le_total g ((2253/2500):ℝ) with cut155|cut155
                                ·
                                  exact leaf148 s joint sch cut141 au cut154 cut155 cut88 cut85
                                ·
                                  exact leaf149 s joint sch cut141 au cut155 cut87 cut88 cut85
                      ·
                        rcases le_total a ((3/10):ℝ) with cut156|cut156
                        ·
                          exact leaf150 s joint sch al cut156 cut87 cut86 cut84 cut85
                        ·
                          rcases le_total j ((4063/10000):ℝ) with cut157|cut157
                          ·
                            exact leaf151 s joint sch cut156 au cut87 cut86 cut84 cut157
                          ·
                            rcases le_total j ((4219/10000):ℝ) with cut158|cut158
                            ·
                              exact leaf152 s joint sch cut156 au cut87 cut86 cut157 cut158
                            ·
                              exact leaf153 s joint sch cut156 au cut87 cut86 cut158 cut85
                    ·
                      exact leaf154 s joint sch al au cut86 cut4 cut84 cut85
                  ·
                    exact leaf155 s joint sch al au cut10 cut4 cut85 cut2
        ·
          exact leaf156 s joint sch al au cut4 cut3 jl cut2
      ·
        exact leaf157 s joint sch al au cut3 cut1 jl cut2
    ·
      exact leaf158 s joint sch al au gl cut1 cut2 ju
  ·
    exact leaf159 s joint sch al au cut1 gu jl ju

end Borcea.ScaledDrift.InnerModerate
