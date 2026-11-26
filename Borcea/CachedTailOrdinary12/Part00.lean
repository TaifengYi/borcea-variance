import Borcea.OrdinaryCache
import Borcea.DeferredOrdinary12

namespace Borcea.LowDegreeCover.CachedTailOrdinary12
open FiniteCells FiniteExclusions.OrdinaryAngular
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

private def p353 : TraceProfile := ⟨⟨11,7,(5677/16384),(20871/65536),(4049/16384),(2867256310/10000000000),⟨(95/64),(97/64)⟩⟩,0,12,10⟩
private theorem valid353 : (DeferredOrdinary12.table.getRow 353).map (fun r => r.p) = some p353 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p356 : TraceProfile := ⟨⟨11,7,(22945/65536),(20787/65536),(15991/65536),(2956818534/10000000000),⟨(3/2),(49/32)⟩⟩,0,12,10⟩
private theorem valid356 : (DeferredOrdinary12.table.getRow 356).map (fun r => r.p) = some p356 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p359 : TraceProfile := ⟨⟨11,7,(23181/65536),(10351/32768),(15789/65536),(3045855978/10000000000),⟨(97/64),(99/64)⟩⟩,0,12,10⟩
private theorem valid359 : (DeferredOrdinary12.table.getRow 359).map (fun r => r.p) = some p359 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p362 : TraceProfile := ⟨⟨11,7,(11709/32768),(20617/65536),(15591/65536),(3134098796/10000000000),⟨(49/32),(25/16)⟩⟩,0,12,10⟩
private theorem valid362 : (DeferredOrdinary12.table.getRow 362).map (fun r => r.p) = some p362 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p374 : TraceProfile := ⟨⟨11,7,(23891/65536),(20445/65536),(7601/32768),(3308936791/10000000000),⟨(25/16),(51/32)⟩⟩,0,12,10⟩
private theorem valid374 : (DeferredOrdinary12.table.getRow 374).map (fun r => r.p) = some p374 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p408 : TraceProfile := ⟨⟨11,7,(35525/65536),(18951/65536),(7219/32768),(4100090240/10000000000),⟨(117/64),(119/64)⟩⟩,0,12,10⟩
private theorem valid408 : (DeferredOrdinary12.table.getRow 408).map (fun r => r.p) = some p408 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p411 : TraceProfile := ⟨⟨11,7,(17913/32768),(1179/4096),(14267/65536),(4177281685/10000000000),⟨(59/32),(15/8)⟩⟩,0,12,10⟩
private theorem valid411 : (DeferredOrdinary12.table.getRow 411).map (fun r => r.p) = some p411 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p448 : TraceProfile := ⟨⟨11,7,(9107/16384),(18689/65536),(13933/65536),(4330202278/10000000000),⟨(15/8),(61/32)⟩⟩,0,12,10⟩
private theorem valid448 : (DeferredOrdinary12.table.getRow 448).map (fun r => r.p) = some p448 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p457 : TraceProfile := ⟨⟨11,7,(37331/65536),(9215/32768),(6725/32768),(4555665026/10000000000),⟨(123/64),(125/64)⟩⟩,0,12,10⟩
private theorem valid457 : (DeferredOrdinary12.table.getRow 457).map (fun r => r.p) = some p457 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p460 : TraceProfile := ⟨⟨11,7,(37933/65536),(9129/32768),(13141/65536),(4703718777/10000000000),⟨(125/64),(127/64)⟩⟩,0,12,10⟩
private theorem valid460 : (DeferredOrdinary12.table.getRow 460).map (fun r => r.p) = some p460 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p466 : TraceProfile := ⟨⟨11,7,(38535/65536),(2261/8192),(12841/65536),(4849763189/10000000000),⟨(127/64),(129/64)⟩⟩,0,12,10⟩
private theorem valid466 : (DeferredOrdinary12.table.getRow 466).map (fun r => r.p) = some p466 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p634 : TraceProfile := ⟨⟨11,7,(10763/32768),(10639/32768),(4317/16384),(2409693279/10000000000),⟨(45/32),(23/16)⟩⟩,0,12,10⟩
private theorem valid634 : (DeferredOrdinary12.table.getRow 634).map (fun r => r.p) = some p634 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p637 : TraceProfile := ⟨⟨11,7,(10881/32768),(21199/65536),(17047/65536),(2502500279/10000000000),⟨(91/64),(93/64)⟩⟩,0,12,10⟩
private theorem valid637 : (DeferredOrdinary12.table.getRow 637).map (fun r => r.p) = some p637 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p641 : TraceProfile := ⟨⟨11,7,(21999/65536),(10559/32768),(16829/65536),(2594665962/10000000000),⟨(23/16),(47/32)⟩⟩,0,12,10⟩
private theorem valid641 : (DeferredOrdinary12.table.getRow 641).map (fun r => r.p) = some p641 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p652 : TraceProfile := ⟨⟨11,7,(24127/65536),(10179/32768),(3753/16384),(3395493619/10000000000),⟨(101/64),(103/64)⟩⟩,0,12,10⟩
private theorem valid652 : (DeferredOrdinary12.table.getRow 652).map (fun r => r.p) = some p652 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p653 : TraceProfile := ⟨⟨11,7,(6091/16384),(20271/65536),(14825/65536),(3481337507/10000000000),⟨(51/32),(13/8)⟩⟩,0,12,10⟩
private theorem valid653 : (DeferredOrdinary12.table.getRow 653).map (fun r => r.p) = some p653 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p654 : TraceProfile := ⟨⟨11,7,(24601/65536),(2523/8192),(14641/65536),(3566606095/10000000000),⟨(103/64),(105/64)⟩⟩,0,12,10⟩
private theorem valid654 : (DeferredOrdinary12.table.getRow 654).map (fun r => r.p) = some p654 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p660 : TraceProfile := ⟨⟨11,7,(23773/65536),(2561/8192),(7649/32768),(3221563167/10000000000),⟨(25/16),(101/64)⟩⟩,0,12,10⟩
private theorem valid660 : (DeferredOrdinary12.table.getRow 660).map (fun r => r.p) = some p660 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p664 : TraceProfile := ⟨⟨11,7,(24009/65536),(10201/32768),(15107/65536),(3308722281/10000000000),⟨(101/64),(51/32)⟩⟩,0,12,10⟩
private theorem valid664 : (DeferredOrdinary12.table.getRow 664).map (fun r => r.p) = some p664 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p669 : TraceProfile := ⟨⟨11,7,(12241/32768),(5057/16384),(14733/65536),(3481243611/10000000000),⟨(103/64),(13/8)⟩⟩,0,12,10⟩
private theorem valid669 : (DeferredOrdinary12.table.getRow 669).map (fun r => r.p) = some p669 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p673 : TraceProfile := ⟨⟨41,25,(5801/8192),(18685/65536),(8339/32768),(1880856827/10000000000),⟨(205/128),(207/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid673 : (DeferredOrdinary12.table.getRow 673).map (fun r => r.p) = some p673 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p677 : TraceProfile := ⟨⟨41,25,(23429/32768),(4651/16384),(4119/16384),(1967342888/10000000000),⟨(207/128),(209/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid677 : (DeferredOrdinary12.table.getRow 677).map (fun r => r.p) = some p677 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p679 : TraceProfile := ⟨⟨11,7,(24719/65536),(5035/16384),(7275/32768),(3566620067/10000000000),⟨(13/8),(105/64)⟩⟩,0,12,10⟩
private theorem valid679 : (DeferredOrdinary12.table.getRow 679).map (fun r => r.p) = some p679 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p682 : TraceProfile := ⟨⟨11,7,(12537/32768),(20009/65536),(14281/65536),(3735517014/10000000000),⟨(105/64),(107/64)⟩⟩,0,12,10⟩
private theorem valid682 : (DeferredOrdinary12.table.getRow 682).map (fun r => r.p) = some p682 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p683 : TraceProfile := ⟨⟨11,7,(12655/32768),(19921/65536),(7053/32768),(3819094716/10000000000),⟨(53/32),(27/16)⟩⟩,0,12,10⟩
private theorem valid683 : (DeferredOrdinary12.table.getRow 683).map (fun r => r.p) = some p683 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p684 : TraceProfile := ⟨⟨11,7,(25547/65536),(2479/8192),(3483/16384),(3902181083/10000000000),⟨(107/64),(109/64)⟩⟩,0,12,10⟩
private theorem valid684 : (DeferredOrdinary12.table.getRow 684).map (fun r => r.p) = some p684 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p685 : TraceProfile := ⟨⟨11,7,(25783/65536),(617/2048),(6881/32768),(3984601072/10000000000),⟨(27/16),(55/32)⟩⟩,0,12,10⟩
private theorem valid685 : (DeferredOrdinary12.table.getRow 685).map (fun r => r.p) = some p685 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p686 : TraceProfile := ⟨⟨11,7,(24955/65536),(5013/16384),(7185/32768),(3651439554/10000000000),⟨(105/64),(53/32)⟩⟩,0,12,10⟩
private theorem valid686 : (DeferredOrdinary12.table.getRow 686).map (fun r => r.p) = some p686 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p696 : TraceProfile := ⟨⟨41,25,(12165/16384),(2285/8192),(15699/65536),(2306719688/10000000000),⟨(215/128),(217/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid696 : (DeferredOrdinary12.table.getRow 696).map (fun r => r.p) = some p696 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p703 : TraceProfile := ⟨⟨41,25,(49111/65536),(18199/65536),(15511/65536),(2390013572/10000000000),⟨(217/128),(219/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid703 : (DeferredOrdinary12.table.getRow 703).map (fun r => r.p) = some p703 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p708 : TraceProfile := ⟨⟨11,7,(3149/8192),(19965/65536),(14193/65536),(3735488648/10000000000),⟨(53/32),(107/64)⟩⟩,0,12,10⟩
private theorem valid708 : (DeferredOrdinary12.table.getRow 708).map (fun r => r.p) = some p708 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p710 : TraceProfile := ⟨⟨41,25,(47759/65536),(18443/65536),(8041/32768),(2138173606/10000000000),⟨(211/128),(213/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid710 : (DeferredOrdinary12.table.getRow 710).map (fun r => r.p) = some p710 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p713 : TraceProfile := ⟨⟨41,25,(24105/32768),(9181/32768),(15889/65536),(2222687077/10000000000),⟨(213/128),(215/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid713 : (DeferredOrdinary12.table.getRow 713).map (fun r => r.p) = some p713 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p715 : TraceProfile := ⟨⟨11,7,(25665/65536),(4947/16384),(13847/65536),(3902107021/10000000000),⟨(27/16),(109/64)⟩⟩,0,12,10⟩
private theorem valid715 : (DeferredOrdinary12.table.getRow 715).map (fun r => r.p) = some p715 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p716 : TraceProfile := ⟨⟨11,7,(12951/32768),(4925/16384),(6839/32768),(3984461595/10000000000),⟨(109/64),(55/32)⟩⟩,0,12,10⟩
private theorem valid716 : (DeferredOrdinary12.table.getRow 716).map (fun r => r.p) = some p716 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p719 : TraceProfile := ⟨⟨41,25,(24443/32768),(285/1024),(15605/65536),(2348341565/10000000000),⟨(27/16),(109/64)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid719 : (DeferredOrdinary12.table.getRow 719).map (fun r => r.p) = some p719 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p723 : TraceProfile := ⟨⟨41,25,(6167/8192),(9079/32768),(15419/65536),(2431450951/10000000000),⟨(109/64),(55/32)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid723 : (DeferredOrdinary12.table.getRow 723).map (fun r => r.p) = some p723 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p728 : TraceProfile := ⟨⟨11,7,(1641/4096),(1223/4096),(13429/65536),(4147695164/10000000000),⟨(55/32),(7/4)⟩⟩,0,12,10⟩
private theorem valid728 : (DeferredOrdinary12.table.getRow 728).map (fun r => r.p) = some p728 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p729 : TraceProfile := ⟨⟨11,7,(26493/65536),(19479/65536),(6633/32768),(4228460089/10000000000),⟨(111/64),(113/64)⟩⟩,0,12,10⟩
private theorem valid729 : (DeferredOrdinary12.table.getRow 729).map (fun r => r.p) = some p729 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p730 : TraceProfile := ⟨⟨11,7,(26375/65536),(19523/65536),(13347/65536),(4147638697/10000000000),⟨(111/64),(7/4)⟩⟩,0,12,10⟩
private theorem valid730 : (DeferredOrdinary12.table.getRow 730).map (fun r => r.p) = some p730 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p734 : TraceProfile := ⟨⟨11,7,(26729/65536),(19391/65536),(6553/32768),(4308633024/10000000000),⟨(7/4),(57/32)⟩⟩,0,12,10⟩
private theorem valid734 : (DeferredOrdinary12.table.getRow 734).map (fun r => r.p) = some p734 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p737 : TraceProfile := ⟨⟨41,25,(50913/65536),(17873/65536),(14789/65536),(2717493813/10000000000),⟨(225/128),(227/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid737 : (DeferredOrdinary12.table.getRow 737).map (fun r => r.p) = some p737 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p742 : TraceProfile := ⟨⟨11,7,(13483/32768),(19303/65536),(3237/16384),(4388218537/10000000000),⟨(113/64),(115/64)⟩⟩,0,12,10⟩
private theorem valid742 : (DeferredOrdinary12.table.getRow 742).map (fun r => r.p) = some p742 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p745 : TraceProfile := ⟨⟨41,25,(12841/16384),(139/512),(14615/65536),(2797833333/10000000000),⟨(227/128),(229/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid745 : (DeferredOrdinary12.table.getRow 745).map (fun r => r.p) = some p745 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p756 : TraceProfile := ⟨⟨41,25,(12503/16384),(4509/16384),(15145/65536),(2554890756/10000000000),⟨(221/128),(223/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid756 : (DeferredOrdinary12.table.getRow 756).map (fun r => r.p) = some p756 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p759 : TraceProfile := ⟨⟨41,25,(50463/65536),(17955/65536),(7483/32768),(2636385994/10000000000),⟨(223/128),(225/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid759 : (DeferredOrdinary12.table.getRow 759).map (fun r => r.p) = some p759 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p762 : TraceProfile := ⟨⟨41,25,(51139/65536),(17833/65536),(7351/32768),(2757634666/10000000000),⟨(113/64),(57/32)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid762 : (DeferredOrdinary12.table.getRow 762).map (fun r => r.p) = some p762 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p766 : TraceProfile := ⟨⟨41,25,(51589/65536),(2219/8192),(14529/65536),(2837772120/10000000000),⟨(57/32),(115/64)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid766 : (DeferredOrdinary12.table.getRow 766).map (fun r => r.p) = some p766 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p769 : TraceProfile := ⟨⟨11,7,(13069/32768),(4903/16384),(13511/65536),(4066340690/10000000000),⟨(55/32),(111/64)⟩⟩,0,12,10⟩
private theorem valid769 : (DeferredOrdinary12.table.getRow 769).map (fun r => r.p) = some p769 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p771 : TraceProfile := ⟨⟨41,25,(49787/65536),(18077/65536),(15235/65536),(2513869534/10000000000),⟨(55/32),(111/64)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid771 : (DeferredOrdinary12.table.getRow 771).map (fun r => r.p) = some p771 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p775 : TraceProfile := ⟨⟨41,25,(50237/65536),(4499/16384),(15055/65536),(2595705336/10000000000),⟨(111/64),(7/4)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid775 : (DeferredOrdinary12.table.getRow 775).map (fun r => r.p) = some p775 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p778 : TraceProfile := ⟨⟨11,7,(839/2048),(19347/65536),(6513/32768),(4308499163/10000000000),⟨(113/64),(57/32)⟩⟩,0,12,10⟩
private theorem valid778 : (DeferredOrdinary12.table.getRow 778).map (fun r => r.p) = some p778 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p779 : TraceProfile := ⟨⟨11,7,(6771/16384),(19259/65536),(6435/32768),(4388194534/10000000000),⟨(57/32),(115/64)⟩⟩,0,12,10⟩
private theorem valid779 : (DeferredOrdinary12.table.getRow 779).map (fun r => r.p) = some p779 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p791 : TraceProfile := ⟨⟨41,25,(26583/32768),(4367/16384),(1743/8192),(3113961199/10000000000),⟨(235/128),(237/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid791 : (DeferredOrdinary12.table.getRow 791).map (fun r => r.p) = some p791 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p798 : TraceProfile := ⟨⟨41,25,(53617/65536),(17387/65536),(13783/65536),(3191604290/10000000000),⟨(237/128),(239/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid798 : (DeferredOrdinary12.table.getRow 798).map (fun r => r.p) = some p798 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p800 : TraceProfile := ⟨⟨11,7,(4497/8192),(4705/16384),(14183/65536),(4175313158/10000000000),⟨(119/64),(15/8)⟩⟩,0,12,10⟩
private theorem valid800 : (DeferredOrdinary12.table.getRow 800).map (fun r => r.p) = some p800 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p805 : TraceProfile := ⟨⟨41,25,(52265/65536),(8815/32768),(14275/65536),(2956964748/10000000000),⟨(231/128),(233/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid805 : (DeferredOrdinary12.table.getRow 805).map (fun r => r.p) = some p805 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p809 : TraceProfile := ⟨⟨41,25,(13179/16384),(17549/65536),(3527/16384),(3035724750/10000000000),⟨(233/128),(235/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid809 : (DeferredOrdinary12.table.getRow 809).map (fun r => r.p) = some p809 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p811 : TraceProfile := ⟨⟨11,7,(27439/65536),(19127/65536),(12639/65536),(4545859980/10000000000),⟨(115/64),(117/64)⟩⟩,0,12,10⟩
private theorem valid811 : (DeferredOrdinary12.table.getRow 811).map (fun r => r.p) = some p811 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p813 : TraceProfile := ⟨⟨41,25,(6505/8192),(8835/32768),(14359/65536),(2917423100/10000000000),⟨(115/64),(29/16)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid813 : (DeferredOrdinary12.table.getRow 813).map (fun r => r.p) = some p813 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p816 : TraceProfile := ⟨⟨41,25,(26245/32768),(17589/65536),(14191/65536),(2996506864/10000000000),⟨(29/16),(117/64)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid816 : (DeferredOrdinary12.table.getRow 816).map (fun r => r.p) = some p816 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p819 : TraceProfile := ⟨⟨41,25,(53391/65536),(4357/16384),(13863/65536),(3152825103/10000000000),⟨(59/32),(119/64)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid819 : (DeferredOrdinary12.table.getRow 819).map (fun r => r.p) = some p819 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p827 : TraceProfile := ⟨⟨11,7,(27321/65536),(19171/65536),(3179/16384),(4467310985/10000000000),⟨(115/64),(29/16)⟩⟩,0,12,10⟩
private theorem valid827 : (DeferredOrdinary12.table.getRow 827).map (fun r => r.p) = some p827 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p829 : TraceProfile := ⟨⟨11,7,(27557/65536),(19083/65536),(3141/16384),(4545982459/10000000000),⟨(29/16),(117/64)⟩⟩,0,12,10⟩
private theorem valid829 : (DeferredOrdinary12.table.getRow 829).map (fun r => r.p) = some p829 :=
  OrdinaryCache.profile_eq (by decide +kernel)

def treePart00 : OrdinaryCache.Index DeferredOrdinary12.table.getRow := (.join 713 (.join 654 (.join 457 (.join 374 (.join 359 (.join 356 (.one 353 p353 valid353) (.one 356 p356 valid356)) (.join 362 (.one 359 p359 valid359) (.one 362 p362 valid362))) (.join 411 (.join 408 (.one 374 p374 valid374) (.one 408 p408 valid408)) (.join 448 (.one 411 p411 valid411) (.one 448 p448 valid448)))) (.join 637 (.join 466 (.join 460 (.one 457 p457 valid457) (.one 460 p460 valid460)) (.join 634 (.one 466 p466 valid466) (.one 634 p634 valid634))) (.join 652 (.join 641 (.one 637 p637 valid637) (.one 641 p641 valid641)) (.join 653 (.one 652 p652 valid652) (.one 653 p653 valid653))))) (.join 683 (.join 673 (.join 664 (.join 660 (.one 654 p654 valid654) (.one 660 p660 valid660)) (.join 669 (.one 664 p664 valid664) (.one 669 p669 valid669))) (.join 679 (.join 677 (.one 673 p673 valid673) (.one 677 p677 valid677)) (.join 682 (.one 679 p679 valid679) (.one 682 p682 valid682)))) (.join 696 (.join 685 (.join 684 (.one 683 p683 valid683) (.one 684 p684 valid684)) (.join 686 (.one 685 p685 valid685) (.one 686 p686 valid686))) (.join 708 (.join 703 (.one 696 p696 valid696) (.one 703 p703 valid703)) (.join 710 (.one 708 p708 valid708) (.one 710 p710 valid710)))))) (.join 769 (.join 734 (.join 723 (.join 716 (.join 715 (.one 713 p713 valid713) (.one 715 p715 valid715)) (.join 719 (.one 716 p716 valid716) (.one 719 p719 valid719))) (.join 729 (.join 728 (.one 723 p723 valid723) (.one 728 p728 valid728)) (.join 730 (.one 729 p729 valid729) (.one 730 p730 valid730)))) (.join 756 (.join 742 (.join 737 (.one 734 p734 valid734) (.one 737 p737 valid737)) (.join 745 (.one 742 p742 valid742) (.one 745 p745 valid745))) (.join 762 (.join 759 (.one 756 p756 valid756) (.one 759 p759 valid759)) (.join 766 (.one 762 p762 valid762) (.one 766 p766 valid766))))) (.join 805 (.join 779 (.join 775 (.join 771 (.one 769 p769 valid769) (.one 771 p771 valid771)) (.join 778 (.one 775 p775 valid775) (.one 778 p778 valid778))) (.join 798 (.join 791 (.one 779 p779 valid779) (.one 791 p791 valid791)) (.join 800 (.one 798 p798 valid798) (.one 800 p800 valid800)))) (.join 816 (.join 811 (.join 809 (.one 805 p805 valid805) (.one 809 p809 valid809)) (.join 813 (.one 811 p811 valid811) (.one 813 p813 valid813))) (.join 827 (.join 819 (.one 816 p816 valid816) (.one 819 p819 valid819)) (.join 829 (.one 827 p827 valid827) (.one 829 p829 valid829)))))))

end Borcea.LowDegreeCover.CachedTailOrdinary12
