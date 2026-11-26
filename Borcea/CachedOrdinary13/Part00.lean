import Borcea.OrdinaryCache
import Borcea.DeferredOrdinary13

namespace Borcea.LowDegreeCover.CachedOrdinary13
open FiniteCells FiniteExclusions.OrdinaryAngular
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

private def p47 : TraceProfile := ⟨⟨11,7,(715/2048),(2785/8192),(5247/16384),(579948416/10000000000),⟨(75/64),(77/64)⟩⟩,0,13,11⟩
private theorem valid47 : (DeferredOrdinary13.table.getRow 47).map (fun r => r.p) = some p47 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p104 : TraceProfile := ⟨⟨11,7,(23031/65536),(22255/65536),(20851/65536),(544797982/10000000000),⟨(19/16),(77/64)⟩⟩,0,13,11⟩
private theorem valid104 : (DeferredOrdinary13.table.getRow 104).map (fun r => r.p) = some p104 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p112 : TraceProfile := ⟨⟨41,25,(25303/65536),(20439/65536),(9149/32768),(627858436/10000000000),⟨(155/128),(157/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid112 : (DeferredOrdinary13.table.getRow 112).map (fun r => r.p) = some p112 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p163 : TraceProfile := ⟨⟨41,25,(24979/65536),(20489/65536),(9265/32768),(524668919/10000000000),⟨(153/128),(155/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid163 : (DeferredOrdinary13.table.getRow 163).map (fun r => r.p) = some p163 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p167 : TraceProfile := ⟨⟨41,25,(24655/65536),(2567/8192),(18765/65536),(420829874/10000000000),⟨(151/128),(153/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid167 : (DeferredOrdinary13.table.getRow 167).map (fun r => r.p) = some p167 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p194 : TraceProfile := ⟨⟨41,25,(24817/65536),(20513/65536),(18647/65536),(472827527/10000000000),⟨(19/16),(77/64)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid194 : (DeferredOrdinary13.table.getRow 194).map (fun r => r.p) = some p194 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p203 : TraceProfile := ⟨⟨41,25,(23681/65536),(20661/65536),(9743/32768),(129425019/10000000000),⟨(145/128),(147/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid203 : (DeferredOrdinary13.table.getRow 203).map (fun r => r.p) = some p203 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p382 : TraceProfile := ⟨⟨11,7,(10763/32768),(10639/32768),(4317/16384),(2409504244/10000000000),⟨(45/32),(23/16)⟩⟩,0,13,11⟩
private theorem valid382 : (DeferredOrdinary13.table.getRow 382).map (fun r => r.p) = some p382 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p385 : TraceProfile := ⟨⟨11,7,(10881/32768),(21199/65536),(17047/65536),(2502329298/10000000000),⟨(91/64),(93/64)⟩⟩,0,13,11⟩
private theorem valid385 : (DeferredOrdinary13.table.getRow 385).map (fun r => r.p) = some p385 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p388 : TraceProfile := ⟨⟨11,7,(21999/65536),(10559/32768),(16829/65536),(2594517256/10000000000),⟨(23/16),(47/32)⟩⟩,0,13,11⟩
private theorem valid388 : (DeferredOrdinary13.table.getRow 388).map (fun r => r.p) = some p388 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p391 : TraceProfile := ⟨⟨11,7,(22235/65536),(5259/16384),(16615/65536),(2686101196/10000000000),⟨(93/64),(95/64)⟩⟩,0,13,11⟩
private theorem valid391 : (DeferredOrdinary13.table.getRow 391).map (fun r => r.p) = some p391 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p394 : TraceProfile := ⟨⟨11,7,(5677/16384),(20871/65536),(4049/16384),(2867182783/10000000000),⟨(95/64),(97/64)⟩⟩,0,13,11⟩
private theorem valid394 : (DeferredOrdinary13.table.getRow 394).map (fun r => r.p) = some p394 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p397 : TraceProfile := ⟨⟨11,7,(22945/65536),(20787/65536),(15991/65536),(2956774541/10000000000),⟨(3/2),(49/32)⟩⟩,0,13,11⟩
private theorem valid397 : (DeferredOrdinary13.table.getRow 397).map (fun r => r.p) = some p397 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p400 : TraceProfile := ⟨⟨11,7,(23181/65536),(10351/32768),(15789/65536),(3045843392/10000000000),⟨(97/64),(99/64)⟩⟩,0,13,11⟩
private theorem valid400 : (DeferredOrdinary13.table.getRow 400).map (fun r => r.p) = some p400 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p403 : TraceProfile := ⟨⟨11,7,(11709/32768),(20617/65536),(15591/65536),(3134117502/10000000000),⟨(49/32),(25/16)⟩⟩,0,13,11⟩
private theorem valid403 : (DeferredOrdinary13.table.getRow 403).map (fun r => r.p) = some p403 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p423 : TraceProfile := ⟨⟨11,7,(23891/65536),(20445/65536),(7601/32768),(3309024919/10000000000),⟨(25/16),(51/32)⟩⟩,0,13,11⟩
private theorem valid423 : (DeferredOrdinary13.table.getRow 423).map (fun r => r.p) = some p423 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p424 : TraceProfile := ⟨⟨11,7,(24127/65536),(10179/32768),(3753/16384),(3395618429/10000000000),⟨(101/64),(103/64)⟩⟩,0,13,11⟩
private theorem valid424 : (DeferredOrdinary13.table.getRow 424).map (fun r => r.p) = some p424 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p469 : TraceProfile := ⟨⟨11,7,(35525/65536),(18951/65536),(7219/32768),(4100006493/10000000000),⟨(117/64),(119/64)⟩⟩,0,13,11⟩
private theorem valid469 : (DeferredOrdinary13.table.getRow 469).map (fun r => r.p) = some p469 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p472 : TraceProfile := ⟨⟨11,7,(17913/32768),(1179/4096),(14267/65536),(4177134541/10000000000),⟨(59/32),(15/8)⟩⟩,0,13,11⟩
private theorem valid472 : (DeferredOrdinary13.table.getRow 472).map (fun r => r.p) = some p472 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p507 : TraceProfile := ⟨⟨11,7,(4693/8192),(17259/65536),(11469/65536),(5779037525/10000000000),⟨(137/64),(139/64)⟩⟩,0,13,11⟩
private theorem valid507 : (DeferredOrdinary13.table.getRow 507).map (fun r => r.p) = some p507 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p519 : TraceProfile := ⟨⟨11,7,(9107/16384),(18689/65536),(13933/65536),(4330165926/10000000000),⟨(15/8),(61/32)⟩⟩,0,13,11⟩
private theorem valid519 : (DeferredOrdinary13.table.getRow 519).map (fun r => r.p) = some p519 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p522 : TraceProfile := ⟨⟨11,7,(36729/65536),(18603/65536),(6885/32768),(4405816723/10000000000),⟨(121/64),(123/64)⟩⟩,0,13,11⟩
private theorem valid522 : (DeferredOrdinary13.table.getRow 522).map (fun r => r.p) = some p522 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p525 : TraceProfile := ⟨⟨11,7,(18515/32768),(4629/16384),(13609/65536),(4481078697/10000000000),⟨(61/32),(31/16)⟩⟩,0,13,11⟩
private theorem valid525 : (DeferredOrdinary13.table.getRow 525).map (fun r => r.p) = some p525 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p528 : TraceProfile := ⟨⟨11,7,(37331/65536),(9215/32768),(6725/32768),(4555801145/10000000000),⟨(123/64),(125/64)⟩⟩,0,13,11⟩
private theorem valid528 : (DeferredOrdinary13.table.getRow 528).map (fun r => r.p) = some p528 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p531 : TraceProfile := ⟨⟨11,7,(4693/8192),(2261/8192),(12841/65536),(4909549661/10000000000),⟨(127/64),(129/64)⟩⟩,0,13,11⟩
private theorem valid531 : (DeferredOrdinary13.table.getRow 531).map (fun r => r.p) = some p531 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p537 : TraceProfile := ⟨⟨11,7,(4693/8192),(9129/32768),(13141/65536),(4727534074/10000000000),⟨(125/64),(127/64)⟩⟩,0,13,11⟩
private theorem valid537 : (DeferredOrdinary13.table.getRow 537).map (fun r => r.p) = some p537 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p540 : TraceProfile := ⟨⟨11,7,(4693/8192),(18173/65536),(6495/32768),(4818877170/10000000000),⟨(63/32),2⟩⟩,0,13,11⟩
private theorem valid540 : (DeferredOrdinary13.table.getRow 540).map (fun r => r.p) = some p540 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p544 : TraceProfile := ⟨⟨11,7,(36277/65536),(18733/65536),(14015/65536),(4252121369/10000000000),⟨(15/8),(121/64)⟩⟩,0,13,11⟩
private theorem valid544 : (DeferredOrdinary13.table.getRow 544).map (fun r => r.p) = some p544 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p549 : TraceProfile := ⟨⟨11,7,(18289/32768),(9323/32768),(13851/65536),(4328329471/10000000000),⟨(121/64),(61/32)⟩⟩,0,13,11⟩
private theorem valid549 : (DeferredOrdinary13.table.getRow 549).map (fun r => r.p) = some p549 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p560 : TraceProfile := ⟨⟨11,7,(4693/8192),(18301/65536),(13217/65536),(4642815647/10000000000),⟨(125/64),(63/32)⟩⟩,0,13,11⟩
private theorem valid560 : (DeferredOrdinary13.table.getRow 560).map (fun r => r.p) = some p560 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p572 : TraceProfile := ⟨⟨41,25,(26817/32768),(10381/32768),(1887/8192),(3667432311/10000000000),⟨(255/128),(257/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid572 : (DeferredOrdinary13.table.getRow 572).map (fun r => r.p) = some p572 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p579 : TraceProfile := ⟨⟨41,25,(26817/32768),(20665/65536),(14927/65536),(3767542089/10000000000),⟨(257/128),(259/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid579 : (DeferredOrdinary13.table.getRow 579).map (fun r => r.p) = some p579 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p591 : TraceProfile := ⟨⟨11,7,(4693/8192),(17835/65536),(12407/65536),(5177415738/10000000000),⟨(65/32),(33/16)⟩⟩,0,13,11⟩
private theorem valid591 : (DeferredOrdinary13.table.getRow 591).map (fun r => r.p) = some p591 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p612 : TraceProfile := ⟨⟨41,25,(26817/32768),(2559/8192),(3649/16384),(3965346932/10000000000),⟨(261/128),(263/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid612 : (DeferredOrdinary13.table.getRow 612).map (fun r => r.p) = some p612 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p619 : TraceProfile := ⟨⟨41,25,(26817/32768),(2547/8192),(14435/65536),(4062989539/10000000000),⟨(263/128),(265/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid619 : (DeferredOrdinary13.table.getRow 619).map (fun r => r.p) = some p619 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p623 : TraceProfile := ⟨⟨41,25,(26817/32768),(20281/65536),(14275/65536),(4159804512/10000000000),⟨(265/128),(267/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid623 : (DeferredOrdinary13.table.getRow 623).map (fun r => r.p) = some p623 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p630 : TraceProfile := ⟨⟨41,25,(26817/32768),(10093/32768),(7059/32768),(4255885349/10000000000),⟨(267/128),(269/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid630 : (DeferredOrdinary13.table.getRow 630).map (fun r => r.p) = some p630 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p644 : TraceProfile := ⟨⟨41,25,(26817/32768),(19997/65536),(13811/65536),(4445695328/10000000000),⟨(271/128),(273/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid644 : (DeferredOrdinary13.table.getRow 644).map (fun r => r.p) = some p644 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p651 : TraceProfile := ⟨⟨41,25,(26817/32768),(311/1024),(3415/16384),(4539709518/10000000000),⟨(273/128),(275/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid651 : (DeferredOrdinary13.table.getRow 651).map (fun r => r.p) = some p651 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p657 : TraceProfile := ⟨⟨41,25,(26817/32768),(9975/32768),(13735/65536),(4492674951/10000000000),⟨(17/8),(137/64)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid657 : (DeferredOrdinary13.table.getRow 657).map (fun r => r.p) = some p657 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p662 : TraceProfile := ⟨⟨41,25,(26817/32768),(19811/65536),(1689/8192),(4634865335/10000000000),⟨(275/128),(277/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid662 : (DeferredOrdinary13.table.getRow 662).map (fun r => r.p) = some p662 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p672 : TraceProfile := ⟨⟨41,25,(26817/32768),(9859/32768),(6683/32768),(4729629157/10000000000),⟨(277/128),(279/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid672 : (DeferredOrdinary13.table.getRow 672).map (fun r => r.p) = some p672 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p678 : TraceProfile := ⟨⟨41,25,(26817/32768),(15797/65536),(8797/65536),(5369215455/10000000000),⟨(139/64),(35/16)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid678 : (DeferredOrdinary13.table.getRow 678).map (fun r => r.p) = some p678 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p832 : TraceProfile := ⟨⟨41,25,(26817/32768),(19535/65536),(2693/16384),(5079816687/10000000000),⟨(281/128),(283/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid832 : (DeferredOrdinary13.table.getRow 832).map (fun r => r.p) = some p832 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p835 : TraceProfile := ⟨⟨41,25,(26817/32768),(4861/16384),(10657/65536),(5086497096/10000000000),⟨(283/128),(285/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid835 : (DeferredOrdinary13.table.getRow 835).map (fun r => r.p) = some p835 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p839 : TraceProfile := ⟨⟨41,25,(26817/32768),(19353/65536),(10543/65536),(5140040471/10000000000),⟨(285/128),(287/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid839 : (DeferredOrdinary13.table.getRow 839).map (fun r => r.p) = some p839 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p846 : TraceProfile := ⟨⟨41,25,(26817/32768),(301/1024),(10431/65536),(5227315751/10000000000),⟨(287/128),(289/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid846 : (DeferredOrdinary13.table.getRow 846).map (fun r => r.p) = some p846 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p852 : TraceProfile := ⟨⟨41,25,(26817/32768),(4827/16384),(10487/65536),(5183788342/10000000000),⟨(143/64),(9/4)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid852 : (DeferredOrdinary13.table.getRow 852).map (fun r => r.p) = some p852 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p855 : TraceProfile := ⟨⟨41,25,(26817/32768),(19219/65536),(1297/8192),(5270745953/10000000000),⟨(9/4),(145/64)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid855 : (DeferredOrdinary13.table.getRow 855).map (fun r => r.p) = some p855 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p862 : TraceProfile := ⟨⟨41,25,(26817/32768),(3931/16384),(8703/65536),(5426361352/10000000000),⟨(35/16),(141/64)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid862 : (DeferredOrdinary13.table.getRow 862).map (fun r => r.p) = some p862 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p865 : TraceProfile := ⟨⟨41,25,(26817/32768),(19489/65536),(5357/32768),(5078307091/10000000000),⟨(141/64),(71/32)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid865 : (DeferredOrdinary13.table.getRow 865).map (fun r => r.p) = some p865 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p878 : TraceProfile := ⟨⟨41,25,(26817/32768),(18997/65536),(10105/65536),(5485438444/10000000000),⟨(293/128),(295/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid878 : (DeferredOrdinary13.table.getRow 878).map (fun r => r.p) = some p878 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p885 : TraceProfile := ⟨⟨41,25,(26817/32768),(19085/65536),(2553/16384),(5400084221/10000000000),⟨(291/128),(293/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid885 : (DeferredOrdinary13.table.getRow 885).map (fun r => r.p) = some p885 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p891 : TraceProfile := ⟨⟨41,25,(26817/32768),(9565/32768),(5133/32768),(5357106664/10000000000),⟨(145/64),(73/32)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid891 : (DeferredOrdinary13.table.getRow 891).map (fun r => r.p) = some p891 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p895 : TraceProfile := ⟨⟨41,25,(26817/32768),(19041/65536),(5079/32768),(5442846091/10000000000),⟨(73/32),(147/64)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid895 : (DeferredOrdinary13.table.getRow 895).map (fun r => r.p) = some p895 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p959 : TraceProfile := ⟨⟨11,7,(6091/16384),(20271/65536),(14825/65536),(3481499752/10000000000),⟨(51/32),(13/8)⟩⟩,0,13,11⟩
private theorem valid959 : (DeferredOrdinary13.table.getRow 959).map (fun r => r.p) = some p959 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p960 : TraceProfile := ⟨⟨11,7,(24601/65536),(2523/8192),(14641/65536),(3566748065/10000000000),⟨(103/64),(105/64)⟩⟩,0,13,11⟩
private theorem valid960 : (DeferredOrdinary13.table.getRow 960).map (fun r => r.p) = some p960 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p962 : TraceProfile := ⟨⟨11,7,(23773/65536),(2561/8192),(7649/32768),(3221663412/10000000000),⟨(25/16),(101/64)⟩⟩,0,13,11⟩
private theorem valid962 : (DeferredOrdinary13.table.getRow 962).map (fun r => r.p) = some p962 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p966 : TraceProfile := ⟨⟨11,7,(24009/65536),(10201/32768),(15107/65536),(3308785813/10000000000),⟨(101/64),(51/32)⟩⟩,0,13,11⟩
private theorem valid966 : (DeferredOrdinary13.table.getRow 966).map (fun r => r.p) = some p966 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p971 : TraceProfile := ⟨⟨41,25,(45507/65536),(18845/65536),(8545/32768),(1730891156/10000000000),⟨(201/128),(203/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid971 : (DeferredOrdinary13.table.getRow 971).map (fun r => r.p) = some p971 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p974 : TraceProfile := ⟨⟨41,25,(45957/65536),(18765/65536),(16883/65536),(1818191164/10000000000),⟨(203/128),(205/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid974 : (DeferredOrdinary13.table.getRow 974).map (fun r => r.p) = some p974 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p978 : TraceProfile := ⟨⟨41,25,(5801/8192),(18685/65536),(8339/32768),(1904847696/10000000000),⟨(205/128),(207/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid978 : (DeferredOrdinary13.table.getRow 978).map (fun r => r.p) = some p978 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p980 : TraceProfile := ⟨⟨11,7,(12241/32768),(5057/16384),(14733/65536),(3481228380/10000000000),⟨(103/64),(13/8)⟩⟩,0,13,11⟩
private theorem valid980 : (DeferredOrdinary13.table.getRow 980).map (fun r => r.p) = some p980 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p985 : TraceProfile := ⟨⟨41,25,(23429/32768),(4651/16384),(4119/16384),(1991002199/10000000000),⟨(207/128),(209/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid985 : (DeferredOrdinary13.table.getRow 985).map (fun r => r.p) = some p985 :=
  OrdinaryCache.profile_eq (by decide +kernel)

def treePart00 : OrdinaryCache.Index DeferredOrdinary13.table.getRow := (.join 591 (.join 424 (.join 385 (.join 167 (.join 112 (.join 104 (.one 47 p47 valid47) (.one 104 p104 valid104)) (.join 163 (.one 112 p112 valid112) (.one 163 p163 valid163))) (.join 203 (.join 194 (.one 167 p167 valid167) (.one 194 p194 valid194)) (.join 382 (.one 203 p203 valid203) (.one 382 p382 valid382)))) (.join 397 (.join 391 (.join 388 (.one 385 p385 valid385) (.one 388 p388 valid388)) (.join 394 (.one 391 p391 valid391) (.one 394 p394 valid394))) (.join 403 (.join 400 (.one 397 p397 valid397) (.one 400 p400 valid400)) (.join 423 (.one 403 p403 valid403) (.one 423 p423 valid423))))) (.join 531 (.join 519 (.join 472 (.join 469 (.one 424 p424 valid424) (.one 469 p469 valid469)) (.join 507 (.one 472 p472 valid472) (.one 507 p507 valid507))) (.join 525 (.join 522 (.one 519 p519 valid519) (.one 522 p522 valid522)) (.join 528 (.one 525 p525 valid525) (.one 528 p528 valid528)))) (.join 549 (.join 540 (.join 537 (.one 531 p531 valid531) (.one 537 p537 valid537)) (.join 544 (.one 540 p540 valid540) (.one 544 p544 valid544))) (.join 572 (.join 560 (.one 549 p549 valid549) (.one 560 p560 valid560)) (.join 579 (.one 572 p572 valid572) (.one 579 p579 valid579)))))) (.join 855 (.join 662 (.join 630 (.join 619 (.join 612 (.one 591 p591 valid591) (.one 612 p612 valid612)) (.join 623 (.one 619 p619 valid619) (.one 623 p623 valid623))) (.join 651 (.join 644 (.one 630 p630 valid630) (.one 644 p644 valid644)) (.join 657 (.one 651 p651 valid651) (.one 657 p657 valid657)))) (.join 835 (.join 678 (.join 672 (.one 662 p662 valid662) (.one 672 p672 valid672)) (.join 832 (.one 678 p678 valid678) (.one 832 p832 valid832))) (.join 846 (.join 839 (.one 835 p835 valid835) (.one 839 p839 valid839)) (.join 852 (.one 846 p846 valid846) (.one 852 p852 valid852))))) (.join 960 (.join 885 (.join 865 (.join 862 (.one 855 p855 valid855) (.one 862 p862 valid862)) (.join 878 (.one 865 p865 valid865) (.one 878 p878 valid878))) (.join 895 (.join 891 (.one 885 p885 valid885) (.one 891 p891 valid891)) (.join 959 (.one 895 p895 valid895) (.one 959 p959 valid959)))) (.join 974 (.join 966 (.join 962 (.one 960 p960 valid960) (.one 962 p962 valid962)) (.join 971 (.one 966 p966 valid966) (.one 971 p971 valid971))) (.join 980 (.join 978 (.one 974 p974 valid974) (.one 978 p978 valid978)) (.join 985 (.one 980 p980 valid980) (.one 985 p985 valid985)))))))

end Borcea.LowDegreeCover.CachedOrdinary13
