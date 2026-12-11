import Proofs.BlsG1InSubgroup.RISCVProductProbe
import Proofs.BlsG1InSubgroup.RISCVWrapperPublic
import Proofs.BlsG1InSubgroup.RISCVArithmeticBlock

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.AES128CTR.RISCV64 (Op observations runDecoded publicPath public_path public_fragment public_final_fetch)
open Crypto.Poly1305.RISCV64 (execute scalar)
open Crypto.BlsG1Double.RISCV64 (loop testCycle)

set_option maxRecDepth 20000
set_option maxHeartbeats 5500000

attribute [local irreducible] observations runDecoded Probe.scanned loop execute

def productEvents (s : CPU) : List (List Access) :=
  observations (Probe.productZ.args.map .core) s ++
    loopObservations testCycle (execute Probe.productZ.args s) 6 ++
    observations productMarker (Probe.productZ.scanned s)

def compareEvents (s : CPU) : List (List Access) :=
  let ready := execute compareArgs s
  observations (compareArgs.map .core) s ++
    (loopObservations compareCycle ready 6 ++ observations compareMarker (loop compareCycle 6 ready))

def finishEvents (s : CPU) : List (List Access) :=
  let scanned := Probe.sum.scanned s
  (observations (Probe.sum.args.map .core) s ++ loopObservations testCycle (execute Probe.sum.args s) 6) ++
    (observations (wrapperSpan 107 5) scanned ++ observations (wrapperSpan 112 15) (runDecoded (wrapperSpan 107 5) scanned))

theorem product_events_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    productEvents s = productEvents t := by
  have address : Probe.productZ.address s = Probe.productZ.address t := by
    change s.reg 2#5 + 96#64 = t.reg 2#5 + 96#64
    rw [sp]
  have scannedPC : (Probe.productZ.scanned s).pc = (Probe.productZ.scanned t).pc := by
    rw [(Probe.productZ.scan_result s).2.1,(Probe.productZ.scan_result t).2.1,pc]
  have marker := (public_path (s := Probe.productZ.scanned s) (t := Probe.productZ.scanned t)
    (show publicPath productMarker [] = some [] by decide +kernel)
    ⟨scannedPC, fun _ h => False.elim (List.not_mem_nil h)⟩).1
  exact congrArg₂ List.append (probe_public .productZ pc address) marker

theorem compare_events_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    compareEvents s = compareEvents t := by
  let ss := execute compareArgs s
  let tt := execute compareArgs t
  have es : CompareSetup s ss := compare_setup s
  have et : CompareSetup t tt := compare_setup t
  have hpc : ss.pc = tt.pc := by rw [es.pc,et.pc,pc]
  have left : ss.reg 29#5 = tt.reg 29#5 := by rw [es.left,et.left,sp]
  have right : ss.reg 30#5 = tt.reg 30#5 := by rw [es.right,et.right,sp]
  have scan := compare_loop_public hpc left right es.count et.count 6 (by decide)
  have start := (public_path (s := s) (t := t)
    (show publicPath (compareArgs.map .core) [] = some [] by decide +kernel)
    ⟨pc,fun _ h => False.elim (List.not_mem_nil h)⟩).1
  have scannedPC : (loop compareCycle 6 ss).pc = (loop compareCycle 6 tt).pc := by
    rw [(compare_loop ss es.count 6 (by decide)).pc,(compare_loop tt et.count 6 (by decide)).pc,hpc]
  have marker := (public_path (s := loop compareCycle 6 ss) (t := loop compareCycle 6 tt)
    (show publicPath compareMarker [] = some [] by decide +kernel)
    ⟨scannedPC, fun _ h => False.elim (List.not_mem_nil h)⟩).1
  exact congrArg₂ List.append start (congrArg₂ List.append scan marker)

theorem finish_events_public {s t : CPU} (pc : s.pc = t.pc)
    (sp : s.reg 2#5 = t.reg 2#5) (dst : s.reg 18#5 = t.reg 18#5) :
    finishEvents s = finishEvents t := by
  let ss := Probe.sum.scanned s
  let tt := Probe.sum.scanned t
  have address : Probe.sum.address s = Probe.sum.address t := by
    change s.reg 2#5 + 144#64 = t.reg 2#5 + 144#64
    rw [sp]
  have scannedPC : ss.pc = tt.pc := by
    rw [(Probe.sum.scan_result s).2.1,(Probe.sum.scan_result t).2.1,pc]
  have check : (publicPath (wrapperSpan 107 5) [2#5,18#5]).any
      (fun after => ([2#5] : List Reg).all after.contains) = true := by decide +kernel
  obtain ⟨stores, afterPC, afterSP⟩ := public_fragment (s := ss) (t := tt) check
    ⟨scannedPC,by
      intro r held
      have rr : r = 2#5 ∨ r = 18#5 := by simpa using held
      have h : r ∈ wrapperRetained := by rcases rr with rfl | rfl <;> decide
      rw [show ss.reg r = s.reg r from Probe.sum.retains s r h,
        show tt.reg r = t.reg r from Probe.sum.retains t r h]
      rcases rr with rfl | rfl <;> assumption⟩
  let front := (wrapperSpan 112 15).take 14
  let last : Op := .core (scalar .ret 2)
  have parts : wrapperSpan 112 15 = front ++ [last] := by decide +kernel
  have release : observations (wrapperSpan 112 15) (runDecoded (wrapperSpan 107 5) ss) =
      observations (wrapperSpan 112 15) (runDecoded (wrapperSpan 107 5) tt) := by
    rw [parts]
    exact public_final_fetch (known := [2#5]) (by decide +kernel) ⟨afterPC,afterSP⟩ (fun _ => rfl)
  exact congrArg₂ List.append (probe_public .sum pc address) (congrArg₂ List.append stores release)

def comparisonEvents (base : Addr) (s : CPU) : List (List Access) :=
  productEvents {s with pc := base + 92#64} ++
    (blockEvents base s [0,1,2,3,4] ++
      (compareEvents {s with pc := base + 180#64} ++
        (blockEvents base s [5,6,7,8,9] ++ finishEvents {s with pc := base + 280#64})))

theorem comparison_events_public {base : Addr} {s t : CPU}
    (sp : s.reg 2#5 = t.reg 2#5) (point : s.reg 9#5 = t.reg 9#5) (dst : s.reg 18#5 = t.reg 18#5) :
    comparisonEvents base s = comparisonEvents base t := by
  unfold comparisonEvents
  rw [product_events_public (s := {s with pc := base + 92#64}) (t := {t with pc := base + 92#64}) rfl sp,
    block_events_public _ sp point, compare_events_public (s := {s with pc := base + 180#64}) (t := {t with pc := base + 180#64}) rfl sp,
    block_events_public _ sp point, finish_events_public (s := {s with pc := base + 280#64}) (t := {t with pc := base + 280#64}) rfl sp dst]

#print axioms comparison_events_public

end Crypto.BlsG1InSubgroup.RISCV64
