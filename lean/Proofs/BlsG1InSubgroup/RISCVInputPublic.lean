import Proofs.BlsG1InSubgroup.RISCVEntryContext
import Proofs.BlsG1InSubgroup.RISCVWrapperPublic

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.AES128CTR.RISCV64 (observations runDecoded publicPath public_path public_fragment)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

attribute [local irreducible] runDecoded observations Probe.scanned

theorem input_events_public {s t : CPU} (pc : s.pc = t.pc)
    (sp : s.reg 2#5 = t.reg 2#5) (input : s.reg 10#5 = t.reg 10#5) :
    inputEvents s = inputEvents t := by
  let ss := runDecoded (wrapperSpan 0 16) s
  let tt := runDecoded (wrapperSpan 0 16) t
  have checked : (publicPath (wrapperSpan 0 16) [2#5]).any
      (fun after => ([] : List Reg).all after.contains) = true := by decide +kernel
  have head := (public_fragment (s := s) (t := t) checked ⟨pc,by
    intro r hr
    have eq : r = 2#5 := by simpa using hr
    rw [eq,sp]⟩).1
  have es : CaptureEffect s ss := capture_effect s
  have et : CaptureEffect t tt := capture_effect t
  have capturePC : ss.pc = tt.pc := by rw [es.pc,et.pc,pc]
  have pointer : Probe.inputZ.address ss = Probe.inputZ.address tt := by
    change ss.reg 9#5 + 96#64 = tt.reg 9#5 + 96#64
    rw [es.point,et.point,input]
  have probe := probe_public .inputZ capturePC pointer
  have probePC : (Probe.inputZ.scanned ss).pc = (Probe.inputZ.scanned tt).pc := by
    rw [(Probe.inputZ.scan_result ss).2.1,(Probe.inputZ.scan_result tt).2.1,capturePC]
  have mark := (public_path (s := Probe.inputZ.scanned ss) (t := Probe.inputZ.scanned tt)
    (show publicPath inputMarker [] = some [] from by decide +kernel)
    ⟨probePC, fun _ h => False.elim (List.not_mem_nil h)⟩).1
  exact congrArg₂ List.append (congrArg₂ List.append head probe) mark

#print axioms input_events_public

end Crypto.BlsG1InSubgroup.RISCV64
