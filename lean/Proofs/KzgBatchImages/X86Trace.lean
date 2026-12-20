import Proofs.KzgBatchImages.X86Observations
import Proofs.KzgBatchImages.X86Capacity
import Proofs.KzgVerifyCellKzgProofBatch.X86Capacity

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4800000

namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64

open X86
open Crypto.Kzg.BatchImages.X86_64 (rd record)
open Crypto.HMACSHA256.X86_64 (rangeEvents localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.ChaCha20.X86_64 (fromReg)

def guardLog (s : Cpu) := record s.rip guardOps [[rd (s.regs.get .r15)],[],[],[],[]]

theorem guard_events (s : Cpu) (live : s.ms = none) :
    rangeEvents guardOps s = guardLog s := by
  simp (config := {decide := true}) [guardLog,guardOps,loadSize,scale,amount,compareSize,capacityBranch,
    record,rangeEvents,rd,localAccesses,dataAccesses,operandAccess,Ea.addr,Ea.offset,Size.bytes,fromReg,
    step,Cpu.stopped,live,Cpu.readOperand,Cpu.getReg,Cpu.writeOperand,Cpu.setReg,
    Cpu.setRip,Cpu.setFlags,Cpu.undefBit,Flags.shiftCount,Value.writeView,Value.trunc_q,
    Regs.get_set_ne,BitVec.add_assoc]

theorem guard_same (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (ptr : s.regs.get .r15 = t.regs.get .r15) :
    rangeEvents guardOps s = rangeEvents guardOps t := by
  rw [guard_events s ls, guard_events t lt, guardLog, guardLog, pc, ptr]

#print axioms guard_events
#print axioms guard_same

end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64

namespace Crypto.Kzg.BatchImages.X86_64

open X86
open Crypto.Kzg.BatchImages.X86_64 (rd record)
open Crypto.HMACSHA256.X86_64 (rangeEvents localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.ChaCha20.X86_64 (fromReg)

def guardLog (s : Cpu) (blob : Bool) := record s.rip (guardOps blob) [[],[],[],[rd (s.regs.get (if blob then .r14 else .r13))],[]]

theorem guard_events (s : Cpu) (blob : Bool) (live : s.ms = none) :
    rangeEvents (guardOps blob) s = guardLog s blob := by
  cases blob <;> simp (config := {decide := true}) [guardLog,guardOps,scale,
    record,rangeEvents,rd,localAccesses,dataAccesses,operandAccess,Ea.addr,Ea.offset,Size.bytes,fromReg,
    step,Cpu.stopped,live,Cpu.readOperand,Cpu.getReg,Cpu.writeOperand,Cpu.setReg,
    Cpu.setRip,Cpu.setFlags,Cpu.undefBit,Flags.shiftCount,Value.writeView,Value.trunc_q,
    Regs.get_set_ne,BitVec.add_assoc]

theorem guard_same (s t : Cpu) (blob : Bool) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (ptr : s.regs.get (if blob then .r14 else .r13) = t.regs.get (if blob then .r14 else .r13)) :
    rangeEvents (guardOps blob) s = rangeEvents (guardOps blob) t := by
  rw [guard_events s blob ls, guard_events t blob lt, guardLog, guardLog, pc, ptr]

#print axioms guard_events
#print axioms guard_same

end Crypto.Kzg.BatchImages.X86_64
