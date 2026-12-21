import Proofs.KzgVerifyCellKzgProofBatch.ARMShiftLookup
import Proofs.KzgVerifyCellKzgProofBatch.PowerBounds
import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightArgs

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 5200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Shift
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def args (s : State) := runDecoded (code .args) s
def dest (s : State) := s.mem.read64 (s.sp + 56#64) + (s.readReg64 .x27 <<< 5)
def source (s : State) := s.readReg64 .x24 + (s.readReg64 .x9 <<< 11)

structure Read (s : State) : Prop where
  aligned : s.spAligned = true
  wt : s.mem.canRead (s.sp + 56#64) 8 = true

theorem args_effect (s : State) (h : Read s) :
    let t := args s
    Arrays.Keep s t ∧ t.mem = s.mem ∧
    t.pc = s.pc + 20#64 ∧ t.readReg64 .x12 = dest s ∧ t.readReg64 .x11 = source s ∧
    t.readReg64 .x27 = s.readReg64 .x27 := by
  obtain ⟨aligned,one⟩ := h
  simp [State.spAligned] at aligned
  simp (config := {decide := true}) [*,args,Arrays.Keep,runDecoded,code,dest,source,
    execInstWithSvc,execAddSubShift,execLdr,execAddSubImm,evalAddSub,addWithCarry64_add,
    shiftVal,shift64,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,RegFile.read,RegFile.write,State.advancePC,State.spAligned,BitVec.add_assoc]

theorem args_log (s : State) (h : Read s) :
    decodedEvents (code .args) s = Search.Block.record s.pc s.sp (s.pc + 20#64)
      [[],[⟨false,s.sp + 56#64,8⟩],[],[],[]] := by
  obtain ⟨aligned,one⟩ := h
  simp [State.spAligned] at aligned
  simp (config := {decide := true}) [*,decodedEvents,instructionObservation,dataAccesses,
    Search.Block.record,code,execInstWithSvc,execAddSubShift,execLdr,execAddSubImm,evalAddSub,addWithCarry64_add,
    shiftVal,shift64,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,RegFile.read,RegFile.write,State.advancePC,State.spAligned,BitVec.add_assoc]

theorem args_trace (s t : State) (r : Read s) (q : Read t) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (code .args) s = decodedEvents (code .args) t := by
  rw [args_log s r,args_log t q,pc,sp]

#print axioms args_log

#print axioms args_effect
#print axioms args_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Shift
