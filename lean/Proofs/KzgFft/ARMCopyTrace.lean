import Proofs.KzgFrInverse.ARMCopyTrace
import Proofs.KzgFft.ARMLocatePair

set_option autoImplicit false
namespace Crypto.Kzg.Fft.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
set_option linter.unusedSimpArgs false


set_option maxHeartbeats 3200000
variable {c : Context} {s t : State}

open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.BatchInverse (Stored stored_limbs)

open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock)
open Crypto.Kzg.FrInverse.ARM64 (copyPairEvents copy_events)
open Crypto.HMACSHA256.ARM64 (decodedEvents_append)

theorem copy_part (s : State) (r : ReadBlock s.mem (s.sp + 32#64)) (w : WriteBlock s.mem (lowAddress s)) :
    decodedEvents copy s = decodedEvents locate s ++
      (copyPairEvents (s.pc + 12#64) s.sp (s.sp + 32#64) (lowAddress s) ++
       copyPairEvents (s.pc + 12#64 + 8#64) s.sp (s.sp + 32#64 + 16#64) (lowAddress s + 16#64)) := by
  rw [copy_pairs,decodedEvents_append,locate_effect]
  exact congrArg (decodedEvents locate s ++ ·) (copy_events (located s) r w)

theorem copy_trace (pc : s.pc = t.pc) (sp : s.sp = t.sp) (addr : lowAddress s = lowAddress t)
    (a : ReadBlock s.mem (s.sp + 32#64)) (b : WriteBlock s.mem (lowAddress s))
    (d : ReadBlock t.mem (t.sp + 32#64)) (e : WriteBlock t.mem (lowAddress t)) :
    decodedEvents copy s = decodedEvents copy t ∧ (decodedEvents copy s).length ≤ 12 := by
  rw [copy_part s a b,copy_part t d e,pc,sp,addr]
  simp (config := {decide := true}) [locate,copyOps,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execAddSubImm,execAddSubShift,evalAddSub,State.readReg,State.writeReg,State.writeReg64,
    State.setPC,State.advancePC,copyPairEvents,pc,sp]

def scaleEvents (pc sp dst : Address) : List InstructionObservation :=
  [⟨pc,pc+4#64,sp,sp,[]⟩] ++
  [⟨pc+4#64,pc+8#64,sp,sp,[⟨false,sp,8⟩,⟨false,sp+8#64,8⟩]⟩,
   ⟨pc+8#64,pc+12#64,sp,sp,[⟨false,sp+16#64,8⟩,⟨false,sp+24#64,8⟩]⟩,
   ⟨pc+12#64,pc+16#64,sp,sp,[⟨true,dst,8⟩,⟨true,dst+8#64,8⟩]⟩,
   ⟨pc+16#64,pc+20#64,sp,sp,[⟨true,dst+16#64,8⟩,⟨true,dst+24#64,8⟩]⟩]

theorem scale_part (s : State) (aligned : s.spAligned = true)
    (r : ReadBlock s.mem s.sp) (w : WriteBlock s.mem (scaleAddress s)) :
    decodedEvents scaleCopy s = scaleEvents s.pc s.sp (scaleAddress s) := by
  unfold scaleAddress at *
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at w
  have w0 := w.first
  have w1 := w.second
  have w2 := w.third
  have w3 := w.fourth
  simp only [BitVec.add_assoc] at w0 w1 w2 w3
  unfold State.spAligned at aligned
  simp (config := {decide := true}) [scaleEvents,decodedEvents,instructionObservation,dataAccesses,scaleCopy_bytes,scaleCopyOps,runDecoded,execInstWithSvc,execLdp,
      execStp,checkAddrSPAligned,AddrMode.baseReg,checkRegSPAligned,evalAddrMode,Memory.readSized,
      Memory.writeSized,MemWidth.bytes,State.setMem,State.setPC,State.advancePC,State.readReg,
      State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.spAligned,
      execAddSubShift,evalAddSub,shiftVal,shift64,addWithCarry64_add,BitVec.add_assoc,
      r.first,r.second,r.third,r.fourth,w0,w1,w2,w3,aligned,canWrite_write64]

#print axioms scale_part
end Crypto.Kzg.Fft.ARM64
