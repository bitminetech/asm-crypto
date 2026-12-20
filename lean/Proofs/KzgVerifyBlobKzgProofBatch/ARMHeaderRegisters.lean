import Proofs.KzgVerifyBlobKzgProofBatch.ARMTransferFrame
import Proofs.KzgVerifyBlobKzgProofBatch.CallerProgress

set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 36000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Header
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 Crypto.ARM64.Imported

theorem initial_fixed (s : State) (access : Access s) : Fixed s (initial s) := by
  obtain ⟨align,read,a,b,c⟩ := access
  constructor <;> simp (config := {decide := true}) [initial,first,buffer,runDecoded,
    execInstWithSvc,execMoveWide,execDataProc3,execAddSubImm,evalAddSub,execLdr,execStp,
    execStr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.writeReg,State.readReg,State.readReg64,State.writeReg64,
    State.advancePC,State.setMem,RegFile.read,RegFile.write,State.spAligned,
    addWithCarry64_add,BitVec.add_assoc] at align read a b c ⊢ <;>
      simp [align,read,a,b,c,BitVec.add_assoc]

theorem domain_fixed (s : State) (access : Literal s) : Fixed s (runDecoded domain s) := by
  obtain ⟨rd,rd',_,_,a,b,c,d⟩ := access
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at a b c d
  constructor <;> simp (config := {decide := true}) [domain,runDecoded,execInstWithSvc,
    execMoveWide,execDataProc1,execLdp,execStp,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,Memory.writeSized,State.writeReg,State.readReg,
    State.readReg64,State.writeReg64,State.advancePC,State.setMem,RegFile.read,RegFile.write,
    rd,rd',a,b,c,d,BitVec.add_assoc]

theorem reset_fixed (s : State) : Fixed s (runDecoded reset s) := by
  constructor <;> rfl

theorem Entry.fixed {s : State} {r : Crypto.Baseline.Region} {n cap : Nat}
    (h : Entry s r n) (ready : Crypto.Kzg.BatchImages.Workspace.Ready r cap n) :
    Fixed s (out s) := by
  exact ((initial_fixed s h.access).trans (domain_fixed _ (h.literal ready))).trans (reset_fixed _)

#print axioms initial_fixed
#print axioms domain_fixed
#print axioms reset_fixed
#print axioms Entry.fixed
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Header
