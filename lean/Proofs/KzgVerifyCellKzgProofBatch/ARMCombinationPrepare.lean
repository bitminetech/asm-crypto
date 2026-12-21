import Proofs.KzgVerifyCellKzgProofBatch.ARMCombinationTrace

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Combination
open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open VerifyBlobKzgProofBatch.ARM64.LinearArgs (Store store arrange prepared)
open Crypto.Poly1305.ARM64 (run_append)

def args (k : Linear) (s : State) := runDecoded (code k) s

theorem backStable (s : State) (g : Store s) :
    Arrays.Keep s (runDecoded (store ++ arrange) s) := by
  obtain ⟨first,second⟩ := g
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at first second
  simp (config := {decide := true}) [Arrays.Keep,runDecoded,store,arrange,move,execInstWithSvc,execStr,
    execAddSubImm,execMoveWide,execAddSubShift,evalAddSub,addWithCarry64_add,execLogicalShift,evalLogical,
    shiftVal,shift64,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,
    Memory.writeSized,State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setMem,
    RegFile.read,RegFile.write,State.advancePC,first,second,BitVec.add_assoc]

theorem effect (k : Linear) (s : State) (read : Read k s) (write : Store (runDecoded (fetch k) s)) :
    let t := args k s
    Arrays.Keep s t ∧ t.pc = s.pc + 64#64 ∧
    t.readReg64 .x0 = points s k ∧ t.readReg64 .x1 = scalars s k ∧
    t.readReg64 .x2 = word s 80 ∧ t.readReg64 .x3 = word s 80 + 8#64 ∧
    t.readReg64 .x4 = dest s k ∧
    t.mem = (s.mem.write64 (word s 80) (count s k)).write64
      (word s 80 + 8#64) (37160#64 + (count s k <<< 5)) := by
  obtain ⟨keep,loc,d,p,a,n,buf,mem⟩ := fetched k s read
  obtain ⟨r0,r1,r2,r3,r4,ret,_,_,stores⟩ := prepared (runDecoded (fetch k) s) write
  rw [args,code,List.append_assoc,run_append]
  refine ⟨keep.trans (backStable _ write),?_,r0.trans p,r1.trans a,r2.trans buf,
    r3.trans (congrArg (· + 8#64) buf),r4.trans d,?_⟩
  · rw [ret,loc,BitVec.add_assoc]; rfl
  · rw [stores,mem,buf,n]

#print axioms backStable
#print axioms effect
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Combination
