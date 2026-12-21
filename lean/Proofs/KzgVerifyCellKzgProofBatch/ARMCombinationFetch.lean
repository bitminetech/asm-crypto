import Proofs.KzgVerifyCellKzgProofBatch.LinearSpace
import Proofs.KzgVerifyCellKzgProofBatch.ARMCombinationOps

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Combination
open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open VerifyBlobKzgProofBatch.ARM64.LinearArgs (Store store arrange prepared)

def word (s : State) (i : BitVec 64) := s.mem.read64 (s.sp + i)

def points (s : State) : Linear → BitVec 64
  | .proofs | .scaled => word s 24
  | .commitments => word s 16
  | .interpolant => s.readReg64 .x19 + 589824#64

def scalars (s : State) : Linear → BitVec 64
  | .proofs => word s 40
  | .commitments => word s 48
  | .interpolant => s.readReg64 .x28
  | .scaled => word s 64

def dest (s : State) (k : Linear) :=
  s.readReg64 .x24 + BitVec.ofNat 64 k.result

def count (s : State) : Linear → BitVec 64
  | .proofs | .scaled => s.readReg64 .x26
  | .commitments => word s 88
  | .interpolant => 64

structure Read (k : Linear) (s : State) : Prop where
  align : s.spAligned = true
  buffer : s.mem.canRead (s.sp + 80#64) 8 = true
  parts : match k with
    | .proofs => s.mem.canRead (s.sp + 24#64) 8 = true ∧ s.mem.canRead (s.sp + 40#64) 8 = true
    | .commitments => s.mem.canRead (s.sp + 16#64) 8 = true ∧
        s.mem.canRead (s.sp + 48#64) 8 = true ∧ s.mem.canRead (s.sp + 88#64) 8 = true
    | .interpolant => True
    | .scaled => s.mem.canRead (s.sp + 24#64) 8 = true ∧ s.mem.canRead (s.sp + 64#64) 8 = true

theorem fetched (k : Linear) (s : State) (g : Read k s) :
    let t := runDecoded (fetch k) s
    Arrays.Keep s t ∧ t.pc = s.pc + 24#64 ∧
    t.readReg64 .x0 = dest s k ∧ t.readReg64 .x1 = points s k ∧
    t.readReg64 .x2 = scalars s k ∧ t.readReg64 .x3 = count s k ∧
    t.readReg64 .x4 = word s 80 ∧
    t.mem = s.mem := by
  obtain ⟨align,buf,parts⟩ := g
  simp [State.spAligned] at align
  cases k
  all_goals dsimp only at parts
  all_goals try obtain ⟨pa,rest⟩ := parts
  all_goals try obtain ⟨pb,pp⟩ := rest
  all_goals
    simp (config := {decide := true}) [*,runDecoded,fetch,move,execInstWithSvc,execLdr,
      execAddSubImm,execMoveWide,evalAddSub,addWithCarry64_add,execLogicalShift,evalLogical,
      shiftVal,shift64,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
      MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,State.readReg64,
      State.writeReg64,RegFile.read,RegFile.write,State.advancePC,State.spAligned,
      points,scalars,dest,count,word,gap,Linear.result,Arrays.Keep,BitVec.add_assoc]

#print axioms fetched
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Combination
