import Proofs.KzgChallenge.ARMTranscriptPrefix
import Proofs.KzgChallenge.ARMBlobTrace
import Proofs.KzgChallenge.ARMCommitment

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.Challenge.ARM64.Qualified

open Arm64 (Instr State Reg)
open Crypto.ARM64.Imported (runDecoded InstructionObservation addWithCarry64_add)
open Crypto.Poly1305.ARM64 (Replay routineImage checkStraightLine fragment_replay)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite)
open Crypto.Kzg.Challenge.ARM64 (copyBlobBlock copyCommitment CopyBlockGrants BlobCopyGrants
  copyInstructions copyBlocks allowed_copy_instructions blob_copy_prefix copy_block_result)

def blobArgumentsCode : List Instr :=
  [.addSubImm .W64 .ADD .x10 .x22 56 false, movePointer .x11 .x20,
   .moveWide .W64 .MOVZ .x12 8192 0]

def blobArgumentState (s : State) : State :=
  let dest := s.writeReg64 .x10 (s.readReg64 .x22 + 56#64)
  let source := dest.writeReg64 .x11 (s.readReg64 .x20)
  let count := source.writeReg64 .x12 8192
  count.setPC (s.pc + 12#64)

theorem blob_argument_effect (s : State) :
    runDecoded blobArgumentsCode s = blobArgumentState s := by
  simp (config := {decide := true}) [blobArgumentsCode, blobArgumentState, movePointer, runDecoded,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execLogicalShift,
    Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.execMoveWide, Arm64.State.writeReg,
    Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.advancePC,
    Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x10, Arm64.Reg.x11,
    Arm64.Reg.x12, Arm64.Reg.x20, Arm64.Reg.x22, BitVec.add_assoc, addWithCarry64_add]

theorem delivery_copies (profile : Profile) :
    checkStraightLine (routineImage (chunks profile.delivery)) 112 blobArgumentsCode = true ∧
    checkStraightLine (routineImage (chunks profile.delivery)) 124 copyBlobBlock = true ∧
    checkStraightLine (routineImage (chunks profile.delivery)) 140 copyCommitment = true := by
  cases profile <;> decide +kernel

theorem probe_copies (profile : Profile) :
    checkStraightLine (routineImage (chunks profile.probe)) 112 blobArgumentsCode = true ∧
    checkStraightLine (routineImage (chunks profile.probe)) 124 copyBlobBlock = true ∧
    checkStraightLine (routineImage (chunks profile.probe)) 140 copyCommitment = true := by
  cases profile <;> decide +kernel

theorem blob_loop_fetched (profile : Profile) (base : BitVec 64) (s : State)
    (blocks done : Nat) (positive : 0 < blocks) (bound : 16 * blocks < 2 ^ 64) (fits : done ≤ blocks)
    (count : s.readReg64 .x12 = BitVec.ofNat 64 blocks) (grants : BlobCopyGrants s blocks)
    (pc : s.pc = base + 124#64)
    (loaded : ((routineImage (chunks profile.delivery)) base).CodeLoaded s.mem)
    (live : s.status = .Running) :
    ∃ trace, Replay ((routineImage (chunks profile.delivery)) base) s (copyInstructions done)
      trace (copyBlocks s done) ∧ trace.length = 4 * done := by
  induction done with
  | zero => exact ⟨[], .nil _ live, rfl⟩
  | succ done ih =>
    have earlier : done ≤ blocks := by omega
    obtain ⟨start, prefixRun, prefixLen⟩ := ih earlier
    let t := copyBlocks s done
    have prev := blob_copy_prefix s blocks done positive bound earlier count grants
    have currentPC : t.pc = base + 124#64 := by
      rw [prev.pc, if_neg (show done ≠ blocks by omega)]
      simpa using pc
    have currentCode := prefixRun.keeps_code (allowed_copy_instructions done) loaded
    have word0 : 16 * done = 8 * (2 * done) := by omega
    have word1 (p : BitVec 64) : p + BitVec.ofNat 64 (16 * done) + 8#64 =
        p + BitVec.ofNat 64 (8 * (2 * done + 1)) := by
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
      exact congrArg (fun n : Nat => p + BitVec.ofNat 64 n) (by omega)
    have ready : CopyBlockGrants t := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [prev.source, word0, prev.memory]
        exact writeWords_canRead _ _ _ _ _ _ (grants.reads _ (by omega))
      · rw [prev.source, word1, prev.memory]
        exact writeWords_canRead _ _ _ _ _ _ (grants.reads _ (by omega))
      · rw [prev.dest, word0, prev.memory, writeWords_canWrite]
        exact grants.writes _ (by omega)
      · rw [prev.dest, word1, prev.memory, writeWords_canWrite]
        exact grants.writes _ (by omega)
    have continued := (copy_block_result t ready).live.trans (prev.live.trans live)
    obtain ⟨tail, blockRun⟩ :=
      fragment_replay (delivery_copies profile).2.1 currentPC currentCode continued
    have length : tail.length = 4 := by rw [blockRun.event_count]; rfl
    exact ⟨start ++ tail, prefixRun.append blockRun, by simp [prefixLen, length, Nat.mul_succ]⟩

#print axioms blob_loop_fetched

end Crypto.Kzg.Challenge.ARM64.Qualified
