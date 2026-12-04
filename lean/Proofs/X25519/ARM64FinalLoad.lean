import Proofs.X25519.ARM64FinalCalls
import Proofs.X25519.ARM64Reduction
import Proofs.X25519.ARM64Entry

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.X25519.Add.ARM64 (readWords)
open Crypto.Ed25519.Freeze.ARM64 (outputWords)

def loadResult : List Arm64.Instr :=
  [.ldp .W64 false .x9 .x10 (.Offset .sp 480), .ldp .W64 false .x11 .x12 (.Offset .sp 496)]

theorem result_load_decodes :
    ((instructions.drop 137).take 2).mapM Crypto.Keccak256.ARM64.decodeChunk = some loadResult := by
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem result_load_effect (s : Arm64.State) (stack : s.spAligned = true)
    (read : blockRead s.mem (s.sp + BitVec.ofNat 64 Slot.temp.offset)) :
    let out := runDecoded loadResult s
    outputWords out = readWords s.mem (s.sp + BitVec.ofNat 64 Slot.temp.offset) ∧
    out.mem = s.mem ∧ out.sp = s.sp ∧ out.pc = s.pc + 8 ∧
    out.status = s.status ∧ out.readReg64 .x20 = s.readReg64 .x20 := by
  unfold Arm64.State.spAligned at stack
  have r0 := read 0
  have r1 := read 1
  have r2 := read 2
  have r3 := read 3
  simp (config := {decide := true}) [Slot.offset, BitVec.add_assoc] at r0 r1 r2 r3
  simp (config := {decide := true}) [loadResult, outputWords, readWords, runDecoded,
    Arm64.execInstWithSvc, Arm64.execLdp, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.readSized,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.advancePC, Arm64.State.spAligned,
    Slot.offset, BitVec.add_assoc, stack, r0, r1, r2, r3]

end Crypto.X25519.Ladder.ARM64
