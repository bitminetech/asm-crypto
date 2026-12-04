import Proofs.X25519Invert.ARM64Initialization

namespace Crypto.X25519.Invert.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (callerLeave)
open Crypto.X25519.Add.ARM64 (readWords storeWords)

def finishBody : List Arm64.Instr := finish.take 4

theorem split_finish : finish = finishBody ++ callerLeave 64 := by decide +kernel

structure FinishAccess (s : Arm64.State) : Prop where
  aligned : s.spAligned = true
  accumulator : ∀ i : Fin 4, s.mem.canRead (s.sp + 32#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  output : ∀ i : Fin 4, s.mem.canWrite (s.readReg64 .x19 + BitVec.ofNat 64 (8 * i.val)) 8 = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem finish_body (s : Arm64.State) (access : FinishAccess s) :
    let out := runDecoded finishBody s
    out.mem = storeWords s.mem (s.readReg64 .x19) (accumulator s) ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 16#64 := by
  obtain ⟨align, readable, writable⟩ := access
  unfold Arm64.State.spAligned at align
  have r0 := readable 0
  have r1 := readable 1
  have r2 := readable 2
  have r3 := readable 3
  change s.mem.canRead (s.sp + 32#64 + 0#64) 8 = true at r0
  change s.mem.canRead (s.sp + 32#64 + 8#64) 8 = true at r1
  change s.mem.canRead (s.sp + 32#64 + 16#64) 8 = true at r2
  change s.mem.canRead (s.sp + 32#64 + 24#64) 8 = true at r3
  rw [BitVec.add_zero] at r0
  rw [BitVec.add_assoc] at r1 r2 r3
  change s.mem.canRead (s.sp + 40#64) 8 = true at r1
  change s.mem.canRead (s.sp + 48#64) 8 = true at r2
  change s.mem.canRead (s.sp + 56#64) 8 = true at r3
  have w0 := writable 0
  have w1 := writable 1
  have w2 := writable 2
  have w3 := writable 3
  change s.mem.canWrite (s.readReg64 .x19 + 0#64) 8 = true at w0
  change s.mem.canWrite (s.readReg64 .x19 + 8#64) 8 = true at w1
  change s.mem.canWrite (s.readReg64 .x19 + 16#64) 8 = true at w2
  change s.mem.canWrite (s.readReg64 .x19 + 24#64) 8 = true at w3
  rw [BitVec.add_zero] at w0
  simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.RegFile.read] at w0 w1 w2 w3
  simp (config := {decide := true}) [finishBody, finish, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLdp, Arm64.execStp, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.Memory.writeSized,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.advancePC, Arm64.State.setMem,
    accumulator, readWords, storeWords, Arm64.State.spAligned, BitVec.add_assoc, align,
    r0, r1, r2, r3, w0, w1, w2, w3]

end Crypto.X25519.Invert.ARM64
