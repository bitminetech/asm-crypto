import Proofs.X25519Invert.ARM64LoopValue

namespace Crypto.X25519.Invert.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (callerEnter)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.ARM64 (readWords storeWords)

def initializeBody : List Arm64.Instr := entry.drop 8

theorem split_entry : entry = callerEnter 64 ++ initializeBody := by decide +kernel

structure InitializeAccess (s : Arm64.State) : Prop where
  aligned : s.spAligned = true
  input0 : s.mem.canRead (s.readReg64 .x1) 8 = true
  input1 : s.mem.canRead (s.readReg64 .x1 + 8#64) 8 = true
  input2 : s.mem.canRead (s.readReg64 .x1 + 16#64) 8 = true
  input3 : s.mem.canRead (s.readReg64 .x1 + 24#64) 8 = true
  localSlots : ∀ i : Fin 8, s.mem.canWrite (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem initialize_body (s : Arm64.State) (access : InitializeAccess s) :
    let out := runDecoded initializeBody s
    out.mem = storeWords (storeWords s.mem s.sp (readWords s.mem (s.readReg64 .x1)))
      (s.sp + 32#64) (⟨1, 0, 0, 0⟩ : Words) ∧
    out.sp = s.sp ∧ out.readReg64 .x19 = s.readReg64 .x0 ∧ out.readReg64 .x20 = 254#64 ∧
    out.status = s.status ∧ out.pc = s.pc + 36#64 := by
  obtain ⟨align, a0, a1, a2, a3, writable⟩ := access
  unfold Arm64.State.spAligned at align
  have w0 := writable 0
  have w1 := writable 1
  have w2 := writable 2
  have w3 := writable 3
  have w4 := writable 4
  have w5 := writable 5
  have w6 := writable 6
  have w7 := writable 7
  simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.RegFile.read] at a0 a1 a2 a3
  change s.mem.canWrite (s.sp + 0#64) 8 = true at w0
  change s.mem.canWrite (s.sp + 8#64) 8 = true at w1
  change s.mem.canWrite (s.sp + 16#64) 8 = true at w2
  change s.mem.canWrite (s.sp + 24#64) 8 = true at w3
  change s.mem.canWrite (s.sp + 32#64) 8 = true at w4
  change s.mem.canWrite (s.sp + 40#64) 8 = true at w5
  change s.mem.canWrite (s.sp + 48#64) 8 = true at w6
  change s.mem.canWrite (s.sp + 56#64) 8 = true at w7
  rw [BitVec.add_zero] at w0
  simp (config := {decide := true}) [initializeBody, entry, callerEnter, Crypto.HMACSHA256.ARM64.saveCode,
    runDecoded, Crypto.X25519.Mul.ARM64.mov, Crypto.X25519.Mul.ARM64.movz, Arm64.execInstWithSvc,
    Arm64.execLdp, Arm64.execStp, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal,
    Arm64.shift64, Arm64.execMoveWide, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.Memory.writeSized,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.advancePC, Arm64.State.setMem,
    readWords, storeWords, Arm64.State.spAligned, BitVec.add_assoc, align, a0, a1, a2, a3, w0, w1, w2, w3, w4, w5, w6, w7]

end Crypto.X25519.Invert.ARM64
