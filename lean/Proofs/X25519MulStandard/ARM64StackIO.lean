import Proofs.X25519MulStandard.ARM64Reduction
import Proofs.X25519Add.ARM64Serial

namespace Crypto.X25519.Mul.Standard.ARM64


open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.X25519.Add (Word)
open Crypto.X25519.Add.ARM64 (leftWords rightWords readWords storeWords)

def StackRead (m : Arm64.Memory) (stack : Word) : Prop :=
  ∀ i : Fin 8, m.canRead (stack + BitVec.ofNat 64 (i.val * 8)) 8 = true

set_option maxRecDepth 8192 in
theorem read_product_effect (s : Arm64.State) (align : s.spAligned = true) (readable : StackRead s.mem s.sp) :
    let t := runDecoded readProduct s
    leftWords t = readWords s.mem s.sp ∧ rightWords t = readWords s.mem (s.sp + 32) ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ t.readReg64 .x2 = s.readReg64 .x2 ∧
      t.readReg64 .lr = s.readReg64 .lr ∧ t.status = s.status := by
  have h0 := readable 0
  have h1 := readable 1
  have h2 := readable 2
  have h3 := readable 3
  have h4 := readable 4
  have h5 := readable 5
  have h6 := readable 6
  have h7 := readable 7
  simp (config := {decide := true}) at h0 h1 h2 h3 h4 h5 h6 h7
  simp (config := {decide := true}) [readProduct, runDecoded, leftWords, rightWords, readWords,
    Arm64.execInstWithSvc, Arm64.execLdp, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.State.writeReg, Arm64.Memory.readSized,
    Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8,
    Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.lr, BitVec.add_assoc, align, h0, h1, h2, h3, h4, h5, h6, h7]

set_option maxRecDepth 8192 in
theorem reduction_frame (s : Arm64.State) :
    let t := runDecoded reduction s
    t.mem = s.mem ∧ t.sp = s.sp ∧ t.readReg64 .x2 = s.readReg64 .x2 ∧
      t.readReg64 .lr = s.readReg64 .lr ∧ t.status = s.status := by
  let saved (q : Nat) := decide (q = 2 ∨ q = 30)
  have regs := Crypto.AES128CTR.ARM64.decoded_register_frame saved reduction s (by decide +kernel)
  have fields :
      (runDecoded reduction s).mem = s.mem ∧ (runDecoded reduction s).sp = s.sp ∧
        (runDecoded reduction s).status = s.status := by
    simp (config := {decide := true}) [reduction, multiplyHighBy38, addLowProducts, addHighProducts,
      foldTop, foldLast, Crypto.Poly1305.ARM64.mul, Crypto.Poly1305.ARM64.mulHigh, movz, adds, adcs, Crypto.Poly1305.ARM64.adc,
      runDecoded, Arm64.execInstWithSvc, Arm64.execDataProc3, Arm64.execMoveWide, Arm64.execAddSubShift,
      Arm64.execAddSubCarry, Arm64.execCondSelect, Arm64.evalAddSub, Arm64.State.writeReg,
      Arm64.State.writeReg64, Arm64.State.setPState, Arm64.State.advancePC,
      Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8,
      Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x17]
  exact ⟨fields.1, fields.2.1, regs.regs 2 (by decide), regs.regs 30 (by decide), fields.2.2⟩

set_option maxRecDepth 8192 in
theorem exit_effect (s : Arm64.State)
    (writable : ∀ i : Fin 4, s.mem.canWrite (s.readReg64 .x2 + BitVec.ofNat 64 (i.val * 8)) 8 = true) :
    let t := runDecoded exit s
    t.mem = storeWords s.mem (s.readReg64 .x2) (leftWords s) ∧ t.sp = s.sp + 64 ∧
      t.pc = s.readReg64 .lr ∧ t.status = s.status ∧ t.readReg64 .x0 = 0 := by
  have h0 := writable 0
  have h1 := writable 1
  have h2 := writable 2
  have h3 := writable 3
  simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.RegFile.read] at h0 h1 h2 h3
  have result (x y : Word) := (Crypto.Poly1305.ARM64.addWithCarry64_word x y false).1
  simp (config := {decide := true}) [exit, stores, storeWords, runDecoded, leftWords, Arm64.execInstWithSvc,
    movz, Arm64.execMoveWide, Arm64.Reg.x0, Arm64.execStp, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.evalAddrMode, Arm64.State.writeReg, Arm64.Memory.writeSized, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.advancePC,
    Arm64.State.setMem, Arm64.State.writeReg64, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4,
    Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.lr, BitVec.add_assoc, h0, h1, h2, h3, result,
    Crypto.Poly1305.addWord_add, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.setPC]

end Crypto.X25519.Mul.Standard.ARM64
