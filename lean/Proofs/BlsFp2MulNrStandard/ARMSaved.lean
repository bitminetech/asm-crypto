import Proofs.BlsFp2MulNrStandard.ARMTailMemory
import Proofs.ARM64.ImportedABI

namespace Crypto.BlsFp2MulNrStandard.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved)
open Crypto.HMACSHA256.ARM64 (savedRegister)

set_option maxRecDepth 10000

def spillRegisters : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 29#5, 30#5]

private theorem safe_for_upper (base : Word) (s : State) (r : BitVec 5)
    (safe : nativeSaved r.toNat = true) (notLink : r ≠ 30#5) :
    (invoke true base (setUpper s)).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  have neq (i : BitVec 5) (callerSaved : nativeSaved i.toNat = false) : r ≠ i := by
    intro same
    rw [same, callerSaved] at safe
    contradiction
  rw [invoke_reg _ _ _ _ notLink]
  simp [setUpper, State.readReg64, State.writeReg64, State.setPC, Arm64.RegFile.read, Arm64.RegFile.write,
    Reg.x0, Reg.x1, Reg.x2, neq 0#5 (by decide), neq 1#5 (by decide), neq 2#5 (by decide)]

private theorem safe_for_entry (base : Word) (s : State) (r : BitVec 5)
    (safe : nativeSaved r.toNat = true) (notSpilled : r ∉ spillRegisters) :
    (startLow base s).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  simp only [spillRegisters, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, and_true, not_or] at notSpilled
  have neq (i : BitVec 5) (callerSaved : nativeSaved i.toNat = false) : r ≠ i := by
    intro same
    rw [same, callerSaved] at safe
    contradiction
  rw [startLow, invoke_reg _ _ _ _ notSpilled.2.2.2.2.2]
  simp [entered, reserved, State.readReg64, State.writeReg64, State.setPC, State.setMem,
    Arm64.RegFile.read, Arm64.RegFile.write, Reg.x19, Reg.x20, Reg.x21, Reg.x29, Reg.x1, Reg.x2,
    neq 1#5 (by decide), neq 2#5 (by decide), notSpilled.1, notSpilled.2.1, notSpilled.2.2.1, notSpilled.2.2.2.2.1]

private theorem saved_registers (s t : State)
    (words : ∀ i : Fin 6, t.mem.read64 (t.sp + BitVec.ofNat 64 (8 * i.val)) =
      s.readReg64 (savedRegister i.val))
    (others : ∀ r : BitVec 5, nativeSaved r.toNat = true → r ∉ spillRegisters →
      t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) :
    ∀ r : BitVec 5, nativeSaved r.toNat = true →
      (returned t).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  intro r platform
  by_cases stored : r ∈ spillRegisters
  · simp only [spillRegisters, List.mem_cons, List.not_mem_nil, or_false] at stored
    rcases stored with h | h | h | h | h | h <;> subst r
    · simpa (config := {decide := true}) [returned, savedRegister, State.readReg64, State.writeReg64, State.setPC,
        RegFile.read, RegFile.write, Reg.x19, Reg.x20, Reg.x21, Reg.x22, Reg.x29, Reg.lr] using words 2
    · simpa (config := {decide := true}) [returned, savedRegister, State.readReg64, State.writeReg64, State.setPC,
        RegFile.read, RegFile.write, Reg.x19, Reg.x20, Reg.x21, Reg.x22, Reg.x29, Reg.lr] using words 3
    · simpa (config := {decide := true}) [returned, savedRegister, State.readReg64, State.writeReg64, State.setPC,
        RegFile.read, RegFile.write, Reg.x19, Reg.x20, Reg.x21, Reg.x22, Reg.x29, Reg.lr] using words 4
    · simpa (config := {decide := true}) [returned, savedRegister, State.readReg64, State.writeReg64, State.setPC,
        RegFile.read, RegFile.write, Reg.x19, Reg.x20, Reg.x21, Reg.x22, Reg.x29, Reg.lr] using words 5
    · simpa (config := {decide := true}) [returned, savedRegister, State.readReg64, State.writeReg64, State.setPC,
        RegFile.read, RegFile.write, Reg.x19, Reg.x20, Reg.x21, Reg.x22, Reg.x29, Reg.lr] using words 0
    · simpa (config := {decide := true}) [returned, savedRegister, State.readReg64, State.writeReg64, State.setPC,
        RegFile.read, RegFile.write, Reg.x19, Reg.x20, Reg.x21, Reg.x22, Reg.x29, Reg.lr] using words 1
  · have notEqual := stored
    simp only [spillRegisters, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, and_true, not_or] at notEqual
    simpa [returned, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write,
      Reg.x19, Reg.x20, Reg.x21, Reg.x22, Reg.x29, Reg.lr, notEqual.1, notEqual.2.1, notEqual.2.2.1,
      notEqual.2.2.2.1, notEqual.2.2.2.2.1, notEqual.2.2.2.2.2] using others r platform stored

private theorem scalar_frame (base : Word) {s mid out : State}
    (lower : RegisterFrame nativeSaved (startLow base s) mid)
    (upper : RegisterFrame nativeSaved (invoke true base (setUpper mid)) out) :
    (returned out).vregs = s.vregs ∧ (returned out).fpsr = s.fpsr ∧
      (returned out).tpidrEl0 = s.tpidrEl0 := by
  have epilogue : (returned out).vregs = out.vregs ∧ (returned out).fpsr = out.fpsr ∧
      (returned out).tpidrEl0 = out.tpidrEl0 := ⟨rfl, rfl, rfl⟩
  have middle : (invoke true base (setUpper mid)).vregs = mid.vregs ∧
      (invoke true base (setUpper mid)).fpsr = mid.fpsr ∧
      (invoke true base (setUpper mid)).tpidrEl0 = mid.tpidrEl0 := ⟨rfl, rfl, rfl⟩
  exact ⟨epilogue.1.trans (upper.vectors.trans (middle.1.trans lower.vectors)),
    epilogue.2.1.trans (upper.fpsr.trans (middle.2.1.trans lower.fpsr)),
    epilogue.2.2.trans (upper.threadPointer.trans (middle.2.2.trans lower.threadPointer))⟩

theorem preserved {base : Word} (c : Call base)
    (low : Ready c false (startLow base c.cpu)) (high : Ready c true (startHigh base c.cpu)) :
    RegisterFrame nativeSaved c.cpu (finish base c.cpu) := by
  have lo := (child_effect low).saved
  have hi := (sum_effect high).saved
  have globals := scalar_frame base lo hi
  refine ⟨saved_registers _ _ (saved_word c low high) ?_, globals.1, globals.2.1, globals.2.2⟩
  intro r saved notSpilled
  have notLink : r ≠ 30#5 := by intro same; exact notSpilled (by simp [spillRegisters, same])
  exact (hi.regs r saved).trans ((safe_for_upper _ _ r saved notLink).trans
    ((lo.regs r saved).trans (safe_for_entry _ _ r saved notSpilled)))

end Crypto.BlsFp2MulNrStandard.ARM64
