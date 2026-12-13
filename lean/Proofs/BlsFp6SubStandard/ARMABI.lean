import Proofs.BlsFp6SubStandard.ARMResult

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace Crypto.BlsFp6SubStandard.ARM64

open Arm64
open Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.BlsFp2SubStandard.ARM64 (spillRegisters entered reserved returned)

private theorem safe_for_entry (base : Word) (s : State) (r : BitVec 5)
    (notSpilled : r ∉ spillRegisters) :
    (start base s).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  simp only [spillRegisters, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, and_true, not_or] at notSpilled
  rw [start, invoke_reg _ _ _ _ notSpilled.2.2.2.2.2]
  simp [entered, reserved, State.readReg64, State.writeReg64, State.setPC, State.setMem,
    Arm64.RegFile.read, Arm64.RegFile.write, Reg.x19, Reg.x20, Reg.x21, Reg.x29,
    notSpilled.1, notSpilled.2.1, notSpilled.2.2.1, notSpilled.2.2.2.2.1]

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

theorem Run.abi {base : Word} {c : Call base} (r : Run c) :
    RegisterFrame nativeSaved c.cpu (returned r.high.out) := by
  refine ⟨saved_registers _ _ r.saved_word ?_, ?_, ?_, ?_⟩
  · intro reg safe notSpilled
    have notLink : reg ≠ 30#5 := fun h => notSpilled (by simp [spillRegisters, h])
    have argsSafe : reg ≠ 0#5 ∧ reg ≠ 1#5 ∧ reg ≠ 2#5 := by
      have one (n : BitVec 5) (volatile : nativeSaved n.toNat = false) : reg ≠ n := by
        intro eq
        rw [eq, volatile] at safe
        contradiction
      exact ⟨one 0 (by decide), one 1 (by decide), one 2 (by decide)⟩
    have mid_keeps (i : Fin 3) (s : State) :
        (next base i s).readReg64 (.gpr reg) = s.readReg64 (.gpr reg) :=
      (invoke_reg base _ (midState i s) reg notLink).trans (args_keeps _ s reg argsSafe)
    exact (r.high.effect.keeps.regs reg safe).trans
      ((mid_keeps 2 r.mid.out).trans ((r.mid.effect.keeps.regs reg safe).trans
        ((mid_keeps 1 r.low.out).trans ((r.low.effect.keeps.regs reg safe).trans
          (safe_for_entry base c.cpu reg notSpilled)))))
  · exact r.high.effect.keeps.vectors.trans (r.mid.effect.keeps.vectors.trans r.low.effect.keeps.vectors)
  · exact r.high.effect.keeps.fpsr.trans (r.mid.effect.keeps.fpsr.trans r.low.effect.keeps.fpsr)
  · exact r.high.effect.keeps.threadPointer.trans
      (r.mid.effect.keeps.threadPointer.trans r.low.effect.keeps.threadPointer)

end Crypto.BlsFp6SubStandard.ARM64
