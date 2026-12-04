import Proofs.X25519Invert.X86RoundControl

namespace Crypto.X25519.Invert.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move move_effect)

private theorem shiftImmediate_keeps (s : Cpu) (live : s.ms = none) (r : GPR) (held : r ≠ .rax) :
    (step selectLimb s).regs.get r = s.regs.get r := by
  simp (config := {decide := true}) [selectLimb, step, Cpu.stopped, live, Op.lockIllegal, Flags.shiftCount,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
    Value.trunc_q, Value.writeView_q, Regs.get_set_ne, Ne.symm held]

private theorem shiftCL_keeps (s : Cpu) (live : s.ms = none) (r : GPR) (held : r ≠ .rax) :
    (step shiftByCL s).regs.get r = s.regs.get r := by
  by_cases zero : Flags.shiftCount .q ((Value.trunc .b (s.regs.get .rcx)).setWidth 8) = 0 <;>
    simp (config := {decide := true}) [shiftByCL, step, Cpu.stopped, live, Op.lockIllegal,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      Value.trunc_q, Value.writeView_q, Regs.get_set_ne, Ne.symm held, zero]

private theorem test_regs (s : Cpu) (live : s.ms = none) : (step testLowBit s).regs = s.regs := by
  simp [testLowBit, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.readOperand, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit]

private theorem jcc_regs (s : Cpu) (cc : Cc) (disp : Val) (live : s.ms = none) :
    (step ⟨.jcc cc disp, 2⟩ s).regs = s.regs := by
  by_cases taken : cc.eval s.flags = true <;> by_cases target : canonical (s.rip + 2#64 + disp) = true <;>
    simp [step, Op.lockIllegal, Cpu.stopped, live, Cpu.setRipChecked, Cpu.halt, Cpu.setRip, taken, target]

theorem table_prefix_frame (s : Cpu) (i : Fin 255) (live : s.ms = none) (index : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (r : GPR) (notAX : r ≠ .rax) (notDX : r ≠ .rdx) (notCX : r ≠ .rcx) : (execute tablePrefix s).regs.get r = s.regs.get r := by
  let a := step (move .rax .r12) s
  let j := step selectLimb a
  let d := step tableBase j
  let l := step tableLoad d
  have moved := move_effect s .rax .r12 live
  have alive : a.ms = none := (congrArg Cpu.ms moved).trans live
  obtain ⟨_, _, keep12, _, aliveJ⟩ := select_limb_effect a alive
  have dEffect := base_effect j aliveJ
  have aliveD : d.ms = none := (congrArg Cpu.ms dEffect).trans aliveJ
  have lEffect := load_effect d aliveD
  have aliveL : l.ms = none := (congrArg Cpu.ms lEffect).trans aliveD
  have fits : Value.trunc .d (l.regs.get .r12) = l.regs.get .r12 := by
    have value : l.regs.get .r12 = BitVec.ofNat 64 i.val := by
      change (step tableLoad d).regs.get .r12 = _
      rw [lEffect, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .r12)]
      change (step tableBase j).regs.get .r12 = _
      rw [dEffect, Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .r12), keep12]
      change (step (move .rax .r12) s).regs.get .r12 = _
      rw [moved, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .r12), index]
    rw [value]
    have all : ∀ i : Fin 255, Value.trunc .d (BitVec.ofNat 64 i.val) = BitVec.ofNat 64 i.val := by decide +kernel
    exact all i
  change (step countMove l).regs.get r = _
  rw [count_effect l aliveL fits, Regs.get_set_ne _ _ _ _ notCX.symm]
  change (step tableLoad d).regs.get r = _
  rw [lEffect, Regs.get_set_ne _ _ _ _ notAX.symm]
  change (step tableBase j).regs.get r = _
  rw [dEffect, Regs.get_set_ne _ _ _ _ notDX.symm, shiftImmediate_keeps a alive r notAX]
  change (step (move .rax .r12) s).regs.get r = _
  rw [moved, Regs.get_set_ne _ _ _ _ notAX.symm]

theorem table_register (s : Cpu) (i : Fin 255) (live : s.ms = none) (index : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (r : GPR) (notAX : r ≠ .rax) (notDX : r ≠ .rdx) (notCX : r ≠ .rcx) : (execute tableCode s).regs.get r = s.regs.get r := by
  let pre := execute tablePrefix s
  let shifted := step shiftByCL pre
  let tested := step testLowBit shifted
  have preLive := (table_prefix s i live index).2.2.2.1
  have shiftLive := (shift_data pre preLive).2.2.1
  have testLive := (test_data shifted shiftLive).2.2.1
  rw [tableCode, Crypto.Poly1305.X86_64.execute_append]
  change (step ⟨.jcc .e 18#64, 2⟩ tested).regs.get r = _
  rw [jcc_regs _ _ _ testLive]
  change (step testLowBit shifted).regs.get r = _
  rw [test_regs _ shiftLive, shiftCL_keeps _ preLive r notAX]
  exact table_prefix_frame s i live index r notAX notDX notCX

theorem latch_register (s : Cpu) (live : s.ms = none) (r : GPR) (held : r ≠ .r12) :
    (execute latchCode s).regs.get r = s.regs.get r := by
  let next := step decrement s
  have dec := decrement_effect s live
  have ready : next.ms = none := (congrArg Cpu.ms dec).trans live
  change (step ⟨.jcc .ge (-72#64), 2⟩ next).regs.get r = _
  rw [jcc_regs _ _ _ ready]
  change (step decrement s).regs.get r = _
  rw [dec, Regs.get_set_ne _ _ _ _ held.symm]

end Crypto.X25519.Invert.X86_64
