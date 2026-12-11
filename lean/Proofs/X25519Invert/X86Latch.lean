import Proofs.X25519Invert.X86Call

namespace Crypto.X25519.Invert.X86_64

open X86

def decrement : Instr := ⟨.bin .sub .q (.reg .r12) (.imm 1), 4⟩

def continueRound : Instr := ⟨.jcc .ge (-109#64), 2⟩

theorem latch_decodes : decodeAt 0xa5 = some decrement ∧ decodeAt 0xa9 = some continueRound := by
  decide +kernel

theorem decrement_effect (s : Cpu) (live : s.ms = none) :
    step decrement s = {s with
      regs := s.regs.set .r12 (s.regs.get .r12 - 1#64)
      flags := Flags.sub .q (s.regs.get .r12) 1#64 s.flags
      rip := s.rip + 4#64} := by
  simp [decrement, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Value.writeView, Flags.subResult]

set_option maxRecDepth 8192 in
private theorem counter_flag (i : Fin 255) (flags : Flags) :
    Cc.ge.eval (Flags.sub .q (BitVec.ofNat 64 i.val) 1#64 flags) = decide (0 < i.val) := by
  have checked : ∀ j : Fin 255, Cc.ge.eval (Flags.sub .q (BitVec.ofNat 64 j.val) 1#64 default) =
      decide (0 < j.val) := by decide +kernel
  exact checked i

theorem latch_effect (s : Cpu) (i : Fin 255)
    (live : s.ms = none) (counter : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (target : canonical (s.rip - 103#64) = true) :
    let out := step continueRound (step decrement s)
    out.rip = (if 0 < i.val then s.rip - 103#64 else s.rip + 6#64) ∧
      out.regs.get .r12 = s.regs.get .r12 - 1#64 ∧ out.mem = s.mem := by
  let next := step decrement s
  have effect := decrement_effect s live
  have nextPC : next.rip = s.rip + 4#64 := congrArg Cpu.rip effect
  have nextLive : next.ms = none := (congrArg Cpu.ms effect).trans live
  have nextReg : next.regs.get .r12 = s.regs.get .r12 - 1#64 := by
    change (step decrement s).regs.get .r12 = _
    rw [effect, Regs.get_set_same]
  have nextMem : next.mem = s.mem := by
    change (step decrement s).mem = _
    rw [effect]
  have branchPC : next.rip + 2#64 + (-109#64) = s.rip - 103#64 := by
    rw [nextPC, BitVec.add_assoc, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  have flag : Cc.ge.eval next.flags = decide (0 < i.val) := by
    change Cc.ge.eval (step decrement s).flags = _
    rw [effect]
    change Cc.ge.eval (Flags.sub .q (s.regs.get .r12) 1#64 s.flags) = _
    rw [counter]
    exact counter_flag i s.flags
  change (step ⟨.jcc .ge (-109#64), 2⟩ next).rip = _ ∧
    (step ⟨.jcc .ge (-109#64), 2⟩ next).regs.get .r12 = _ ∧
    (step ⟨.jcc .ge (-109#64), 2⟩ next).mem = _
  rw [step_jcc _ _ nextLive (by intro _; rw [branchPC]; exact target)]
  refine ⟨?_, nextReg, nextMem⟩
  change (if Cc.ge.eval next.flags then next.rip + 2#64 + (-109#64) else next.rip + 2#64) = _
  rw [flag, branchPC, nextPC, BitVec.add_assoc]
  by_cases more : 0 < i.val <;> simp [more]

end Crypto.X25519.Invert.X86_64
