import Proofs.X25519.LinkedLayout
import Proofs.X25519Invert.X86Latch

namespace Crypto.X25519.Ladder.X86_64

open X86
open Crypto.X25519.Invert.X86_64 (decrement decrement_effect)

def continueRound : Instr := ⟨.jcc .ge (-578#64), 6⟩

set_option maxRecDepth 16384 in
theorem latch_decodes : decodeAt 799 = some decrement ∧ decodeAt 803 = some continueRound := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem counter_flag (i : Fin 255) (flags : Flags) :
    Cc.ge.eval (Flags.sub .q (BitVec.ofNat 64 i.val) 1#64 flags) = decide (0 < i.val) := by
  have checked : ∀ j : Fin 255, Cc.ge.eval (Flags.sub .q (BitVec.ofNat 64 j.val) 1#64 default) =
      decide (0 < j.val) := by decide +kernel
  exact checked i

theorem latch_effect (s : Cpu) (i : Fin 255)
    (live : s.ms = none) (counter : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (target : canonical (s.rip - 568#64) = true) :
    let out := step continueRound (step decrement s)
    out.rip = (if 0 < i.val then s.rip - 568#64 else s.rip + 10#64) ∧
      out.regs = s.regs.set .r12 (s.regs.get .r12 - 1#64) ∧ out.mem = s.mem ∧ out.ms = none := by
  let next := step decrement s
  have effect := decrement_effect s live
  have nextPC : next.rip = s.rip + 4#64 := congrArg Cpu.rip effect
  have nextLive : next.ms = none := (congrArg Cpu.ms effect).trans live
  have nextRegs : next.regs = _ := congrArg Cpu.regs effect
  have nextMem : next.mem = s.mem := by
    change (step decrement s).mem = _
    rw [effect]
  have branchPC : next.rip + 6#64 + (-578#64) = s.rip - 568#64 := by
    rw [nextPC, BitVec.add_assoc, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  have flag : Cc.ge.eval next.flags = decide (0 < i.val) := by
    change Cc.ge.eval (step decrement s).flags = _
    rw [effect]
    change Cc.ge.eval (Flags.sub .q (s.regs.get .r12) 1#64 s.flags) = _
    rw [counter]
    exact counter_flag i s.flags
  change (step ⟨.jcc .ge (-578#64), 6⟩ next).rip = _ ∧
    (step ⟨.jcc .ge (-578#64), 6⟩ next).regs = _ ∧
    (step ⟨.jcc .ge (-578#64), 6⟩ next).mem = _ ∧ (step ⟨.jcc .ge (-578#64), 6⟩ next).ms = _
  rw [step_jcc _ _ nextLive (by intro _; rw [branchPC]; exact target)]
  refine ⟨?_, nextRegs, nextMem, nextLive⟩
  change (if Cc.ge.eval next.flags then next.rip + 6#64 + (-578#64) else next.rip + 6#64) = _
  rw [flag, branchPC, nextPC, BitVec.add_assoc]
  by_cases more : 0 < i.val <;> simp [more]

end Crypto.X25519.Ladder.X86_64
