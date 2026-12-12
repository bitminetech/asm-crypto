import Proofs.Ed25519Hash.X86Wrapper
import Proofs.HMACSHA256.X86Return

namespace Crypto.Ed25519.Hash.X86_64

open X86
open Crypto.HMACSHA256.X86_64 (release_step pop_step releaseFrame restoreSlot popInstruction)

def savedMemory (s : Cpu) : Mem :=
  ((s.mem.writeSize .q (s.regs.get .rsp - 8#64) (s.regs.get .rbx)).writeSize .q
    (s.regs.get .rsp - 16#64) (s.regs.get .rbp))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem enter_effect (s : Cpu) (live : s.ms = none) :
    let out := run wrapperEnter s
    out.ms = none ∧ out.rip = s.rip + 9#64 ∧
      out.regs = s.regs.set .rsp (s.regs.get .rsp - 328#64) ∧ out.mem = savedMemory s := by
  simp (config := {decide := true}) [wrapperEnter, savedMemory, step, Cpu.stopped, live,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Cpu.push, Cpu.writeMem,
    Value.writeView, Value.trunc_q, Regs.set_set_same, Regs.get_set_same, Regs.get_set_ne,
    BitVec.add_assoc, BitVec.sub_sub, Cpu.setFlags, Flags.subResult]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency true in
theorem return_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp + 328#64)) = true) :
    let out := run wrapperReturn s
    out.ms = none ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp + 328#64) ∧
      out.regs.get .rsp = s.regs.get .rsp + 336#64 ∧
      out.regs.get .rbx = s.mem.readSize .q (s.regs.get .rsp + 320#64) ∧
      out.regs.get .rbp = s.mem.readSize .q (s.regs.get .rsp + 312#64) ∧
      (∀ r : GPR, r ≠ .rsp → r ≠ .rbx → r ≠ .rbp → out.regs.get r = s.regs.get r) ∧
      out.mem = s.mem := by
  have code : wrapperReturn =
      [⟨.bin .add .q (.reg .rsp) (.imm 312#64), 7⟩, popInstruction (.rbp, 1),
        popInstruction (.rbx, 1), ⟨.ret, 1⟩] := rfl
  let u := releaseFrame s 312#64 7
  let v := restoreSlot u (.rbp, 1)
  let w := restoreSlot v (.rbx, 1)
  have active : w.ms = none := live
  have pc : w.mem.readSize .q (w.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp + 328#64) := by
    simp (config := {decide := true}) [w, v, u, releaseFrame, restoreSlot, BitVec.add_assoc]
  have ret : step ⟨.ret, 1⟩ w = { w with regs := w.regs.set .rsp (w.regs.get .rsp + 8#64), rip := w.mem.readSize .q (w.regs.get .rsp) } := by
    have allowed : canonical (w.mem.readSize .q (w.regs.get .rsp)) = true := by rw [pc]; exact target
    simp [step, Cpu.stopped, active, Cpu.readMem, Cpu.setReg, Value.writeView, allowed]
  have effect : run wrapperReturn s = step ⟨.ret, 1⟩ w := by
    rw [code]
    change step ⟨.ret, 1⟩ (step (popInstruction (.rbx, 1))
      (step (popInstruction (.rbp, 1)) (step ⟨.bin .add .q (.reg .rsp) (.imm 312#64), 7⟩ s))) = _
    rw [release_step _ _ _ live, pop_step u _ (show u.ms = none from live), pop_step v _ (show v.ms = none from live)]
  simp only [effect, ret, active, pc, true_and]
  constructor
  · simp (config := {decide := true}) [w, v, u, releaseFrame, restoreSlot, BitVec.add_assoc]
  constructor
  · simp (config := {decide := true}) [w, v, u, releaseFrame, restoreSlot, BitVec.add_assoc]
  constructor
  · simp (config := {decide := true}) [w, v, u, releaseFrame, restoreSlot, BitVec.add_assoc]
  constructor
  · intro r rs rb rp
    simp (config := {decide := true}) [w, v, u, releaseFrame, restoreSlot, Regs.get_set_ne, Ne.symm rs, Ne.symm rb, Ne.symm rp]
  · rfl

end Crypto.Ed25519.Hash.X86_64
