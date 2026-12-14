import Proofs.Secp256k1ModPow.X86Control

namespace Crypto.Secp256k1.ModPow.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

theorem decrement_effect (s : Cpu) (live : s.ms = none) :
    step decrement s = {s with
      regs := s.regs.set .r13 (s.regs.get .r13 - 1#64)
      flags := Flags.dec .q (s.regs.get .r13) s.flags
      rip := s.rip + 3#64} := by
  simp [decrement, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.getReg,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Flags.subResult]

private theorem continues (i : Fin 256) (flags : Flags) :
    Cc.ns.eval (Flags.dec .q (BitVec.ofNat 64 i.val) flags) = decide (0 < i.val) := by
  have checked : ∀ j : Fin 256, Cc.ns.eval (Flags.dec .q (BitVec.ofNat 64 j.val) default) =
      decide (0 < j.val) := by decide +kernel
  exact checked i

set_option maxHeartbeats 3500000 in
theorem latch_effect (s : Cpu) (i : Fin 256) (live : s.ms = none)
    (counter : s.regs.get .r13 = BitVec.ofNat 64 i.val) (target : canonical (s.rip - 106#64) = true) :
    let out := execute latch s
    out.rip = (if 0 < i.val then s.rip - 106#64 else s.rip + 5#64) ∧ out.ms = none ∧
      out.mem = s.mem ∧ out.regs.get .r13 = s.regs.get .r13 - 1#64 ∧
      ∀ r, .r13 ≠ r → out.regs.get r = s.regs.get r := by
  let next := step decrement s
  have step := decrement_effect s live
  have nextPC : next.rip = s.rip + 3#64 := congrArg Cpu.rip step
  have nextLive : next.ms = none := (congrArg Cpu.ms step).trans live
  have nextMem : next.mem = s.mem := by change (X86.step decrement s).mem = _; rw [step]
  have nextIndex : next.regs.get .r13 = s.regs.get .r13 - 1#64 := by
    change (X86.step decrement s).regs.get .r13 = _
    rw [step, Regs.get_set_same]
  have other (r : GPR) (away : .r13 ≠ r) : next.regs.get r = s.regs.get r := by
    change (X86.step decrement s).regs.get r = _
    rw [step, Regs.get_set_ne _ _ _ _ away]
  have taken : Cc.ns.eval next.flags = decide (0 < i.val) := by
    change Cc.ns.eval (X86.step decrement s).flags = _
    rw [step]
    change Cc.ns.eval (Flags.dec .q (s.regs.get .r13) s.flags) = _
    rw [counter]
    exact continues i _
  have jumpPC : next.rip + 2#64 + (-111#64) = s.rip - 106#64 := by
    rw [nextPC, BitVec.add_assoc, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  let branched := X86.step ⟨.jcc .ns (-111#64), 2⟩ next
  change branched.rip = _ ∧ branched.ms = _ ∧ branched.mem = _ ∧ branched.regs.get .r13 = _ ∧
    ∀ r, .r13 ≠ r → branched.regs.get r = s.regs.get r
  unfold branched
  rw [step_jcc _ _ nextLive (by intro _; rwa [jumpPC])]
  refine ⟨?_, nextLive, nextMem, nextIndex, other⟩
  change (if Cc.ns.eval next.flags then next.rip + 2#64 + (-111#64) else next.rip + 2#64) = _
  rw [taken, jumpPC, nextPC, BitVec.add_assoc]
  by_cases more : 0 < i.val <;> simp [more]

end Crypto.Secp256k1.ModPow.X86_64
