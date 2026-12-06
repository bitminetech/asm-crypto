import Proofs.Ed25519PublicKey.X86PointMulImages
import Proofs.X25519Invert.X86Latch

namespace Crypto.Ed25519.PublicKey.X86_64

open X86

set_option maxRecDepth 8192 in
private theorem counter_flag (i : Fin 256) (flags : Flags) :
    Cc.ge.eval (Flags.sub .q (BitVec.ofNat 64 i.val) 1#64 flags) = decide (0 < i.val) := by
  have checked : ∀ j : Fin 256, Cc.ge.eval (Flags.sub .q (BitVec.ofNat 64 j.val) 1#64 default) =
      decide (0 < j.val) := by decide +kernel
  exact checked i

theorem mulLatch_effect (s : Cpu) (i : Fin 256)
    (live : s.ms = none) (counter : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (target : canonical (s.rip - 101#64) = true) :
    let out := run mulLatchCode s
    out.rip = (if 0 < i.val then s.rip - 101#64 else s.rip + 6#64) ∧
      out.regs.get .r12 = s.regs.get .r12 - 1#64 ∧ out.mem = s.mem := by
  let next := step Crypto.X25519.Invert.X86_64.decrement s
  have effect := Crypto.X25519.Invert.X86_64.decrement_effect s live
  have nextPC : next.rip = s.rip + 4#64 := congrArg Cpu.rip effect
  have nextLive : next.ms = none := (congrArg Cpu.ms effect).trans live
  have nextReg : next.regs.get .r12 = s.regs.get .r12 - 1#64 := by
    change (step Crypto.X25519.Invert.X86_64.decrement s).regs.get .r12 = _
    rw [effect, Regs.get_set_same]
  have nextMem : next.mem = s.mem := by
    change (step Crypto.X25519.Invert.X86_64.decrement s).mem = _
    rw [effect]
  have branchPC : next.rip + 2#64 + (-107#64) = s.rip - 101#64 := by
    rw [nextPC, BitVec.add_assoc, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  have flag : Cc.ge.eval next.flags = decide (0 < i.val) := by
    change Cc.ge.eval (step Crypto.X25519.Invert.X86_64.decrement s).flags = _
    rw [effect]
    change Cc.ge.eval (Flags.sub .q (s.regs.get .r12) 1#64 s.flags) = _
    rw [counter]
    exact counter_flag i s.flags
  change (step ⟨.jcc .ge (-107#64), 2⟩ next).rip = _ ∧
    (step ⟨.jcc .ge (-107#64), 2⟩ next).regs.get .r12 = _ ∧
    (step ⟨.jcc .ge (-107#64), 2⟩ next).mem = _
  rw [step_jcc _ _ nextLive (by intro _; rw [branchPC]; exact target)]
  refine ⟨?_, nextReg, nextMem⟩
  change (if Cc.ge.eval next.flags then next.rip + 2#64 + (-107#64) else next.rip + 2#64) = _
  rw [flag, branchPC, nextPC, BitVec.add_assoc]
  by_cases more : 0 < i.val <;> simp [more]

end Crypto.Ed25519.PublicKey.X86_64
