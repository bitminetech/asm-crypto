import Proofs.Ed25519PointMul.X86Code

namespace Crypto.Ed25519.PointMul.X86_64

open X86

set_option maxRecDepth 8192 in
private theorem counterFlags (i : Fin 256) (flags : Flags) :
    Cc.ge.eval (Flags.dec .d (BitVec.ofNat 64 i.val &&& Size.d.mask) flags) =
      decide (0 < i.val) := by
  have checked : ∀ j : Fin 256,
      Cc.ge.eval (Flags.dec .d (BitVec.ofNat 64 j.val &&& Size.d.mask) default) =
        decide (0 < j.val) := by decide +kernel
  exact checked i

set_option maxRecDepth 8192 in
private theorem counterValue (i : Fin 256) :
    Value.writeView .d (BitVec.ofNat 64 i.val)
      (Flags.subResult .d (BitVec.ofNat 64 i.val &&& Size.d.mask) 1) =
      (BitVec.ofNat 64 i.val - 1#64) &&& Size.d.mask := by
  exact (show ∀ j : Fin 256, Value.writeView .d (BitVec.ofNat 64 j.val)
      (Flags.subResult .d (BitVec.ofNat 64 j.val &&& Size.d.mask) 1) =
      (BitVec.ofNat 64 j.val - 1#64) &&& Size.d.mask by decide +kernel) i

theorem latch_effect (s : Cpu) (i : Fin 256)
    (live : s.ms = none) (counter : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (target : canonical (s.rip - 100#64) = true) :
    let out := run mulLatchCode s
    out.rip = (if 0 < i.val then s.rip - 100#64 else s.rip + 5#64) ∧
      out.regs.get .r12 = (s.regs.get .r12 - 1#64) &&& Size.d.mask ∧
      out.mem = s.mem ∧ out.regs.get .rsp = s.regs.get .rsp ∧ out.ms = none := by
  let next := step ⟨.un .dec .d (.reg .r12), 3⟩ s
  have effect := step_dec_reg .d .r12 (s := s) (len := 3) live
  have nextPC : next.rip = s.rip + 3#64 := congrArg Cpu.rip effect
  have nextLive : next.ms = none := (congrArg Cpu.ms effect).trans live
  have nextReg : next.regs.get .r12 = (s.regs.get .r12 - 1#64) &&& Size.d.mask := by
    change (step ⟨.un .dec .d (.reg .r12), 3⟩ s).regs.get .r12 = _
    rw [effect, Regs.get_set_same]
    change Value.writeView .d (s.regs.get .r12) (Flags.subResult .d (s.regs.get .r12 &&& Size.d.mask) 1) = _
    rw [counter]
    exact counterValue i
  have nextMem : next.mem = s.mem := by
    change (step ⟨.un .dec .d (.reg .r12), 3⟩ s).mem = _
    rw [effect]
  have nextSP : next.regs.get .rsp = s.regs.get .rsp := by
    change (step ⟨.un .dec .d (.reg .r12), 3⟩ s).regs.get .rsp = _
    rw [effect, Regs.get_set_ne _ _ _ _ (by decide)]
  have branchPC : next.rip + 2#64 + (-105#64) = s.rip - 100#64 := by
    rw [nextPC, BitVec.add_assoc, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  have flag : Cc.ge.eval next.flags = decide (0 < i.val) := by
    change Cc.ge.eval (step ⟨.un .dec .d (.reg .r12), 3⟩ s).flags = _
    rw [effect]
    change Cc.ge.eval (Flags.dec .d (s.regs.get .r12 &&& Size.d.mask) s.flags) = _
    rw [counter]
    exact counterFlags i s.flags
  have shape : run mulLatchCode s = step ⟨.jcc .ge (-105#64), 2⟩ next := rfl
  rw [shape, step_jcc _ _ nextLive (by intro _; rw [branchPC]; exact target)]
  refine ⟨?_, nextReg, nextMem, nextSP, nextLive⟩
  change (if Cc.ge.eval next.flags then next.rip + 2#64 + (-105#64) else next.rip + 2#64) = _
  rw [flag, branchPC, nextPC, BitVec.add_assoc]
  by_cases more : 0 < i.val <;> simp [more]

end Crypto.Ed25519.PointMul.X86_64
