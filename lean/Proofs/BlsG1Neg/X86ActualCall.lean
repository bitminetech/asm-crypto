import Proofs.BlsG1Neg.X86ActualReturn

namespace Crypto.BlsG1Neg.X86Profiles
open X86

def called (accelerated : Bool) (s : Cpu) : Cpu := step (callInstr accelerated) (prepared s)

theorem call_effect (accelerated : Bool) (base : Val) (s : Cpu)
    (pc : s.rip = base) (live : s.ms = none)
    (target : canonical (base + BitVec.ofInt 64 (childDelta accelerated)) = true) :
    called accelerated s = {(prepared s) with
      mem := (prepared s).mem.writeSize .q ((prepared s).regs.get .rsp - 8#64) (base + 308#64)
      regs := (prepared s).regs.set .rsp ((prepared s).regs.get .rsp - 8#64)
      rip := base + BitVec.ofInt 64 (childDelta accelerated)} := by
  have pre := prefix_public s live
  have site : (prepared s).rip = base + 303#64 := by rw [pre.2.2.2.1, pc]
  have destination : (prepared s).rip + 5#64 +
      BitVec.ofInt 64 (childDelta accelerated - (callOffset + 5)) =
      base + BitVec.ofInt 64 (childDelta accelerated) := by
    rw [site]
    exact call_target accelerated base
  unfold called callInstr
  rw [step_call_rel _ pre.2.2.2.2 (by rw [destination]; exact target), destination, site]
  simp [BitVec.add_assoc]

theorem call_public (accelerated : Bool) (base : Val) (s : Cpu)
    (pc : s.rip = base) (live : s.ms = none)
    (target : canonical (base + BitVec.ofInt 64 (childDelta accelerated)) = true) :
    (called accelerated s).rip = base + BitVec.ofInt 64 (childDelta accelerated) ∧
    (called accelerated s).regs.get .rdi = s.regs.get .rsp - 104#64 ∧
    (called accelerated s).regs.get .rsi = s.regs.get .rsi + 48#64 ∧
    (called accelerated s).regs.get .rsp = s.regs.get .rsp - 112#64 ∧
    (called accelerated s).mem.readSize .q ((called accelerated s).regs.get .rsp) = base + 308#64 ∧
    (called accelerated s).ms = none := by
  have pre := prefix_public s live
  rw [call_effect accelerated base s pc live target]
  simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne,
    pre.1, pre.2.1, pre.2.2.1, pre.2.2.2.2, BitVec.sub_sub, Crypto.X86_64.read64_write64]

#print axioms call_public
#print axioms call_effect
end Crypto.BlsG1Neg.X86Profiles
