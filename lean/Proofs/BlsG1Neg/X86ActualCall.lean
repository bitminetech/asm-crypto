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

#print axioms call_effect
end Crypto.BlsG1Neg.X86Profiles
