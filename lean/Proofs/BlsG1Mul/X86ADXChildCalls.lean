import Proofs.BlsG1Mul.X86ADXChildArguments

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX
open X86
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def callAt (off : Nat) (delta : Int) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (delta - off - 5))),5⟩

theorem call_images :
    doubleCall = [callAt 208 Crypto.BlsG1MulProfileImage.x86ADXDoubleDelta] ∧
    addCall = [callAt 478 Crypto.BlsG1MulProfileImage.x86ADXAddDelta] ∧
    finalCall = [callAt 682 Crypto.BlsG1MulProfileImage.x86ADXAddDelta] := by decide +kernel

def called (base : Val) (off : Nat) (delta : Int) (s : Cpu) : Cpu :=
  {s with
    regs := s.regs.set .rsp (s.regs.get .rsp-8#64)
    mem := s.mem.writeSize .q (s.regs.get .rsp-8#64) (base + BitVec.ofNat 64 (off+5))
    rip := base + BitVec.ofInt 64 delta}

theorem call_effect (base : Val) (off : Nat) (delta : Int) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 off) (live : s.ms = none)
    (receiver : canonical (base + BitVec.ofInt 64 delta) = true) :
    step (callAt off delta) s = called base off delta s := by
  have address : s.rip + 5#64 + BitVec.ofInt 64 (delta-off-5) = base + BitVec.ofInt 64 delta := by
    rw [pc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofInt_natCast]
    rw [show 5#64 = BitVec.ofInt 64 5 from rfl]
    rw [← BitVec.ofInt_add, ← BitVec.ofInt_add]
    congr 2
    omega
  have back : s.rip + 5#64 = base + BitVec.ofNat 64 (off+5) := by
    rw [pc, BitVec.ofNat_add, BitVec.add_assoc]
  have safe : canonical (s.rip + 5#64 + BitVec.ofInt 64 (delta-off-5)) = true := address ▸ receiver
  rw [callAt, step_call_rel _ live safe, called, address, back]
  rfl

#print axioms call_images
#print axioms call_effect
end Crypto.BlsG1Mul.Standard.X86_64.ADX
