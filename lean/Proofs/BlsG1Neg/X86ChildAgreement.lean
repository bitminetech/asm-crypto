import Proofs.BlsG1Neg.X86ActualMemory

namespace Crypto.BlsG1Neg.X86Profiles
open X86 Crypto.Baseline
open Crypto.BlsFpNeg (modulus modulusWords negateWords ethlibReference)
open Crypto.BlsFpNeg.X86_64.Standard (memoryWords writeWords)
open Crypto.X86_64 (byteView)

theorem child_agreement (accelerated : Bool) (base : Val) (s : Cpu)
    (pc : s.rip = base) (live : s.ms = none)
    (target : canonical (base + BitVec.ofInt 64 (childDelta accelerated)) = true)
    (resume : canonical (base + 308#64) = true)
    (constant : memoryWords (called accelerated s)
      ((base + BitVec.ofInt 64 (childDelta accelerated)) +
        BitVec.ofNat 64 Crypto.BlsFpNeg.StandardImage.x86ModulusOffset) = modulusWords)
    (input : memoryWords (called accelerated s) (s.regs.get .rsp - 104#64) =
      memoryWords s (s.regs.get .rdi + 48#64))
    (valid : (memoryWords s (s.regs.get .rdi + 48#64)).value < modulus)
    (apart : ∀ i : Fin 8,
      48 ≤ ((s.regs.get .rsp - 112#64) + BitVec.ofNat 64 i.val - (s.regs.get .rsi + 48#64)).toNat) :
    let original := memoryWords s (s.regs.get .rdi + 48#64)
    let out := afterFp accelerated s
    byteView out.mem = writeWords (byteView (called accelerated s).mem)
      (s.regs.get .rsi + 48#64) (negateWords original) ∧
    out.ms = none ∧ out.rip = base + 308#64 ∧ out.regs.get .rsp = s.regs.get .rsp - 104#64 ∧
    out.regs.get .rax = 0#64 ∧ (negateWords original).value = ethlibReference original.bytes := by
  have canonical : (memoryWords (called accelerated s) (s.regs.get .rsp - 104#64)).value < modulus := by
    rw [input]; exact valid
  have result := child_effect accelerated base s pc live target resume constant canonical apart
  simpa only [input] using result

#print axioms child_agreement
end Crypto.BlsG1Neg.X86Profiles
