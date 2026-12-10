import Proofs.BlsG1Neg.X86ActualCall
import Proofs.BlsFpNeg.X86StandardStatus

namespace Crypto.BlsG1Neg.X86Profiles
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFpNeg (modulus modulusWords negateWords ethlibReference)
open Crypto.BlsFpNeg.X86_64.Standard (fullCode memoryWords writeWords)
open Crypto.X86_64 (byteView)

def afterFp (accelerated : Bool) (s : Cpu) : Cpu := execute fullCode (called accelerated s)

theorem child_effect (accelerated : Bool) (base : Val) (s : Cpu)
    (pc : s.rip = base) (live : s.ms = none)
    (target : canonical (base + BitVec.ofInt 64 (childDelta accelerated)) = true)
    (resume : canonical (base + 308#64) = true)
    (constant : memoryWords (called accelerated s)
      ((base + BitVec.ofInt 64 (childDelta accelerated)) +
        BitVec.ofNat 64 Crypto.BlsFpNeg.StandardImage.x86ModulusOffset) = modulusWords)
    (valid : (memoryWords (called accelerated s) (s.regs.get .rsp - 104#64)).value < modulus)
    (apart : ∀ i : Fin 8,
      48 ≤ ((s.regs.get .rsp - 112#64) + BitVec.ofNat 64 i.val - (s.regs.get .rsi + 48#64)).toNat) :
    let input := memoryWords (called accelerated s) (s.regs.get .rsp - 104#64)
    let out := afterFp accelerated s
    byteView out.mem = writeWords (byteView (called accelerated s).mem)
      (s.regs.get .rsi + 48#64) (negateWords input) ∧
    out.ms = none ∧ out.rip = base + 308#64 ∧ out.regs.get .rsp = s.regs.get .rsp - 104#64 ∧
    out.regs.get .rax = 0#64 ∧ (negateWords input).value = ethlibReference input.bytes := by
  have pub := call_public accelerated base s pc live target
  have c : memoryWords (called accelerated s) ((called accelerated s).rip +
      BitVec.ofNat 64 Crypto.BlsFpNeg.StandardImage.x86ModulusOffset) = modulusWords := by
    rw [pub.1]; exact constant
  have v : (memoryWords (called accelerated s) ((called accelerated s).regs.get .rdi)).value < modulus := by
    rw [pub.2.1]; exact valid
  have r : canonical ((called accelerated s).mem.readSize .q ((called accelerated s).regs.get .rsp)) = true := by
    rw [pub.2.2.2.2.1]; exact resume
  have h : ∀ i : Fin 8,
      48 ≤ ((called accelerated s).regs.get .rsp + BitVec.ofNat 64 i.val -
        (called accelerated s).regs.get .rsi).toNat := by
    intro i
    rw [pub.2.2.2.1, pub.2.2.1]; exact apart i
  have result := Crypto.BlsFpNeg.X86_64.Standard.entry_serial (called accelerated s) pub.2.2.2.2.2 c v r h
  have link : (called accelerated s).mem.readSize .q (s.regs.get .rsp - 112#64) = base + 308#64 := by
    rw [← pub.2.2.2.1]
    exact pub.2.2.2.2.1
  have stack : s.regs.get .rsp - 112#64 + 8#64 = s.regs.get .rsp - 104#64 := by bv_decide
  simpa only [afterFp, pub.2.1, pub.2.2.1, pub.2.2.2.1, link, stack] using result

#print axioms child_effect
end Crypto.BlsG1Neg.X86Profiles
