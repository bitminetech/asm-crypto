import Proofs.BlsMillerLoop.X86Code
import Proofs.BlsMillerLoop.Counters
import Proofs.X25519Invert.X86ExponentBranch

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsFp12CyclotomicPow.X86_64 (shiftExponent lowBit)
open X86
open Crypto.X25519.Invert.X86_64 (shift_data test_data)

def skipMultiply : Instr := ⟨.jcc .e 91#64, 2⟩

theorem exponent_branch (s : Cpu) (i : Fin 64) (word : Val) (live : s.ms = none)
    (counter : s.regs.get .rcx = BitVec.ofNat 64 i.val) (exponent : s.regs.get .rax = word)
    (canonicalTarget : canonical (s.rip + 98#64) = true) :
    let out := X86.step skipMultiply (X86.step lowBit (X86.step shiftExponent s))
    out.rip = (if word.getLsbD i.val then s.rip + 7#64 else s.rip + 98#64) ∧
      out.ms = none ∧ out.mem = s.mem := by
  let shifted := X86.step shiftExponent s
  let tested := X86.step lowBit shifted
  obtain ⟨shiftedWord, shiftPC, shiftLive, shiftMemory⟩ := shift_data s live
  obtain ⟨flag, testPC, testLive, testMemory⟩ := test_data shifted shiftLive
  have bit : (shifted.regs.get .rax).getLsbD 0 = word.getLsbD i.val := by
    change ((X86.step shiftExponent s).regs.get .rax).getLsbD 0 = _
    have fits : i.val < 2 ^ 64 := by have := i.isLt; omega
    change (X86.step shiftExponent s).regs.get .rax = _ at shiftedWord
    rw [shiftedWord, counter, exponent, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits,
      Nat.mod_eq_of_lt i.isLt, BitVec.getLsbD_ushiftRight, Nat.add_zero]
  have jump : tested.rip + 2#64 + 91#64 = s.rip + 98#64 := by
    change (X86.step lowBit shifted).rip + 2#64 + 91#64 = _
    rw [show (X86.step lowBit shifted).rip = _ from testPC, show shifted.rip = _ from shiftPC]
    simp only [BitVec.add_assoc]
    rfl
  change (X86.step ⟨.jcc .e 91#64, 2⟩ tested).rip = _ ∧
    (X86.step ⟨.jcc .e 91#64, 2⟩ tested).ms = _ ∧ (X86.step ⟨.jcc .e 91#64, 2⟩ tested).mem = _
  rw [step_jcc _ _ (show tested.ms = none from testLive) (by intro _; rwa [jump])]
  refine ⟨?_, testLive, testMemory.trans shiftMemory⟩
  change (if Cc.e.eval (X86.step lowBit shifted).flags then tested.rip + 2#64 + 91#64 else tested.rip + 2#64) = _
  rw [show Cc.e.eval (X86.step lowBit shifted).flags = _ from flag, bit, jump,
    show tested.rip = _ from testPC, show shifted.rip = _ from shiftPC]
  cases word.getLsbD i.val <;> simp [BitVec.add_assoc]


theorem select_add (s : Cpu) {i : Nat} (hi : i ≤ 62) (live : s.ms = none)
    (idx : s.regs.get .rcx = BitVec.ofNat 64 i) (x : s.regs.get .rax = parameter)
    (target : canonical (s.rip + 98#64) = true) :
    let out := X86.step skipMultiply (X86.step lowBit (X86.step shiftExponent s))
    out.rip = (if bit i then s.rip + 7#64 else s.rip + 98#64) ∧
      out.ms = none ∧ out.mem = s.mem := by
  rw [← parameter_bit hi]
  exact exponent_branch s ⟨i,by omega⟩ parameter live idx x target

#print axioms exponent_branch
#print axioms select_add

end Crypto.BlsMillerLoop.X86_64
