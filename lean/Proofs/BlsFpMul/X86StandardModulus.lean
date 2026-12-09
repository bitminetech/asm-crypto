import Proofs.BlsFpMul.X86Product
import Proofs.BlsFpMul.X86StandardCode
import Proofs.KzgFrMul.X86SignedLow

namespace Crypto.BlsFpMul.X86_64.StandardCall

open X86
open Crypto.BlsFpMul.X86_64
open Crypto.ChaCha20.X86_64 (relative)
open Crypto.Poly1305 (Word)
open Crypto.Kzg.FrMul.X86_64 (imul_low)

private theorem linked_address (base : Word) (atNext poolOff : Nat)
    (fits : atNext ≤ Standard.x86ModulusOffset + poolOff) :
    base + BitVec.ofNat 64 atNext + BitVec.ofNat 64 (Standard.x86ModulusOffset + poolOff - atNext) =
      base + BitVec.ofNat 64 (Standard.x86ModulusOffset + poolOff) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact congrArg (fun n => base + BitVec.ofNat 64 n) (by omega)

open Crypto.Poly1305.X86_64 (move move_effect)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 8192 in
theorem factor_effect (s : Cpu) (start : Nat) (base : Word) (live : s.ms = none)
    (atStart : s.rip = base + BitVec.ofNat 64 start) (fits : start + 11 ≤ Standard.x86ModulusOffset + 48) :
    let out := execute (factor start) s
    let inverse := s.mem.readSize .q (base + BitVec.ofNat 64 (Standard.x86ModulusOffset + 48))
    out.regs = s.regs.set .rcx (s.regs.get .r8 * inverse) ∧
      out.rip = base + BitVec.ofNat 64 (start + 11) ∧ out.mem = s.mem ∧ out.ms = none := by
  have shape : factor start = [move .rcx .r8, ⟨.imulr .q .rcx (ripOperand start 11 48) none, 8⟩] := rfl
  have address := linked_address base (start + 11) 48 fits
  simp only [shape, execute, List.foldl_cons, List.foldl_nil, move_effect, live]
  rw [step_imulr _ _ _ _ (by simpa only [Live] using live) (by decide) (by rfl)]
  simp (config := {decide := true}) only [ripOperand, Cpu.getReg, Cpu.readOperand, Cpu.readMem, relative,
    Ea.addr, Ea.offset, Value.trunc_q, Value.writeView_q, imul_low, Regs.get_set_same, if_false, if_true,
    BitVec.add_zero, atStart, BitVec.add_assoc, ← BitVec.ofNat_add, address, live, and_true]
  rfl

theorem read_pool_effect (s : Cpu) (start atNext poolOff : Nat) (base : Word) (live : s.ms = none)
    (pc : s.rip + 7#64 = base + BitVec.ofNat 64 (start + atNext))
    (fits : start + atNext ≤ Standard.x86ModulusOffset + poolOff) :
    let out := X86.step (readPool start atNext poolOff) s
    let source := base + BitVec.ofNat 64 (Standard.x86ModulusOffset + poolOff)
    out.regs = s.regs.set .rax (s.mem.readSize .q source) ∧ out.rip = s.rip + 7#64 ∧
      out.mem = s.mem ∧ out.ms = none := by
  have address := linked_address base (start + atNext) poolOff fits
  unfold readPool ripOperand
  rw [step_mov_reg_mem .q .rax _ live rfl]
  simp (config := {decide := true}) [Cpu.readMem, relative, Ea.addr, Ea.offset, Value.writeView_q, pc, address, live]

end Crypto.BlsFpMul.X86_64.StandardCall
