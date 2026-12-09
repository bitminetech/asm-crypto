import Proofs.BlsFpMul.X86ADXProduct
import Proofs.KzgFrMul.X86SignedLow

namespace Crypto.BlsFpMul.X86_64.ADX

open X86
open Crypto.Poly1305 (Word)
open Crypto.ChaCha20.X86_64 (execute relative)
open Crypto.Poly1305.X86_64 (move move_effect)
open Crypto.Kzg.FrMul.X86_64 (imul_low)

def constantWord (s : Cpu) (base : Word) (off : Nat) : Word :=
  s.mem.readSize .q (base + BitVec.ofNat 64 (Standard.x86ADXModulusOffset + off))

def factorPrefix (start width : Nat) : List Instr := (correctionBody start width).take 3

private theorem linked_address (base : Word) (next off : Nat)
    (fits : next ≤ Standard.x86ADXModulusOffset + off) :
    base + BitVec.ofNat 64 next + BitVec.ofNat 64 (Standard.x86ADXModulusOffset + off - next) =
      base + BitVec.ofNat 64 (Standard.x86ADXModulusOffset + off) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact congrArg (fun n => base + BitVec.ofNat 64 n) (by omega)

private theorem clears (s : Cpu) (live : s.ms = none) :
    X86.step StandardCall.clearStatus s = { s with
      regs := s.regs.set .rax 0#64
      rip := s.rip + 2#64
      flags := Flags.logic .d 0#64 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := { s.oracle with cursor := s.oracle.cursor + 1 } } := by
  rw [StandardCall.clearStatus, step_xor_reg_reg _ _ _ live]
  simp [Value.trunc, Value.writeView, Size.mask]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem factor_effect (s : Cpu) (start width : Nat) (base : Word) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 (start + 133 + width))
    (fits : start + 144 + width ≤ Standard.x86ADXModulusOffset + 48) :
    let out := execute (factorPrefix start width) s
    out.regs.get .rdx = s.regs.get .r8 * constantWord s base 48 ∧
    out.regs.get .rax = 0#64 ∧ out.flags.cf = false ∧ out.flags.of = false ∧
    out.mem = s.mem ∧ out.ms = none ∧ out.rip = base + BitVec.ofNat 64 (start + 146 + width) ∧
    ∀ r, r ≠ .rdx → r ≠ .rax → out.regs.get r = s.regs.get r := by
  have address := linked_address base (start + 144 + width) 48 fits
  have shape : factorPrefix start width = [move .rdx .r8,
      ⟨.imulr .q .rdx (.mem (relative (BitVec.ofNat 64 (Standard.x86ADXModulusOffset + 48 - (start + 144 + width))))) none, 8⟩,
      StandardCall.clearStatus] := by simp [factorPrefix, correctionBody, Crypto.BlsFpMul.X86_64.mov, move]
  simp only [shape, execute, List.foldl_cons, List.foldl_nil, move_effect, live]
  rw [step_imulr _ _ _ _ (by simpa [Live] using live) (by decide) (by rfl)]
  simp (config := {decide := true}) [clears, live, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.getReg,
    Cpu.readOperand, Cpu.readMem, relative, Ea.addr, Ea.offset, Value.trunc_q, Value.writeView_q,
    imul_low, Regs.get_set_ne, Regs.get_set_same, pc, BitVec.add_assoc, ← BitVec.ofNat_add,
    address, constantWord, Flags.logic, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have delta : start + (width + (144 + (Standard.x86ADXModulusOffset + 48 - (start + (width + 144))))) =
      Standard.x86ADXModulusOffset + 48 := by omega
  simp only [delta, true_and]
  intro r a b
  simp [Regs.get_set_ne, Ne.symm a, Ne.symm b]

end Crypto.BlsFpMul.X86_64.ADX
