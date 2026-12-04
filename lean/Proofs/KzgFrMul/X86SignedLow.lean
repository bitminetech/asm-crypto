import Proofs.KzgFrMul.X86Products

namespace Crypto.Kzg.FrMul.X86_64

open X86
open Crypto.ChaCha20.X86_64 (relative)
open Crypto.Poly1305 (Word)

private theorem signed_value (v : Word) : Value.sval .q v = v.toInt := by
  rw [BitVec.toInt_eq_msb_cond]
  simp only [Value.sval, Value.uval, Value.trunc_q, Value.msb, Size.signBit, Size.bits,
    BitVec.msb, BitVec.getMsbD, show 64 - 1 - 0 = 63 by decide]
  norm_num

private theorem low_emod (p : Int) :
    BitVec.ofNat 64 ((p % ((2 : Int) ^ 128)).toNat % 2 ^ 64) = BitVec.ofInt 64 p := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.mod_mod, BitVec.toNat_ofInt]
  have nonneg : 0 ≤ p % ((2 : Int) ^ 128) := Int.emod_nonneg _ (by decide)
  have modulo : (p % ((2 : Int) ^ 128)) % ((2 : Int) ^ 64) = p % ((2 : Int) ^ 64) := by
    have factors : ((2 : Int) ^ 64) ∣ ((2 : Int) ^ 128) := ⟨2 ^ 64, by decide⟩
    exact Int.emod_emod_of_dvd p factors
  change (p % ((2 : Int) ^ 128)).toNat % 2 ^ 64 = (p % ((2 : Int) ^ 64)).toNat
  rw [← modulo, Int.toNat_emod nonneg (by decide)]
  rfl

theorem imul_low (a b : Word) : (Value.imulPair .q a b).1 = a * b := by
  unfold Value.imulPair
  simp only [Size.bits, signed_value]
  rw [low_emod, BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]

private theorem linked_address (base : Word) (atNext poolOff : Nat)
    (fits : atNext ≤ x86ModulusOffset + poolOff) :
    base + BitVec.ofNat 64 atNext + BitVec.ofNat 64 (x86ModulusOffset + poolOff - atNext) =
      base + BitVec.ofNat 64 (x86ModulusOffset + poolOff) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact congrArg (fun n => base + BitVec.ofNat 64 n) (by omega)

open Crypto.Poly1305.X86_64 (move move_effect)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 8192 in
theorem factor_effect (s : Cpu) (start : Nat) (base : Word) (live : s.ms = none)
    (atStart : s.rip = base + BitVec.ofNat 64 start) (fits : start + 11 ≤ x86ModulusOffset + 32) :
    let out := execute (correctionFactor start) s
    let inverse := s.mem.readSize .q (base + BitVec.ofNat 64 (x86ModulusOffset + 32))
    out.regs = s.regs.set .rcx (s.regs.get .r8 * inverse) ∧
      out.rip = base + BitVec.ofNat 64 (start + 11) ∧ out.mem = s.mem ∧ out.ms = none := by
  have factor : correctionFactor start = [move .rcx .r8, ⟨.imulr .q .rcx (ripOperand start 11 32) none, 8⟩] := rfl
  have address := linked_address base (start + 11) 32 fits
  simp only [factor, execute, List.foldl_cons, List.foldl_nil, move_effect, live]
  rw [step_imulr _ _ _ _ (by simpa only [Live] using live) (by decide) (by rfl)]
  simp (config := {decide := true}) only [ripOperand, Cpu.getReg, Cpu.readOperand, Cpu.readMem, relative,
    Ea.addr, Ea.offset, Value.trunc_q, Value.writeView_q, imul_low, Regs.get_set_same, if_false, if_true,
    BitVec.add_zero, atStart, BitVec.add_assoc, ← BitVec.ofNat_add, address, live, and_true]
  rfl

theorem read_pool_effect (s : Cpu) (start atNext poolOff : Nat) (base : Word) (live : s.ms = none)
    (pc : s.rip + 7#64 = base + BitVec.ofNat 64 (start + atNext))
    (fits : start + atNext ≤ x86ModulusOffset + poolOff) :
    let out := X86.step (readPool start atNext poolOff) s
    let source := base + BitVec.ofNat 64 (x86ModulusOffset + poolOff)
    out.regs = s.regs.set .rax (s.mem.readSize .q source) ∧ out.rip = s.rip + 7#64 ∧
      out.mem = s.mem ∧ out.ms = none := by
  have address := linked_address base (start + atNext) poolOff fits
  unfold readPool ripOperand
  rw [step_mov_reg_mem .q .rax _ live rfl]
  simp (config := {decide := true}) [Cpu.readMem, relative, Ea.addr, Ea.offset, Value.writeView_q, pc, address, live]

end Crypto.Kzg.FrMul.X86_64
