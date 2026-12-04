import Proofs.KzgBitReversal.X86Setup
import Proofs.Poly1305.X86BlockMultiply

namespace Crypto.KzgBitReversal.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)

private theorem signed_residue (a : Val) : Value.sval .q a % (18446744073709551616 : Int) = a.toNat := by
  unfold Value.sval
  have small : (a.toNat : Int) < 18446744073709551616 := by exact_mod_cast a.isLt
  simp only [Value.uval, Value.trunc_q]
  split <;> norm_num [Size.bits] <;> omega

theorem signed_low_product (a b : Val) : (Value.imulPair .q a b).1 = a * b := by
  apply BitVec.eq_of_toNat_eq
  let p := Value.sval .q a * Value.sval .q b
  let r : Int := 18446744073709551616
  let radix : Nat := 2 ^ 64
  have same : p % r = ((a.toNat * b.toNat) % radix : Nat) := by
    unfold p r
    rw [Int.mul_emod, signed_residue, signed_residue, ← Int.natCast_mul]
    change (↑(a.toNat * b.toNat) : Int) % (radix : Int) = _
    rw [← Int.natCast_mod]
  have nonneg : 0 ≤ p % (r * r) := Int.emod_nonneg _ (by decide)
  have inRange : (p % (r * r)).toNat % radix = a.toNat * b.toNat % radix := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_mod, Int.toNat_of_nonneg nonneg]
    change p % (r * r) % r = _
    rw [Int.emod_emod_of_dvd _ (dvd_mul_right r r), same]
  rw [BitVec.toNat_mul]
  change (p % (r * r)).toNat % radix % radix = _
  rw [Nat.mod_mod]
  exact inRange

def addressOf (dst index : GPR) : List Instr :=
  [move dst index, multiply dst .r12, add dst .rbx]

private theorem address_nodes : addresses = addressOf .rsi .r14 ++ addressOf .rdi .r15 ++ [move .rcx .r12] := rfl

theorem address_of (s : Cpu) (dst index : GPR) (live : s.ms = none)
    (distinctStride : dst ≠ .r12) (distinctBase : dst ≠ .rbx) :
    let out := execute (addressOf dst index) s
    out.regs = s.regs.set dst (s.regs.get .rbx + s.regs.get index * s.regs.get .r12) ∧
      out.rip = s.rip + 10#64 ∧ out.mem = s.mem ∧ out.ms = none := by
  let copied := step (move dst index) s
  let multiplied := step (multiply dst .r12) copied
  have copy : copied = {s with
      regs := s.regs.set dst (s.regs.get index), rip := s.rip + 3#64} := by
    dsimp [copied, move]
    rw [step_mov_reg_reg _ _ _ live]
    simp [Cpu.getReg, Value.trunc_q, Value.writeView_q]
  have copiedLive : copied.ms = none := by rw [copy]; exact live
  have multi : multiplied.regs = s.regs.set dst (s.regs.get index * s.regs.get .r12) ∧
      multiplied.rip = s.rip + 7#64 ∧ multiplied.mem = s.mem ∧ multiplied.ms = none := by
    unfold multiplied multiply
    rw [step_imulr _ _ _ _ copiedLive (by decide) rfl, copy]
    simp [Cpu.getReg, Cpu.readOperand, Value.trunc_q, Value.writeView_q, Regs.get_set_ne,
      distinctStride, Ne.symm distinctStride, BitVec.add_assoc, signed_low_product, live]
  obtain ⟨regs, pc, memory, active⟩ := multi
  change (step (add dst .rbx) multiplied).regs = _ ∧ (step (add dst .rbx) multiplied).rip = _ ∧
    (step (add dst .rbx) multiplied).mem = _ ∧ (step (add dst .rbx) multiplied).ms = _
  unfold add
  rw [step_add_reg_reg _ _ _ active]
  simp [Cpu.getReg, Value.trunc_q, Value.writeView_q, Flags.addResult, regs, pc, memory, active,
    Regs.get_set_ne, distinctBase, Ne.symm distinctBase, BitVec.add_assoc, BitVec.add_comm]
  rw [BitVec.add_comm (3#64), BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
theorem addresses_effect (s : Cpu) (live : s.ms = none) :
    let out := execute addresses s
    out.regs = ((s.regs.set .rsi (s.regs.get .rbx + s.regs.get .r14 * s.regs.get .r12)).set .rdi
      (s.regs.get .rbx + s.regs.get .r15 * s.regs.get .r12)).set .rcx (s.regs.get .r12) ∧
    out.rip = s.rip + 23#64 ∧ out.mem = s.mem ∧ out.ms = none := by
  let first := execute (addressOf .rsi .r14) s
  let second := execute (addressOf .rdi .r15) first
  obtain ⟨regsFirst, pcFirst, memFirst, activeFirst⟩ := address_of s .rsi .r14 live (by decide) (by decide)
  obtain ⟨regsSecond, pcSecond, memSecond, activeSecond⟩ :=
    address_of first .rdi .r15 activeFirst (by decide) (by decide)
  rw [address_nodes, execute_append, execute_append]
  change (step (move .rcx .r12) second).regs = _ ∧ (step (move .rcx .r12) second).rip = _ ∧
    (step (move .rcx .r12) second).mem = _ ∧ (step (move .rcx .r12) second).ms = _
  change second.regs = _ at regsSecond
  change second.rip = _ at pcSecond
  change second.mem = _ at memSecond
  change second.ms = none at activeSecond
  change first.regs = _ at regsFirst
  change first.rip = _ at pcFirst
  change first.mem = _ at memFirst
  unfold move
  rw [step_mov_reg_reg _ _ _ activeSecond]
  simp (config := {decide := true}) [activeSecond, regsSecond, regsFirst,
    pcSecond, pcFirst, memSecond, memFirst, Cpu.getReg, Value.trunc_q, Value.writeView_q,
    Regs.get_set_ne, BitVec.add_assoc]

end Crypto.KzgBitReversal.X86_64
