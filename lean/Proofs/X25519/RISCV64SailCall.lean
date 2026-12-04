import Proofs.X25519.RISCV64Arguments
import Proofs.X25519.RISCV64Latch

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort
open Crypto.X25519.Invert.RISCV64 (instruction)
open Crypto.Keccak256 (CodeLoaded)

theorem decoded_call (i : Fin 24) : decodeAt (callOffset i) = some (callOp i) := by
  have h := exact_arguments i
  simp only [validate, Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

theorem actual_sail_call {base : Addr} {s : CPU} {machine : Machine} (i : Fin 24)
    (pc : s.pc = base + BitVec.ofNat 64 (callOffset i)) (aligned : s.pc.toNat % 2 = 0)
    (code : CodeLoaded (fun address => UInt8.ofBitVec (s.mem.read8 address)) base instructions)
    (placed : ChunkCodePlacement instructions base s.mem)
    (board : ScalarBoard machine) (state : StateAgrees machine s)
    (grants : OperandMemory s ((callOp i).accesses s)) :
    ∃ next ast,
      decodeFetched machine (instructionBits s.mem s.pc) = some (4, .ok ast machine) ∧
      instruction (4, ast) = some (callOp i) ∧ stepScalar.run machine = .ok (some ast) next ∧
      StateAgrees next ((callOp i).step s) ∧ SystemRegistersAgree machine next ∧
      ((callOp i).step s).pc = base + BitVec.ofNat 64 (routineOffset (argumentsAt i).routine) ∧
      ((callOp i).step s).reg 1 = s.pc + 4 ∧ ((callOp i).step s).mem = s.mem := by
  obtain ⟨site⟩ := parsed_site (decoded_call i)
  obtain ⟨next, ast, fetched, projected, executed, related, system⟩ :=
    linked_sail_step site pc aligned code placed board state grants
  exact ⟨next, ast, fetched, projected, executed, related, system, call_transfer s base i pc⟩

theorem actual_sail_latch {base : Addr} {afterDecrement : CPU} {machine : Machine}
    (pc : afterDecrement.pc = base + BitVec.ofNat 64 400) (aligned : afterDecrement.pc.toNat % 2 = 0)
    (code : CodeLoaded (fun address => UInt8.ofBitVec (afterDecrement.mem.read8 address)) base instructions)
    (placed : ChunkCodePlacement instructions base afterDecrement.mem)
    (board : ScalarBoard machine) (state : StateAgrees machine afterDecrement)
    (grants : OperandMemory afterDecrement (continueRound.accesses afterDecrement))
    (i : Fin 255) (count : afterDecrement.reg 19#5 = BitVec.ofNat 64 i.val - 1#64) :
    ∃ next ast,
      decodeFetched machine (instructionBits afterDecrement.mem afterDecrement.pc) = some (4, .ok ast machine) ∧
      instruction (4, ast) = some continueRound ∧ stepScalar.run machine = .ok (some ast) next ∧
      StateAgrees next {afterDecrement with
        pc := if 0 < i.val then afterDecrement.pc - 230#64 else afterDecrement.pc + 4#64} ∧
      SystemRegistersAgree machine next := by
  obtain ⟨site⟩ := parsed_site latch_decodes.2
  obtain ⟨next, ast, fetched, projected, executed, related, system⟩ :=
    linked_sail_step site pc aligned code placed board state grants
  have native :
      continueRound.step afterDecrement = {afterDecrement with
        pc := if 0 < i.val then afterDecrement.pc - 230#64 else afterDecrement.pc + 4#64} := by
    change (if 0 ≤ (afterDecrement.reg 19#5).toInt then
        {afterDecrement with pc := afterDecrement.pc + (-230#64)} else afterDecrement.advance 4) = _
    have guard : (0 ≤ (afterDecrement.reg 19#5).toInt) ↔ 0 < i.val := by
      rw [count]
      exact public_latch i
    simp only [guard]
    by_cases more : 0 < i.val <;>
      simp [more, BitVec.sub_eq_add_neg, Crypto.RISCV64.CPU.advance]
  exact ⟨next, ast, fetched, projected, executed, native ▸ related, system⟩

end Crypto.X25519.Ladder.RISCV64
