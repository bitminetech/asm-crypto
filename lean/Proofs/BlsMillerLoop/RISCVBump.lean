import Proofs.BlsMillerLoop.RISCVArguments
import Proofs.BlsMillerLoop.Counters

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (execute scalar_step)

theorem bumped (s : CPU) :
    let u := execute bump s
    u.reg 23 = s.reg 23 + 576#64 ∧ u.reg 24 = s.reg 24 - 1#64 ∧
      u.pc = s.pc + 6#64 ∧ u.reg 2 = s.reg 2 ∧ u.mem = s.mem := by
  simp (config := {decide := true}) [execute,bump,scalar_step,Instruction.step,
    CPU.advance,CPU.reg,CPU.put,BitVec.add_assoc,BitVec.sub_eq_add_neg]

theorem next_row {s : CPU} {b : Buffers} {i : Nat} (v : b.Valid) (hi : i < b.count)
    (row : s.reg 23 = b.row i) (left : s.reg 24 = BitVec.ofNat 64 (b.count - i)) :
    let u := execute bump s
    u.reg 23 = b.row (i+1) ∧ u.reg 24 = BitVec.ofNat 64 (b.count - (i+1)) ∧
      (u.reg 24 ≠ 0#64 ↔ i+1 < b.count) := by
  obtain ⟨p,q,_⟩ := bumped s
  dsimp only
  rw [p,row,b.row_next,q,left]
  exact ⟨rfl,remaining_decrement hi,by rw [ne_eq,remaining_zero_iff v hi];omega⟩

#print axioms bumped
#print axioms next_row

end Crypto.BlsMillerLoop.RISCV64
