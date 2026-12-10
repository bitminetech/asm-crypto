import Proofs.BlsFpPow.RISCVStandardActiveCall

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.BlsFpPow.RISCV64 (execute)

def squareInput (site : SquareSite) : Slot := if site.val % 2 = 0 then 0 else 1
def squareOutput (site : SquareSite) : Slot := if site.val % 2 = 0 then 1 else 0

theorem square_slot (c : Invocation base) (s : CPU) (site : SquareSite)
    (stack : s.reg 2#5 = localBase c.cpu) :
    (if site.val % 2 = 0 then s.reg 2#5 else s.reg 2#5 + 48#64) = (slot c.cpu (squareInput site)).base ∧
    (if site.val % 2 = 0 then s.reg 2#5 + 48#64 else s.reg 2#5) = (slot c.cpu (squareOutput site)).base := by
  fin_cases site <;> simp [squareInput, squareOutput, slot_address, stack]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
theorem square_exact {base : Addr} (c : Invocation base) {s : CPU} (site : SquareSite) (power : Nat)
    (current : ActiveAccumulator c s (squareInput site) power)
    (pc : s.pc = base + BitVec.ofNat 64 (squareOffset site)) (images : Images base s) :
    Native base s (observations (squareArgs site) s ++ productEvents base (squareCall site) (execute (squareArgs site) s))
      (childOutput base (squareCall site) (execute (squareArgs site) s)) ∧
    ActiveAccumulator c (childOutput base (squareCall site) (execute (squareArgs site) s)) (squareOutput site) (power * 2) ∧
    (childOutput base (squareCall site) (execute (squareArgs site) s)).pc = base + BitVec.ofNat 64 (squareOffset site + 10) ∧
    (childOutput base (squareCall site) (execute (squareArgs site) s)).reg 19#5 = s.reg 19#5 := by
  have ⟨_, offset, finish⟩ := accumulator_layout.2.2.2.2 site
  have moving := square_pointers site s
  have atEdge : (execute (squareArgs site) s).pc = callAddress base (squareCall site) := by
    rw [moving.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add, offset]
    rfl
  have ⟨input, output⟩ := square_slot c s site current.frame.work.stack
  have small : (squareOutput site).val ≤ 1 := by fin_cases site <;> decide
  have different : squareOutput site ≠ squareInput site := by fin_cases site <;> decide
  obtain ⟨path, found, ret, index⟩ := active_call c current (squareCall site) moving output input input
    small different different current.value (square_args_path c site pc images) atEdge images
  refine ⟨path, by simpa only [Nat.mul_two] using found, ?_, index⟩
  rw [ret, returnAddress, callAddress, BitVec.add_assoc, ← show BitVec.ofNat 64 4 = 4#64 from rfl, ← BitVec.ofNat_add, finish]

end Crypto.BlsFpPow.RISCV64.Standard
