import Proofs.Ed25519ScalarReduce.RISCVLowerOperands
import Proofs.Ed25519ScalarReduce.RISCVLowerGrants
import Proofs.Ed25519ScalarMul.RISCV64Result

namespace Crypto.Ed25519.ScalarReduce.RISCV64

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (execute align_link)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModMul.RISCV64 (SerialResult computed_output saveRegs)

def afterLower (s : CPU) := execute ScalarMul.RISCV64.program (lowerEntry s)

private theorem align_return (base : Addr) (aligned : base.toNat % 2 = 0) :
    (base + 100#64).toNat % 2 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod, aligned]
  decide +kernel

theorem status_frame {s out : CPU} {answer : Words} (result : SerialResult s out answer) :
    SerialResult s (out.put 10 0) answer := by
  refine ⟨result.memory, result.pc, ?_, ?_, ?_, result.functional⟩
  · simpa (config := {decide := true}) using result.stack
  · simpa (config := {decide := true}) using result.link
  · intro slot member
    have other : slot.1 ≠ 10 := by
      have checked : ∀ pair ∈ saveRegs.zipIdx, pair.1 ≠ 10 := by decide +kernel
      exact checked slot member
    have nonzero : slot.1 ≠ 0 := by
      have checked : ∀ pair ∈ saveRegs.zipIdx, pair.1 ≠ 0 := by decide +kernel
      exact checked slot member
    simpa only [Crypto.RISCV64.reg_put, Crypto.RISCV64.memory_put, other, nonzero, if_false] using result.restored slot member

structure LowerRun (base : Addr) (cpu : CPU) (answer : Words) : Prop where
  arithmetic : SerialResult (ScalarMul.RISCV64.reordered (lowerEntry cpu)) (afterLower cpu) answer
  cursor : (afterLower cpu).pc = base + 100#64
  stack : (afterLower cpu).reg 2 = (localRegion cpu).base
  status : (afterLower cpu).reg 10 = 0

theorem Invocation.lower_run {base : Addr} (call : Invocation base) : ∃ answer, LowerRun base call.cpu answer := by
  let c := lowerEntry call.cpu
  let t := ScalarMul.RISCV64.reordered c
  have args := call.lower_inputs
  obtain ⟨answer, actual⟩ := computed_output t call.lower_child_inputs
  have effect : SerialResult t (afterLower call.cpu) answer := by
    change SerialResult t (execute ScalarMul.RISCV64.program c) answer
    rw [ScalarMul.RISCV64.execute_eq]
    exact status_frame actual
  have link : t.reg 1 = c.reg 1 := by rw [ScalarMul.RISCV64.reorder_effect]; rfl
  have stack : t.reg 2 = c.reg 2 := by rw [ScalarMul.RISCV64.reorder_effect]; rfl
  have returnAddr : (afterLower call.cpu).pc = base + 100#64 := by
    rw [effect.pc, link, args.returnLink]
    exact align_link _ (align_return base call.codeAlign)
  have status : (afterLower call.cpu).reg 10 = 0 := by
    change (execute ScalarMul.RISCV64.program c).reg 10 = 0
    rw [ScalarMul.RISCV64.execute_eq, Crypto.RISCV64.reg_put]
    rfl
  exact ⟨answer, ⟨effect, returnAddr, effect.stack.trans (stack.trans args.stack), status⟩⟩

end Crypto.Ed25519.ScalarReduce.RISCV64
