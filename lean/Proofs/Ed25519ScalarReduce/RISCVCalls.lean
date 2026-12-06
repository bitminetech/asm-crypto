import Proofs.Ed25519ScalarReduce.RISCVArguments
import Proofs.Ed25519ScalarReduce.RISCVSail

namespace Crypto.Ed25519.ScalarReduce.RISCV64

open Crypto.Poly1305.RISCV64
open Crypto.RISCV64 (CPU Addr Reg)

inductive CallSite where
  | lowerProduct | upperProduct | sum | standardProduct

def CallSite.offset : CallSite → Nat
  | .lowerProduct => 96
  | .upperProduct => 110
  | .sum => 122
  | .standardProduct => 144

def CallSite.target : CallSite → Addr
  | .sum => addDelta
  | _ => mulDelta

def CallSite.op (site : CallSite) : Op :=
  jump (site.target - BitVec.ofNat 64 site.offset)

theorem CallSite.checked (site : CallSite) : decodeAt image site.offset = some site.op := by
  cases site <;> decide +kernel

theorem CallSite.retirement (site : CallSite) (base : Addr) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset) :
    let out := site.op.step s
    out.pc = base + site.target ∧ out.reg 1#5 = s.pc + 4#64 ∧ out.mem = s.mem ∧
      ∀ r : Reg, r ≠ 1#5 → out.reg r = s.reg r := by
  have dispatch : site.op.step s =
      ({s with pc := s.pc + (site.target - BitVec.ofNat 64 site.offset)} : CPU).put 1#5 (s.pc + 4#64) := rfl
  rw [dispatch]
  refine ⟨?_, ?_, rfl, ?_⟩
  · rw [Crypto.RISCV64.pc_put]
    change s.pc + (site.target - BitVec.ofNat 64 site.offset) = base + site.target
    rw [pc, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 site.offset), BitVec.sub_add_cancel]
  · simp
  · intro r other
    rw [Crypto.RISCV64.reg_put, if_neg other]
    split
    · rename_i zero
      rw [zero, Crypto.RISCV64.reg_zero]
    · rfl

theorem CallSite.resume (site : CallSite) (base : Addr) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset) :
    (site.op.step s).reg 1#5 = base + BitVec.ofNat 64 (site.offset + 4) := by
  rw [(site.retirement base s pc).2.1, pc, BitVec.ofNat_add, BitVec.add_assoc]

end Crypto.Ed25519.ScalarReduce.RISCV64
