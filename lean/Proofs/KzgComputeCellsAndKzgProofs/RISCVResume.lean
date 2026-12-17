import Proofs.KzgComputeCellsAndKzgProofs.RISCVDispatch
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.RISCV64 (reg_advance pc_advance)

def checked (s : CPU) := statusBranch.step s

structure Resume (s start u : CPU) : Prop where
  stack : u.reg 2#5 = localStack s
  gp : u.reg 3#5 = start.reg 3#5
  tp : u.reg 4#5 = start.reg 4#5

variable {base : Addr} {s u v : CPU} {n : Nat}

theorem check_return (site : u.pc = base + 70#64)
    : (checked u).pc = base + (if u.reg 10#5 = 0 then 72#64 else 108#64) ∧
      (checked u).mem = u.mem ∧ (∀ r, (checked u).reg r = u.reg r) := by
  rw [checked,status_effect]
  split <;> simp only [Crypto.RISCV64.CPU.advance,site,BitVec.add_assoc] <;> exact ⟨rfl,trivial,fun _ => rfl⟩

theorem resume_parser {call : Crypto.Kzg.BlobToPoly.RISCV64.Invocation (parseBase base)}
    (entry : call.cpu = u)
    (result : Crypto.Kzg.BlobToPoly.RISCV64.Result call v)
    (stack : u.reg 2#5 = localStack s)
    (link : u.reg 1#5 = base + 70#64) :
    Resume s u v ∧ v.pc = base + 70#64 ∧
    (v.reg 10#5 = 0 ∨ v.reg 10#5 = 10) ∧
    v.reg 9#5 = u.reg 9#5 ∧
    v.reg 20#5 = u.reg 20#5 ∧
    v.reg 21#5 = u.reg 21#5 ∧
    v.reg 22#5 = u.reg 22#5 := by
  subst u
  refine ⟨⟨result.stack.trans stack,result.fixed _ (by simp),result.fixed _ (by simp)⟩,(result.returned).trans link,?_,
    result.saved 2,
    result.saved 5,
    result.saved 6,
    result.saved 7⟩
  rw [result.status,BlobToPoly.status]
  split <;> simp

theorem resume_coeff (result : Crypto.Kzg.EvalToCoeff.RISCV64.Result (coeffBase base) u v)
    (stack : u.reg 2#5 = localStack s)
    (link : u.reg 1#5 = base + 86#64) :
    Resume s u v ∧ v.pc = base + 86#64 ∧
    v.reg 10#5 = 0 ∧
    v.reg 9#5 = u.reg 9#5 ∧
    v.reg 20#5 = u.reg 20#5 ∧
    v.reg 21#5 = u.reg 21#5 ∧
    v.reg 22#5 = u.reg 22#5 := by
  refine ⟨⟨result.stack.trans stack,result.fixedRegisters _ (by simp),result.fixedRegisters _ (by simp)⟩,(result.link).trans link,result.status,
    result.saved 2,
    result.saved 5,
    result.saved 6,
    result.saved 7⟩


end Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64
