import Proofs.KzgRecoverCellsAndKzgProofs.RISCVRowFlow

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Rows
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context Installed Path)

open Crypto.RISCV64 (Instruction)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.BlsXmd.RISCV64 (ins li lift)

variable {c : Context} {l : Layout} {v : Input} {u w s t : CPU} {i : Nat}

def first (s : CPU) := execute (code .init) s
def again (s : CPU) := execute (code .back) s

theorem Held.beginRows (h : Held l v u s) (pos : s.pc = c.base + 142#64) :
    Row l v u 0 (first s) ∧ (first s).pc = c.base + 144#64 ∧
    Layout.StackOnly (stack u) s.mem (first s).mem := by
  refine ⟨⟨h.same ?_ rfl ?_,?_⟩,?_,fun _ _ => rfl⟩
  all_goals simp (config := {decide := true}) [bank,first,code,execute,li,ins,lift,
    Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.reg,CPU.put,CPU.advance,pos,BitVec.add_assoc]

theorem Row.advance (h : Row l v u i s) (pos : s.pc = c.base + 176#64) :
    Row l v u (i+1) (again s) ∧ (again s).pc = c.base + 144#64 ∧
    Layout.StackOnly (stack u) s.mem (again s).mem := by
  rw [again,Rows.advance s]
  refine ⟨⟨h.same ?_ rfl ?_,?_⟩,?_,fun _ _ => rfl⟩
  · simp (config := {decide := true}) [bank,CPU.reg,CPU.put]
  · simp (config := {decide := true}) [CPU.reg,CPU.put]
  · simp (config := {decide := true}) [CPU.reg,CPU.put,BitVec.ofNat_add] at ⊢
    have eq := h.current
    simp [CPU.reg] at eq
    rw [eq]
  · change s.pc + (-32#64) = _
    rw [pos,BitVec.add_assoc]
    rfl

theorem initTrace (pc : s.pc = t.pc) :
    observations (code .init) s = observations (code .init) t := by
  simp (config := {decide := true}) [observations,code,li,ins,lift,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,pc]

#print axioms Held.beginRows
#print axioms Row.advance
#print axioms initTrace
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Rows
