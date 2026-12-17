import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Temporary
import Proofs.KzgBlobToPoly.RISCVEqual

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.Baseline (Address Region)
open Crypto.Kzg.BlobToPoly.RISCV64
open EthLib.Cryptography.Kzg (cellToCosetEvals)

variable {b : Buffers} {q : Request} {base : Address} {s : Crypto.RISCV64.CPU}

theorem cell_bytes (i : Fin q.cells.size) (h : b.Payload q s.mem)
    (input : s.reg 10#5 = (b.cells.item 2048 i.val).base) :
    inputVector (n := 64) s.mem (s.reg 10#5) = q.cells[i.val] := by
  rw [input]
  apply Vector.ext
  intro j hj
  simp only [inputVector,Vector.getElem_ofFn]
  have byte := h.cell i ⟨j,hj⟩
  change s.mem.read8 _ = _ at byte
  rw [byte]
  rfl

theorem cell_fields (c : Invocation base) (i : Fin q.cells.size)
    (size : c.n = 64) (h : b.Payload q c.cpu.mem)
    (input : c.cpu.reg 10#5 = (b.cells.item 2048 i.val).base) :
    inputs c = fields q.cells[i.val] := by
  unfold inputs
  rw [size,cell_bytes i h input]
  rfl

theorem cell_result (c : Invocation base) (i : Fin q.cells.size)
    (size : c.n = 64) (h : b.Payload q c.cpu.mem)
    (input : c.cpu.reg 10#5 = (b.cells.item 2048 i.val).base)
    {last : Crypto.RISCV64.CPU} (r : Result c last) :
    last.reg 10#5 = BlobToPoly.status (fields q.cells[i.val]) ∧
    (last.reg 10#5 = 0 ↔ q.cellOK i) ∧
    (last.reg 10#5 = 0 ↔ ∃ vs, cellToCosetEvals q.cells[i.val] = .ok vs) := by
  rw [r.status,cell_fields c i size h input]
  exact ⟨rfl,Iff.rfl,parse_status _⟩

#print axioms cell_fields
#print axioms cell_result
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
