import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Temporary
import Proofs.KzgBlobToPoly.X86Equal

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open Crypto.X86_64 (byteView)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BlobToPoly.X86_64
open EthLib.Cryptography.Kzg (cellToCosetEvals)

variable {b : Buffers} {q : Request} {base : Address} {s : X86.Cpu}

theorem cell_bytes (i : Fin q.cells.size) (h : b.Payload q (byteView s.mem))
    (input : s.regs.get .rdi = (b.cells.item 2048 i.val).base) :
    inputVector (n := 64) s.mem (s.regs.get .rdi) = q.cells[i.val] := by
  rw [input]
  apply Vector.ext
  intro j hj
  simp only [inputVector,Vector.getElem_ofFn]
  have byte := h.cell i ⟨j,hj⟩
  change s.mem.read _ = _ at byte
  rw [byte]
  rfl

theorem cell_fields (c : Invocation base) (i : Fin q.cells.size)
    (size : c.n = 64) (h : b.Payload q (byteView c.cpu.mem))
    (input : c.cpu.regs.get .rdi = (b.cells.item 2048 i.val).base) :
    inputs c = fields q.cells[i.val] := by
  unfold inputs
  rw [size,cell_bytes i h input]
  rfl

theorem cell_result (c : Invocation base) (i : Fin q.cells.size)
    (size : c.n = 64) (h : b.Payload q (byteView c.cpu.mem))
    (input : c.cpu.regs.get .rdi = (b.cells.item 2048 i.val).base)
    {last : X86.Cpu} (r : Result c last) :
    last.regs.get .rax = BlobToPoly.status (fields q.cells[i.val]) ∧
    (last.regs.get .rax = 0 ↔ q.cellOK i) ∧
    (last.regs.get .rax = 0 ↔ ∃ vs, cellToCosetEvals q.cells[i.val] = .ok vs) := by
  rw [r.status,cell_fields c i size h input]
  exact ⟨rfl,Iff.rfl,parse_status _⟩

#print axioms cell_fields
#print axioms cell_result
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
