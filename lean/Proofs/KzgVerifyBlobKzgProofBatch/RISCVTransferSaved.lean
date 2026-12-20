import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDeltaPlan

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Transport
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Crypto.RISCV64 (CPU)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : CPU}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
open Crypto.Kzg.G1Lincomb.RISCV64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {j : Linear} {rom : Rom}
open Initialize (Columns)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.Kzg.VerifyImpl.RISCV64
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (Instruction)
open Crypto.BlsXmd.RISCV64 (ins lift mov add li)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64.Op (core)

open Tail (Held Passed)
open Differences (tmp Generator)
open Crypto.BlsSkToPk (Literals install)
variable {c : Piece}

theorem selectHeld (c : Piece) (s : CPU) :
    Held s (selected c s) := by
  cases c <;> refine ⟨?_⟩
  all_goals constructor <;> simp (config := {decide := true}) [selected,execute,selectOps,ins,lift,li,mov,add,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.put,CPU.advance,CPU.reg]


theorem Accesses.held (a : Accesses ctx c s) :
    Held s (block (chunk c) s) := by
  have saved := (prefix_facts (chunk c) s a.count _ le_rfl).frame
  exact ⟨⟨saved 9#5 (by decide) (by decide) (by decide) (by decide),
    saved 18#5 (by decide) (by decide) (by decide) (by decide),
    saved 19#5 (by decide) (by decide) (by decide) (by decide),
    saved 20#5 (by decide) (by decide) (by decide) (by decide),
    saved 21#5 (by decide) (by decide) (by decide) (by decide),
    saved 22#5 (by decide) (by decide) (by decide) (by decide),
    saved 23#5 (by decide) (by decide) (by decide) (by decide),
    saved 25#5 (by decide) (by decide) (by decide) (by decide),
    saved 26#5 (by decide) (by decide) (by decide) (by decide),
    saved 27#5 (by decide) (by decide) (by decide) (by decide),
    saved 8#5 (by decide) (by decide) (by decide) (by decide),
    saved 24#5 (by decide) (by decide) (by decide) (by decide)⟩⟩

theorem Site.held (h : Site ctx c s) : Held s h.out := by
  have before : Held s h.mid := by
    rw [h.cpu]
    exact selectHeld c s
  exact before.trans h.copy.held

#print axioms selectHeld
#print axioms Accesses.held
#print axioms Site.held
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Transport
