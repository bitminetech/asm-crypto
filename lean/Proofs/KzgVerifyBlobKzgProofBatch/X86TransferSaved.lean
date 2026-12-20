import Proofs.KzgVerifyBlobKzgProofBatch.X86DeltaPlan

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Transport
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : Cpu}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
open Crypto.Kzg.G1Lincomb.X86_64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {j : Linear} {rom : Rom}
open Initialize (Columns)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.Kzg.VerifyImpl.X86_64
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.BlsFp12Conjugate (copyWords)
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord)
open Crypto.Kzg.CellChallenge.X86_64 (eventsFor)

open Tail (Held Passed)
open Differences (tmp Generator)
open Crypto.BlsSkToPk (Literals install)
variable {c : Piece}

theorem selectHeld (c : Piece) (s : Cpu) (live : s.ms = none) :
    Held s (selected c s) := by
  cases c <;> simp only [selected,execute,selectOps,leaWord,fromReg,List.foldl_cons,List.foldl_nil]
  all_goals simp (disch := first | exact live | rfl) only [step_lea]
  all_goals refine ⟨?_⟩
  all_goals constructor <;> simp (config := {decide := true}) [Value.writeView_q,Regs.get_set_ne]

open Crypto.BlsG1Neg.X86_64 (copy_sequence copySequence)
open Crypto.BlsG1Mul.Standard.X86_64 (copy_one copyOne)

theorem Accesses.held (a : Accesses ctx c s) :
    Held s (block (chunk c) s) := by
  have h := a.copy
  unfold block
  cases c
  · rw [show (chunk .generator).ops = copySequence 12 from words_code.2.1]
    refine ⟨?_⟩
    constructor <;> exact (copy_sequence 12 s h.live).kept _ (by decide) (by decide) (by decide)
  · rw [show (chunk .one).ops = copyOne 6 from words_code.2.2]
    refine ⟨?_⟩
    constructor <;> exact (copy_one s h.live h.source h.target h.apart 6 (by decide)).stable _ (by decide)
  · rw [show (chunk .proofs).ops = copySequence 18 from words_code.1]
    refine ⟨?_⟩
    constructor <;> exact (copy_sequence 18 s h.live).kept _ (by decide) (by decide) (by decide)
  · rw [show (chunk .twist).ops = copySequence 24 from twist_code]
    refine ⟨?_⟩
    constructor <;> exact (copy_sequence 24 s h.live).kept _ (by decide) (by decide) (by decide)
  · rw [show (chunk .real).ops = copyOne 6 by rfl]
    refine ⟨?_⟩
    constructor <;> exact (copy_one s h.live h.source h.target h.apart 6 (by decide)).stable _ (by decide)

theorem Site.held (h : Site ctx c s) : Held s h.out := by
  have before : Held s h.mid := by
    rw [h.cpu]
    exact selectHeld c s h.first.live
  exact before.trans h.copy.held

theorem Site.live (h : Site ctx c s) : h.out.ms = none :=
  h.copy.run.2.live

#print axioms Site.live

#print axioms selectHeld
#print axioms Accesses.held
#print axioms Site.held
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Transport
