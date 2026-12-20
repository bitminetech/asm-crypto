import Proofs.KzgVerifyBlobKzgProofBatch.ARMDeltaPlan

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Arm64 (State)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : State}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
open Crypto.Kzg.G1Lincomb.ARM64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {j : Linear} {rom : Rom}
open Initialize (Columns)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.Kzg.VerifyImpl.ARM64
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

open Tail (Held Passed)
open Differences (tmp Generator)
open Crypto.BlsSkToPk (Literals install)
variable {c : Piece}

theorem selectHeld (c : Piece) (s : State) :
    Held s (selected c s) := by
  cases c <;> refine ⟨?_,?_⟩
  all_goals try constructor
  all_goals simp (config := {decide := true}) [selected,selectOps,runDecoded,execInstWithSvc,
    execAddSubImm,evalAddSub,addWithCarry64_add,State.advancePC,State.readReg64,State.writeReg64,
    State.readReg,State.writeReg,RegFile.read,RegFile.write]

open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved decoded_register_frame)

theorem Accesses.held (_a : Accesses ctx c s) :
    Held s (block (chunk c) s) := by
  have saved : RegisterFrame nativeSaved s (block (chunk c) s) :=
    decoded_register_frame nativeSaved (chunk c).ops s (by cases c <;> decide +kernel)
  exact ⟨⟨saved.regs 19#5 (by decide),
    saved.regs 20#5 (by decide),
    saved.regs 21#5 (by decide),
    saved.regs 22#5 (by decide),
    saved.regs 23#5 (by decide),
    saved.regs 24#5 (by decide),
    saved.regs 25#5 (by decide),
    saved.regs 26#5 (by decide)⟩,saved.regs 28#5 (by decide)⟩

theorem Site.held (h : Site ctx c s) : Held s h.out := by
  have before : Held s h.mid := by
    rw [h.cpu]
    exact selectHeld c s
  exact before.trans h.copy.held

theorem Site.live (h : Site ctx c s) : h.out.status = .Running :=
  h.copy.run.2.live.trans h.copy.live

#print axioms Site.live

#print axioms selectHeld
#print axioms Accesses.held
#print axioms Site.held
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport
