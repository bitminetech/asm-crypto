import Proofs.KzgVerifyBlobKzgProofBatch.ARMSeedEntry

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Arm64 (State)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {entry s t u f z : State}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs)
open Crypto.Kzg.FrInverse.ARM64 (copyAt)
open Crypto.Kzg.BatchInverse.ARM64 (copied_effect)
open Crypto.Kzg.FrInverse.ARM64 (copy_literal copiedAt)

variable {n cap : Nat} {rgn : Region}

theorem Start.changed (h : Start ctx rgn n s) (ready : Crypto.Kzg.BatchImages.Workspace.Ready rgn cap n) (pos : 0 < n) :
    Fixed s (out s) ∧ (out s).readReg64 .x27 = s.readReg64 .x27 ∧
    ∃ m : Arm64.Memory, Crypto.Kzg.BatchInverse.Outside (cell rgn n 0 false) s.mem m ∧
      (out s).mem = m := by
  let u := runDecoded selectOps s
  let tmp := runDecoded (copyAt 0 ++ copyAt 16) u
  obtain ⟨a,b,_,mem,_,_⟩ := selected s _ h.pc
  rw [h.dest] at b
  have ok := (usable ready pos false).valid
  obtain ⟨path,ram⟩ := copy_literal u (by unfold u;rw [a];exact h.pool.valid)
    (by unfold u;rw [b];exact ok) (by unfold u;rw [a,b];exact h.pool.free ready pos)
    (by unfold u;rw [mem,a];exact h.reads) (by unfold u;rw [mem,b];exact h.writes)
  have finish : out s = (tmp.writeReg64 .x26 1#64).advancePC := by
    rw [out,ops,run_append,run_append,reset_effect]
  rw [finish]
  unfold tmp
  rw [path]
  refine ⟨by constructor <;> rfl,rfl,_,?_,rfl⟩
  change Crypto.Kzg.BatchInverse.Outside _ _ (copiedAt (copiedAt u 0) 16).mem
  rw [ram]
  unfold u
  rw [mem,a,b]
  exact (BatchInverse.stored_limbs _ _ ok rfl _).frame

#print axioms Start.changed
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed
