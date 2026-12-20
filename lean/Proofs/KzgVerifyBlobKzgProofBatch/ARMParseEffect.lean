import Proofs.KzgVerifyBlobKzgProofBatch.ARMParseStage
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointEffect

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse
open Arm64 (State)
open Crypto.Baseline (Region Authority)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)


open Crypto.Kzg.BlobToPoly.ARM64 (inputVector BlobVerifierSite SerialResult outputs inputs outputArea)
open Crypto.Kzg.BlobToPoly (writtenPrefix)
open EthLib.Cryptography.Kzg (Blob)

variable {r : BlobRow} {p : Placement} {base : BitVec 64}
open Crypto.ARM64.Linked (LinkedExecution)

variable {s t : State}

open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsMillerLoop (Stack)

variable {l : Caller.Layout} {v : Input} {k : Stack} {args body} {u : State}

theorem Stage.outside (run : Stage r p base s args body u)
    (q : BitVec 64) (away : ¬(stackRegion (s.sp) 224).Contains q)
    (out : ¬r.poly.Contains q) :
    u.mem.cells q = s.mem.cells q := by
  have h := run.start
  have dest : outputArea (launch p base s) 4096 = r.poly := by
    unfold outputArea
    rw [h.enter.2.1.output]
    rfl
  rw [← dest] at out
  rw [← h.enter.2.2.1] at away
  have eq := run.parser.output.frame q away out
  rw [← h.enter.2.2.2]
  exact eq

theorem Stage.effect (run : Stage r p base s args body u)
    (space : Caller.Space l v k) (scratch : r.scratch = l.scratch v)
    (fits : 224 ≤ k.depth) (stack : s.sp = k.child) :
    Caller.Effect l v k s.mem u.mem := by
  have area := run.valid.buffer
  rw [scratch] at area
  apply space.slot fits area
  intro q away _slot out
  apply run.outside q
  · rw [stack]
    exact away
  · unfold BlobRow.poly
    rw [scratch]
    exact out

#print axioms Stage.outside
#print axioms Stage.effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse
