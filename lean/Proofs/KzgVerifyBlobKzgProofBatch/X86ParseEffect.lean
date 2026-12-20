import Proofs.KzgVerifyBlobKzgProofBatch.X86ParseStage
import Proofs.KzgVerifyBlobKzgProofBatch.X86PointEffect

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Parse
open X86
open Crypto.Baseline (Region Authority)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)


open Crypto.Kzg.BlobToPoly.X86_64 (inputVector BlobVerifierSite SerialResult outputs inputs outputArea)
open Crypto.Kzg.BlobToPoly (writtenPrefix)
open EthLib.Cryptography.Kzg (Blob)

variable {r : BlobRow} {p : Placement} {base : BitVec 64}
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Kzg.CellChallenge.X86_64 (Ready)
open Crypto.ChaCha20.X86_64 (execute)
open PointArgs (sp)

variable {s t : Cpu} {auth right : Authority} {adx : Bool}

open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsMillerLoop (Stack)
open Crypto.X86_64 (byteView)
variable {l : Caller.Layout} {v : Input} {k : Stack} {args body} {u : Cpu}

theorem Stage.outside (run : Stage r p base adx auth s args body u)
    (q : BitVec 64) (away : ¬(stackRegion (sp s - 8#64) 200).Contains q)
    (slot : ¬(⟨sp s - 8#64,8⟩ : Region).Contains q) (out : ¬r.poly.Contains q) :
    (byteView u.mem).cells q = (byteView s.mem).cells q := by
  have h := run.start
  have dest : outputArea (launch p base s) 4096 = r.poly := by
    unfold outputArea
    rw [h.enter.2.1.output]
    rfl
  rw [← dest] at out
  rw [← h.enter.2.2.1] at away
  have eq := run.parser.output.frame q away out
  have first := BlsPairingCheck.outside_store (byteView s.mem) (base + 279#64) h.linkValid q slot
  refine Eq.trans ?_ first
  rw [← Crypto.X86_64.byteView_write64,← h.enter.2.2.2]
  exact Crypto.BlsKeyValidatePoint.X86_64.byteView_cells eq

theorem Stage.effect (run : Stage r p base adx auth s args body u)
    (space : Caller.Space l v k) (scratch : r.scratch = l.scratch v)
    (fits : 200 ≤ k.depth) (stack : sp s - 8#64 = k.child) (len : k.link = 8) :
    Caller.Effect l v k (byteView s.mem) (byteView u.mem) := by
  have area := run.valid.buffer
  rw [scratch] at area
  apply space.slot fits area
  intro q away _slot out
  apply run.outside q
  · rw [stack]
    exact away
  · rw [stack,← len]
    exact _slot
  · unfold BlobRow.poly
    rw [scratch]
    exact out

#print axioms Stage.outside
#print axioms Stage.effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Parse
