import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointStage
import Proofs.KzgVerifyBlobKzgProofBatch.CallerEffect

set_option autoImplicit false
set_option maxRecDepth 56000
set_option maxHeartbeats 4600000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validate
open Crypto.Baseline (Address Region Authority)
open PointArgs
open Crypto.Kzg.VerifyBlobKzgProof.ARM64 (PointSite)
open Arm64 (State)
open Crypto.BlsG1Uncompress.ARM64 (input inputBytes)

open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Kzg.VerifyBlobKzgProof (PointResult)
open Crypto.BlsG1Uncompress.ARM64 (read_word_bytes words_of_same_cells)

variable {r : PointRow} {base : Address} {p : Placement} {s u : State}


open EthLib.Cryptography.Kzg (Bytes48)

open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsMillerLoop (Stack)

variable {l : Caller.Layout} {v : Input} {k : Stack} {args body}

theorem Stage.outside (run : Stage r p base s args body u)
    (q : Address) (away : ¬(stackRegion (s.sp) 2736).Contains q)
    (out : ¬r.output.Contains q) :
    u.mem.cells q = s.mem.cells q := by
  cases run with
  | call start path =>
    obtain ⟨_,entry,stack,mem⟩ := start.enter
    rw [← entry.destination] at out
    rw [← stack] at away
    have eq := path.result.frame q away (.inr out)
    rwa [mem] at eq

theorem Stage.effect (run : Stage r p base s args body u)
    (space : Caller.Space l v k) (valid : r.Valid)
    (scratch : r.scratch = l.scratch v) (fits : 2736 ≤ k.depth)
    (stack : s.sp = k.child) :
    Caller.Effect l v k s.mem u.mem := by
  have area := valid.buffer
  rw [scratch] at area
  apply space.slot fits area
  intro q away _slot out
  apply run.outside q
  · rw [stack]
    exact away
  · unfold PointRow.output
    rw [scratch]
    exact out

#print axioms Stage.outside
#print axioms Stage.effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validate
