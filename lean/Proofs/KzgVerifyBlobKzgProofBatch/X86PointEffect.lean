import Proofs.KzgVerifyBlobKzgProofBatch.X86PointStage
import Proofs.KzgVerifyBlobKzgProofBatch.CallerEffect

set_option autoImplicit false
set_option maxRecDepth 56000
set_option maxHeartbeats 4600000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validate
open Crypto.Baseline (Address Region Authority)
open PointArgs
open Crypto.Kzg.VerifyBlobKzgProof.X86_64 (PointSite)
open X86
open Crypto.BlsG1Uncompress.X86_64 (callerInput callerEncoded)

open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Kzg.VerifyBlobKzgProof (PointResult)
open Crypto.BlsG1Uncompress.ARM64 (read_word_bytes words_of_same_cells)

variable {r : PointRow} {base : Address} {p : Placement} {s u : Cpu} {adx : Bool} {auth : Authority}


open EthLib.Cryptography.Kzg (Bytes48)

open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsMillerLoop (Stack)
open Crypto.X86_64 (byteView)
variable {l : Caller.Layout} {v : Input} {k : Stack} {args body}

theorem Stage.outside (run : Stage r p base adx auth s args body u)
    (q : Address) (away : ¬(stackRegion (sp s - 8#64) 2568).Contains q)
    (slot : ¬(⟨sp s - 8#64,8⟩ : Region).Contains q) (out : ¬r.output.Contains q) :
    (byteView u.mem).cells q = (byteView s.mem).cells q := by
  cases run with
  | call start _ _ _ path =>
    obtain ⟨_,entry,stack,mem⟩ := start.enter
    rw [← entry.destination] at out
    rw [← stack] at away
    have eq := path.result.frame q away (.inr out)
    have first := BlsPairingCheck.outside_store (byteView s.mem) (link r base)
      start.frame.linkValid q slot
    refine Eq.trans ?_ first
    rw [← Crypto.X86_64.byteView_write64,← mem]
    exact Crypto.BlsKeyValidatePoint.X86_64.byteView_cells eq

theorem Stage.effect (run : Stage r p base adx auth s args body u)
    (space : Caller.Space l v k) (valid : r.Valid)
    (scratch : r.scratch = l.scratch v) (fits : 2568 ≤ k.depth)
    (stack : sp s - 8#64 = k.child) (len : k.link = 8) :
    Caller.Effect l v k (byteView s.mem) (byteView u.mem) := by
  have area := valid.buffer
  rw [scratch] at area
  apply space.slot fits area
  intro q away _slot out
  apply run.outside q
  · rw [stack]
    exact away
  · rw [stack,← len]
    exact _slot
  · unfold PointRow.output
    rw [scratch]
    exact out

#print axioms Stage.outside
#print axioms Stage.effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validate
