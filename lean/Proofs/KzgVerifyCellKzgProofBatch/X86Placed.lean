import Proofs.KzgBatchImages.X86CellCalls
import Proofs.KzgVerifyBlobKzgProofBatch.X86Shift

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000
namespace Crypto.Kzg.BatchImages.CellRoutine.X86_64.Placed

open X86 Crypto.Baseline
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded decodeAt fetch_loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk)
open Calls

theorem call_replay {base : Val} {rights : Authority} {adx : Bool} {p : CellRoutine} {c : Call} (s : Cpu)
    (member : c ∈ calls adx p)
    (pc : s.rip = base + BitVec.ofNat 64 c.1)
    (image : loaded (bytes adx p) base s) (live : s.ms = none)
    (can : canonical (target c base) = true)
    (authority : PermittedAccesses rights s (call c) (callPush s)) :
    LinkedReplay (Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Block.family (bytes adx p) base) rights s
      [(s.rip,call c,callPush s)] (entered c base s) := by
  obtain ⟨fit,ok⟩ := extract (all_sites adx p) member
  have dec : decodeAt decodeChunk (bytes adx p) c.1 = some (call c) := of_decide_eq_true ok
  have fetch := fetch_loaded image pc fit dec
  rw [← call_effect c s pc live can]
  exact .step (family := Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Block.family (bytes adx p) base) (r := ()) live fetch (.basic (.direct _)) rfl authority (.nil _)

#print axioms call_replay
end Crypto.Kzg.BatchImages.CellRoutine.X86_64.Placed
