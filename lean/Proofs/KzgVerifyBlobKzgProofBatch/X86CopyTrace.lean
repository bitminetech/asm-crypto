import Proofs.KzgVerifyBlobKzgProofBatch.X86CopyReplay

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 28000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Copy
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (copySteps)
open Crypto.X86_64 (byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.CellChallenge.X86_64 (CopyResult)

theorem Start.pair {r : PointRow} {adx : Bool} {p : Placement} {base : Val} {a b : Authority} {s t : Cpu}
    (h : Start r adx p base a s) (k : Start r adx p base b t) (v : r.Valid) :
    let u := copySteps s 49
    let w := copySteps t 49
    ∃ es : List Crypto.X86_64.Event, es.length = 49 ∧ LinkedReplay (PointArgs.family (Calls.bytes adx p) base) a s es u ∧
      LinkedReplay (PointArgs.family (Calls.bytes adx p) base) b t es w ∧
      CopyResult .commitment s u ∧ CopyResult .commitment t w ∧
      Transcript.Copied r (byteView s.mem) (byteView u.mem) ∧
      Transcript.Copied r (byteView t.mem) (byteView w.mem) := by
  obtain ⟨a₁,b₁,c₁⟩ := h.run v
  obtain ⟨a₂,b₂,c₂⟩ := k.run v
  refine ⟨trace r base,?_,a₁,a₂,b₁,b₂,c₁,c₂⟩
  simp [trace,Crypto.HMACSHA256.X86_64.copyEvents]

#print axioms Start.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Copy
