import Proofs.KzgVerifyBlobKzgProofBatch.X86InitializeEntry

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Initialize
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk leave leave_effect record)
open Crypto.BlsG1Neg.X86_64 (replay_observes CodeAuthority observations)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64.FieldReplay (Replay loaded)
open Crypto.BlsAggregate.X86_64 (parse_test parseTested)

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.CellChallenge.X86_64 (Ready eventsFor)


open Dispatch (Placement)


open Records (Context Events)


open Entrance (Entry Matched Same opened)
attribute [local irreducible] cpu Entrance.cpu opened first
variable {ctx : Context} {s t u z : Cpu} {v : Input} {e : Events}

structure Front (ctx : Context) (v : Input) (s : Cpu) : Prop where
  entry : Entry ctx v s
  grants : Matched v → Accesses ctx (opened s)

theorem Front.next (h : Front ctx v s) (r : Entrance.Run ctx v s e t true) :
    Matched v ∧ Accesses ctx t ∧ Entrance.snapshot t = Entrance.captured s := by
  cases r.result with
  | accepted valid actual frame pos => exact ⟨valid,actual.symm ▸ h.grants valid,frame.args⟩

theorem Front.pair (h : Front ctx v s) (g : Front ctx v t) (same : Same s t) :
    (∃ l u z, Entrance.Run ctx v s l u false ∧ Entrance.Run ctx v t l z false) ∨
      (Matched v ∧ ∃ l, Route ctx v s l ∧ Route ctx v t l) := by
  obtain ⟨l,i,j,k,left,right⟩ := h.entry.pair g.entry same
  cases k
  · exact .inl ⟨l,i,j,left,right⟩
  obtain ⟨ok,a,sa⟩ := h.next left
  obtain ⟨_,b,sb⟩ := g.next right
  have eq := (h.entry.public g.entry same).args
  rw [h.entry.toSave.preserves.args,g.entry.toSave.preserves.args] at eq
  have arg := sa.trans (eq.trans sb.symm)
  have logEq := (fromEntry h.entry left a).trace (fromEntry g.entry right b)
    (congrArg Entrance.Snapshot.stack arg) (congrArg Entrance.Snapshot.blobs arg)
    (congrArg Entrance.Snapshot.keys arg) (congrArg Entrance.Snapshot.proofs arg)
  refine .inr ⟨ok,_,route h.entry left a,?_⟩
  rw [logEq]
  exact route g.entry right b

#print axioms Front.next
#print axioms Front.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Initialize
