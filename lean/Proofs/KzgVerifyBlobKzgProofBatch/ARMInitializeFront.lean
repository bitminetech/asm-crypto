import Proofs.KzgVerifyBlobKzgProofBatch.ARMInitializeEntry

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.BatchImages.ARM64 (leave leave_effect frameBase)
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine run_append)

open Crypto.ARM64.Linked (LinkedExecution)


open Dispatch (Placement)


open Records (Context Events)


open Entrance (Entry Matched Same opened)
attribute [local irreducible] cpu Entrance.cpu opened first
variable {ctx : Context} {s t u z : State} {v : Input} {e : Events}

structure Front (ctx : Context) (v : Input) (s : State) : Prop where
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
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize
