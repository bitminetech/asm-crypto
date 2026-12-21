import Proofs.KzgRecoverCellsAndKzgProofs.ARMPublishPair

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Publish
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path)
open Transform (Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.BlsMillerLoop (Stack Unchanged)
open EthLib.Cryptography.Bls (Fr)
open Arena (area Impact)
open Short (Domain Holds polynomial digit value)
open Pipeline (absent)

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : State} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}

open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.Kzg.Fk20.ARM64 (Session request)
open Reconstruction (Polynomial)
open Duplicate (Core)
open Arena (VectorAt)
variable {rom : Region → Prop} {job : Session} {b : Bool}
attribute [local irreducible] args launch

structure After (c : Context) (l : Layout) (v : Input) (u t : State) : Prop where
  site : t.pc = c.base + 1072#64
  answer : Finish.Answer l v t
  inputs : ∀ i, Unchanged u.mem t.mem (l.source i)
  saved : Rows.Slots u t
  top : t.sp = (stack u).body
  live : t.status = .Running

variable {a : Permit rom job c l v u s}

theorem Pass.after (h : Pass a xs log t) (d : Polynomial c l v u ys s) : After c l v u t := by
  have room := d.data.table.room
  have fit := room.space.room
  have table := d.data.change (a.ready.frame d) (by intro e;cases e)
  have preserved := (table.table.outside.unpublished room.space).2.2
  have fixed : Rows.Kept u s (launch c s) :=
    ((a.ready.frame d).locals room).sub (Entrance.split fit).savedLocal
  have slots := d.slots.keep fit fixed
  obtain ⟨site,answer⟩ := (a.ready.atCall d a.base a.requestEq).answer h.result
  refine ⟨site,answer,?_,slots.keep fit (fun q hit => h.result.frame q (a.saved q hit)),?_,h.result.live⟩
  · exact fun i q hit => (h.result.frame q (a.inputs i q hit)).trans (preserved i q hit)
  · exact h.result.stack.trans (a.ready.fields.1.trans d.sp)

#print axioms Pass.after
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Publish
