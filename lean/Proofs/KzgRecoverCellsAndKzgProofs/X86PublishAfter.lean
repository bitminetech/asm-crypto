import Proofs.KzgRecoverCellsAndKzgProofs.X86PublishPair

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Publish
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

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
open Crypto.X86_64 (byteView)

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : Cpu} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}

open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.Kzg.Fk20.X86_64 (Session request)
open Reconstruction (Polynomial)
open Duplicate (Core)
open Arena (VectorAt)
variable {rom : Region → Prop} {job : Session} {b : Bool}
attribute [local irreducible] args launch

structure After (c : Context) (l : Layout) (v : Input) (u t : Cpu) : Prop where
  site : t.rip = c.base + 1334#64
  answer : Finish.Answer l v t
  inputs : ∀ i, Unchanged (byteView u.mem) (byteView t.mem) (l.source i)
  saved : Rows.Slots u t
  top : t.regs.get .rsp = (stack u).body
  live : t.ms = none
  link : t.mem.readSize .q (u.regs.get .rsp) = u.mem.readSize .q (u.regs.get .rsp)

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
  refine ⟨site,answer,?_,slots.keep fit (fun q hit => h.result.frame q (a.saved q hit)),?_,h.result.live,?_⟩
  · exact fun i q hit => (h.result.frame q (a.inputs i q hit)).trans (preserved i q hit)
  · rw [h.result.stack,a.ready.fields.1,BitVec.sub_add_cancel,d.sp]
  · rw [Crypto.X86_64.byteView_read64,Crypto.X86_64.byteView_read64]
    exact Crypto.BlsPairingCheck.keep_word (fun q hit =>
      (h.result.frame q (a.link q hit)).trans
        (table.table.outside q (fun bad => Crypto.Kzg.VerifyBlobKzgProofBatch.Caller.above fit q ⟨bad,hit⟩)
          (fun bad => a.space.work q ⟨bad,hit⟩))) a.space.valid

#print axioms Pass.after
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Publish
