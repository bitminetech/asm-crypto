import Proofs.KzgRecoverCellsAndKzgProofs.X86PublishFields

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

theorem Ready.link (r : Ready c s) (bank : Core l v u ys s)
    (q : Address) (away : ¬(stack u).returnSlot.Contains q) :
    (byteView (launch c s).mem).cells q = (byteView s.mem).cells q := by
  have valid : (stack u).returnSlot.Valid := by
    rw [← Stack.slice_link]
    exact Crypto.HMACSHA256.regionSlice_valid _ _ _ (Stack.valid bank.data.table.room.space.room)
      (by change 2352 + 8 ≤ 2448; decide)
  rw [r.pushed,Crypto.X86_64.byteView_write64,bank.sp]
  exact Crypto.BlsPairingCheck.outside_store _ _ valid q away


theorem Ready.frame (r : Ready c s) (d : Polynomial c l v u ys s) :
    Impact l v (stack u) .temporary (byteView s.mem) (byteView (launch c s).mem) :=
  ⟨fun q _ link _ => r.link d.toCore q link⟩

theorem Ready.request_eq (r : Ready c s) (d : Polynomial c l v u ys s) :
    request (launch c s) = l.child v := by
  obtain ⟨_,a0,a1,a2,a3,a4,_⟩ := r.fields
  have main := d.regs
  simp only [Factors.main,Factors.expected,bank,Prod.mk.injEq] at main
  obtain ⟨_,settings,work,result,proofs⟩ := main
  unfold request
  rw [a0,a1,a2,a3,a4,settings,result,proofs,d.work,d.roots]
  simp [Layout.child,Arena.base,Arena.offset,BatchImages.Workspace.slot,Crypto.HMACSHA256.regionSlice,
    Layout.scratch,BitVec.add_assoc]

theorem Ready.atCall (r : Ready c s) (d : Polynomial c l v u ys s)
    (base : job.base = Publish.target c) (req : job.req = request (launch c s)) :
    Finish.AtCall l v c.base job (launch c s) := by
  have room := d.data.table.room
  have poly := (r.frame d).vector room (by intro e;cases e) rfl d.buffer
  exact ⟨room.ready,d.data.canonical,base,req.trans (r.request_eq d),
    recovered_buffer room.ready d.data.parsed poly,r.fields.2.2.2.2.2.2.1⟩

#print axioms Ready.link
#print axioms Ready.frame
#print axioms Ready.request_eq
#print axioms Ready.atCall
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Publish
