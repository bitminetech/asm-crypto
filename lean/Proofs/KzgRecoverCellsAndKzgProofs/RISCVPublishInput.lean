import Proofs.KzgRecoverCellsAndKzgProofs.RISCVPublishFields

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Publish
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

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

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : CPU} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}

open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.Kzg.Fk20.RISCV64 (Session request)
open Reconstruction (Polynomial)
open Duplicate (Core)
open Arena (VectorAt)
variable {rom : Region → Prop} {job : Session} {b : Bool}
attribute [local irreducible] args launch

theorem Ready.link (r : Ready c s) (_d : Core l v u ys s)
    (q : Address) (_away : ¬(stack u).returnSlot.Contains q) :
    (launch c s).mem.cells q = s.mem.cells q := congrFun r.stable q


theorem Ready.frame (r : Ready c s) (d : Polynomial c l v u ys s) :
    Impact l v (stack u) .temporary s.mem (launch c s).mem :=
  ⟨fun q _ link _ => r.link d.toCore q link⟩

theorem Ready.request_eq (r : Ready c s) (d : Polynomial c l v u ys s) :
    request (launch c s) = l.child v := by
  obtain ⟨_,a0,a1,a2,a3,a4,_⟩ := r.fields
  have main := d.regs
  simp only [Factors.main,Factors.expected,bank,Prod.mk.injEq] at main
  obtain ⟨_,settings,work,result,proofs,r9⟩ := main
  change (⟨(launch c s).reg 10,(launch c s).reg 11,(launch c s).reg 12,(launch c s).reg 13,(launch c s).reg 14⟩ : Fk20.Request) = _
  rw [a0,a1,a2,a3,a4,settings,result,proofs,r9,d.roots]
  simp [Layout.child,Arena.base,Arena.offset,BatchImages.Workspace.slot,Crypto.HMACSHA256.regionSlice,
    Layout.scratch,BitVec.add_assoc]

theorem Ready.atCall (r : Ready c s) (d : Polynomial c l v u ys s)
    (base : job.base = target c) (req : job.req = request (launch c s)) :
    Finish.AtCall l v c.base job (launch c s) := by
  have room := d.data.table.room
  have poly := (r.frame d).vector room (by intro e;cases e) rfl d.buffer
  exact ⟨room.ready,d.data.canonical,base,req.trans (r.request_eq d),
    recovered_buffer room.ready d.data.parsed poly,r.fields.2.2.2.2.2.2.1⟩

#print axioms Ready.link
#print axioms Ready.frame
#print axioms Ready.request_eq
#print axioms Ready.atCall
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Publish
