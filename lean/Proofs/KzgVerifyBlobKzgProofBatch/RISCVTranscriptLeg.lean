import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEncodeSerial
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCursor

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

structure Context where
  profile : Placement
  base : Address
  parent : BorrowScope

abbrev Events := List (List Access)

structure Call (ctx : Context) (l : BlobRow) (y : Bool) (s : CPU) where
  start : EncodeArgs.Start y l ctx.profile ctx.base s
  ready : EncodeArgs.Resources ctx.parent (Serializer.target ctx.base) l.scratch
    (EncodeArgs.launch y ctx.profile ctx.base s)
  env : MemorySchedule ctx.parent.protected
  machine : Machine
  ram : ∀ q, ctx.parent.protected q → RAMWindow q 1
  board : ScalarBoard machine
  initial : StateAgrees machine (EncodeArgs.launch y ctx.profile ctx.base s)
  code : ∀ b : Image, ScheduledCode env b.bytes (b.address (Serializer.target ctx.base))
    (EncodeArgs.launch y ctx.profile ctx.base s)
variable {ctx : Context} {l : BlobRow} {y : Bool} {s t u : CPU} {time : Nat} {args body : Events}

def Leg (ctx : Context) (l : BlobRow) (y : Bool) (s : CPU) (time : Nat)
    (args body : Events) (u : CPU) :=
  args.length = 5 ∧ ∃ (c : Call ctx l y s) (v : l.Valid) (f : Machine),
    EncodeArgs.Recorded c.start v c.ready c.env time c.machine args body f u

theorem Call.pair (c : Call ctx l y s) (d : Call ctx l y t) (v : l.Valid)
    (stack : s.reg 2 = t.reg 2) (tick : Nat) :
    ∃ args body u w, Leg ctx l y s tick args body u ∧ Leg ctx l y t tick args body w := by
  obtain ⟨xs,es,f,g,u,w,left,right,len⟩ := c.start.pair d.start v c.ready d.ready stack c.env d.env tick
    c.machine d.machine c.ram c.board d.board c.initial d.initial c.code d.code
  exact ⟨xs,es,_,_,⟨len,c,v,f,left.record⟩,⟨len,d,v,g,right.record⟩⟩

theorem Leg.result (leg : Leg ctx l y s time args body u) :
    Transcript.Converted l.scratch l.count l.index y s.mem u.mem ∧
    u.reg 2 = s.reg 2 ∧ u.pc = Serializer.link ctx.base y ∧
    body.length ≤ Crypto.Kzg.FrToBytes.RISCV64.stepBound := by
  obtain ⟨_,_,_,_,walk⟩ := leg
  exact ⟨walk.value,walk.stack,walk.pc,walk.callRun.bound⟩

#print axioms Call.pair
#print axioms Leg.result
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records
