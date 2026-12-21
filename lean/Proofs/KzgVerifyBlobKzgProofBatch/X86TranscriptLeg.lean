import Proofs.KzgVerifyBlobKzgProofBatch.X86EncodeSerial
import Proofs.KzgVerifyBlobKzgProofBatch.X86Cursor

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Records
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


structure Context where
  profile : Placement
  base : Address
  parent : BorrowScope
  adx : Bool
  auth : Authority

abbrev Events := List Event

structure Call (ctx : Context) (l : BlobRow) (y : Bool) (s : Cpu) where
  start : EncodeArgs.Start y l ctx.profile ctx.base ctx.adx ctx.auth s
  ready : EncodeArgs.Resources ctx.parent (Serializer.target ctx.base) l.scratch
    (EncodeArgs.launch y ctx.profile ctx.base s) ctx.auth
  env : Crypto.X86_64.Environment ctx.parent

variable {ctx : Context} {l : BlobRow} {y : Bool} {s t u : Cpu} {time : Nat} {args body : Events}

def Leg (ctx : Context) (l : BlobRow) (y : Bool) (s : Cpu) (time : Nat)
    (args body : Events) (u : Cpu) :=
  args.length = 6 ∧ ∃ (c : Call ctx l y s) (v : l.Valid),
    EncodeArgs.Segment c.start v c.ready (EncodeArgs.stationary ctx.parent) time args body u

theorem Call.pair (c : Call ctx l y s) (d : Call ctx l y t) (v : l.Valid)
    (stack : PointArgs.sp s = PointArgs.sp t) (tick : Nat) :
    ∃ args body u w, Leg ctx l y s tick args body u ∧ Leg ctx l y t tick args body w := by
  obtain ⟨xs,es,u,w,left,right,len⟩ := c.start.pair d.start v c.ready d.ready stack
    (EncodeArgs.stationary ctx.parent) (EncodeArgs.stationary ctx.parent) tick
  exact ⟨xs,es,u,w,⟨len,c,v,left⟩,⟨len,d,v,right⟩⟩

theorem Leg.result (leg : Leg ctx l y s time args body u) :
    Transcript.Converted l.scratch l.count l.index y (byteView s.mem) (byteView u.mem) ∧
    PointArgs.sp u = PointArgs.sp s ∧ u.rip = Serializer.link ctx.base y ∧
    body.length ≤ Crypto.Kzg.FrToBytes.X86_64.stepBound := by
  obtain ⟨_,_,_,walk⟩ := leg
  exact ⟨walk.value,walk.stack,walk.pc,walk.callRun.bound⟩

#print axioms Call.pair
#print axioms Leg.result
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Records
