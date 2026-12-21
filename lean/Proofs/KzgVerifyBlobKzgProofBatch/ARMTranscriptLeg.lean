import Proofs.KzgVerifyBlobKzgProofBatch.ARMEncodeSerial
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCursor

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


structure Context where
  profile : Placement
  base : Address
  parent : BorrowScope

abbrev Events := List InstructionObservation

structure Call (ctx : Context) (l : BlobRow) (y : Bool) (s : State) where
  start : EncodeArgs.Start y l ctx.profile ctx.base s
  ready : EncodeArgs.Resources ctx.parent (Serializer.target ctx.base) l.scratch
    (EncodeArgs.launch y ctx.profile ctx.base s)
  env : BorrowEnvironment ctx.parent (fun _ => True)
  fp : BitVec 32
variable {ctx : Context} {l : BlobRow} {y : Bool} {s t u : State} {time : Nat} {args body : Events}

def Leg (ctx : Context) (l : BlobRow) (y : Bool) (s : State) (time : Nat)
    (args body : Events) (u : State) :=
  args.length = 4 ∧ ∃ (c : Call ctx l y s) (v : l.Valid),
    EncodeArgs.Segment c.start v c.ready (EncodeArgs.stationary ctx.parent) time c.fp args body u

theorem Call.pair (c : Call ctx l y s) (d : Call ctx l y t) (v : l.Valid)
    (stack : s.sp = t.sp) (tick : Nat) :
    ∃ args body u w, Leg ctx l y s tick args body u ∧ Leg ctx l y t tick args body w := by
  obtain ⟨xs,es,u,w,left,right,len⟩ := c.start.pair d.start v c.ready d.ready stack
    (EncodeArgs.stationary ctx.parent) (EncodeArgs.stationary ctx.parent) tick c.fp d.fp
  exact ⟨xs,es,u,w,⟨len,c,v,left⟩,⟨len,d,v,right⟩⟩

theorem Leg.result (leg : Leg ctx l y s time args body u) :
    Transcript.Converted l.scratch l.count l.index y s.mem u.mem ∧
    u.sp = s.sp ∧ u.pc = Serializer.link ctx.base y ∧
    body.length ≤ 268 := by
  obtain ⟨_,_,_,walk⟩ := leg
  exact ⟨walk.value,walk.stack,walk.pc,walk.callRun.bound⟩

#print axioms Call.pair
#print axioms Leg.result
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records
