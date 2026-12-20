import Proofs.KzgVerifyBlobKzgProofBatch.X86EncodeInvoke
import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptEntry

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.EncodeArgs
open Crypto.Baseline (Address BorrowScope Region Authority)
open Crypto.Kzg.FrToBytes.X86_64

open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Transcript (Converted)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)
open Crypto.X86_64.Linked (LinkedReplay)

variable {parent : BorrowScope} {base : Address} {l : BlobRow} {p : Placement} {y : Bool}
    {adx : Bool} {rights other : Authority} {s t : Cpu}

structure Segment (h : Start y l p base adx rights s) (v : l.Valid) (g : Resources parent (Serializer.target base) l.scratch (launch y p base s) rights)
    (env : Crypto.X86_64.Environment parent) (time : Nat)
    (args body : List Event) (u : Cpu) : Prop where
  entry : LinkedReplay (Block.family (Calls.bytes adx p) base) rights s args (launch y p base s)
  callRun : Nested.Run (parent := parent) (h.invoke v g) env time body u
  value : Converted l.scratch l.count l.index y (byteView s.mem) (byteView u.mem)
  pc : u.rip = Serializer.link base y
  stack : PointArgs.sp u = PointArgs.sp s

theorem Start.finish (h : Start y l p base adx rights s) (v : l.Valid) (g : Resources parent (Serializer.target base) l.scratch (launch y p base s) rights)
    {env : Crypto.X86_64.Environment parent} {time : Nat}
    {body : List Event} {u : Cpu}
    (walk : Nested.Run (parent := parent) (h.invoke v g) env time body u) :
    Segment h v g env time (fullLog y p s) body u := by
  obtain ⟨entry,_,ret,_,_,stack,mem,_⟩ := h.enter
  have value := (h.site v g).value walk
  refine ⟨entry,walk,?_,walk.result.pc.trans ret,?_⟩
  · apply value.before v.ready v.range
    change ∀ q, l.scratch.Contains q → (byteView (launch y p base s).mem).cells q = _
    rw [mem,Crypto.X86_64.byteView_write64]
    intro q hit
    exact BlsPairingCheck.outside_store (byteView s.mem) _ h.safe q (fun m => h.free q ⟨m,hit⟩)
  · have back : PointArgs.sp u = PointArgs.sp (launch y p base s) + 8#64 := walk.result.stack
    rw [back,stack];bv_omega

theorem Start.pair (h : Start y l p base adx rights s) (k : Start y l p base adx other t)
    (v : l.Valid) (g : Resources parent (Serializer.target base) l.scratch (launch y p base s) rights)
    (j : Resources parent (Serializer.target base) l.scratch (launch y p base t) other)
    (sp : PointArgs.sp s = PointArgs.sp t)
    (left right : Crypto.X86_64.Environment parent) (time : Nat) :
    ∃ args body u w, Segment h v g left time args body u ∧
      Segment k v j right time args body w ∧ args.length = 6 := by
  have eq : PointArgs.sp (launch y p base s) =
      PointArgs.sp (launch y p base t) := by
    rw [h.enter.2.2.2.2.2.1,k.enter.2.2.2.2.2.1,sp]
  obtain ⟨body,u,w,one,two,_⟩ :=
    (h.site v g).pair (k.site v j) eq left right time
  refine ⟨_,body,u,w,h.finish v g one,?_⟩
  rw [h.trace k sp]
  refine ⟨k.finish v j two,?_⟩
  cases y <;> rfl

#print axioms Start.finish
#print axioms Start.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.EncodeArgs
