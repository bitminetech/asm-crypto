import Proofs.KzgVerifyBlobKzgProofBatch.ARMEncodeInvoke
import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptEntry

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs
open Crypto.Baseline (Address BorrowScope Region Authority)
open Crypto.Kzg.FrToBytes.ARM64

open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Transcript (Converted)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)
open Crypto.ARM64.Linked (LinkedExecution)

variable {parent : BorrowScope} {base : Address} {l : BlobRow} {p : Placement} {y : Bool}
    {s t : State}

structure Segment (h : Start y l p base s) (v : l.Valid) (g : Resources parent (Serializer.target base) l.scratch (launch y p base s))
    (env : BorrowEnvironment parent (fun _ => True)) (time : Nat) (fp : BitVec 32)
    (args body : List InstructionObservation) (u : State) : Prop where
  entry : LinkedExecution (fun _ : Unit => Calls.program p base) s args (launch y p base s)
  callRun : Nested.Run (parent := parent) (h.invoke v g) env time fp body u
  value : Converted l.scratch l.count l.index y s.mem u.mem
  pc : u.pc = Serializer.link base y
  stack : u.sp = s.sp

theorem Start.finish (h : Start y l p base s) (v : l.Valid) (g : Resources parent (Serializer.target base) l.scratch (launch y p base s))
    {env : BorrowEnvironment parent (fun _ => True)} {time : Nat} {fp : BitVec 32}
    {body : List InstructionObservation} {u : State}
    (walk : Nested.Run (parent := parent) (h.invoke v g) env time fp body u) :
    Segment h v g env time fp (log y p base s) body u := by
  obtain ⟨entry,_,ret,_,_,stack,mem,_⟩ := h.enter
  have value := (h.site v g).value walk
  refine ⟨entry,walk,?_,walk.result.returns.trans ret,?_⟩
  · apply value.before v.ready v.range
    change ∀ q, l.scratch.Contains q → (launch y p base s).mem.cells q = _
    rw [mem]
    exact fun _ _ => rfl
  · exact walk.result.abi.stack.trans stack

theorem Start.pair (h : Start y l p base s) (k : Start y l p base t)
    (v : l.Valid) (g : Resources parent (Serializer.target base) l.scratch (launch y p base s))
    (j : Resources parent (Serializer.target base) l.scratch (launch y p base t))
    (sp : s.sp = t.sp)
    (left right : BorrowEnvironment parent (fun _ => True)) (time : Nat) (fp1 fp2 : BitVec 32) :
    ∃ args body u w, Segment h v g left time fp1 args body u ∧
      Segment k v j right time fp2 args body w ∧ args.length = 4 := by
  have eq : (launch y p base s).sp =
      (launch y p base t).sp := by
    rw [h.enter.2.2.2.2.2.1,k.enter.2.2.2.2.2.1,sp]
  obtain ⟨body,u,w,one,two,_⟩ :=
    (h.site v g).pair (k.site v j) eq left right time fp1 fp2
  refine ⟨_,body,u,w,h.finish v g one,?_⟩
  rw [h.trace k sp]
  refine ⟨k.finish v j two,?_⟩
  cases y <;> rfl

#print axioms Start.finish
#print axioms Start.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs
