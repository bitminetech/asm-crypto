import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEncodeInvoke
import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptEntry

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.EncodeArgs
open Crypto.Baseline (Address BorrowScope Region Authority)
open Crypto.Kzg.FrToBytes.RISCV64

open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Transcript (Converted)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort


variable {parent : BorrowScope} {base : Address} {l : BlobRow} {p : Placement} {y : Bool}
    {s t : CPU}

structure Segment (h : Start y l p base s) (v : l.Valid) (g : Resources parent (Serializer.target base) l.scratch (launch y p base s))
    (env : MemorySchedule parent.protected) (time : Nat) (m : Machine)
    (args body : List (List Access)) (f : Machine) (u : CPU) : Prop where
  entry : PointArgs.Path p base s args (launch y p base s)
  callRun : Nested.Run (parent := parent) (h.invoke v g) env time m body f u
  value : Converted l.scratch l.count l.index y s.mem u.mem
  pc : u.pc = Serializer.link base y
  stack : u.reg 2 = s.reg 2

theorem Start.finish (h : Start y l p base s) (v : l.Valid) (g : Resources parent (Serializer.target base) l.scratch (launch y p base s))
    {env : MemorySchedule parent.protected} {time : Nat} {m f : Machine}
    {body : List (List Access)} {u : CPU}
    (walk : Nested.Run (parent := parent) (h.invoke v g) env time m body f u) :
    Segment h v g env time m (log y s) body f u := by
  obtain ⟨entry,_,ret,_,_,stack,mem⟩ := h.enter
  have value := (h.site v g).value walk
  refine ⟨entry,walk,?_,walk.result.pc.trans ret,?_⟩
  · apply value.before v.ready v.range
    change ∀ q, l.scratch.Contains q → (launch y p base s).mem.cells q = _
    rw [mem]
    exact fun _ _ => rfl
  · exact walk.result.stack.trans stack

theorem Start.pair (h : Start y l p base s) (k : Start y l p base t)
    (v : l.Valid) (g : Resources parent (Serializer.target base) l.scratch (launch y p base s))
    (j : Resources parent (Serializer.target base) l.scratch (launch y p base t))
    (sp : s.reg 2 = t.reg 2)
    (left right : MemorySchedule parent.protected) (time : Nat)
    (m₁ m₂ : Machine) (ram : ∀ q, parent.protected q → RAMWindow q 1)
    (board₁ : ScalarBoard m₁) (board₂ : ScalarBoard m₂)
    (init₁ : StateAgrees m₁ (launch y p base s)) (init₂ : StateAgrees m₂ (launch y p base t))
    (code₁ : ∀ b : Image, ScheduledCode left b.bytes (b.address (Serializer.target base)) (launch y p base s))
    (code₂ : ∀ b : Image, ScheduledCode right b.bytes (b.address (Serializer.target base)) (launch y p base t)) :
    ∃ args body f₁ f₂ u w, Segment h v g left time m₁ args body f₁ u ∧
      Segment k v j right time m₂ args body f₂ w ∧ args.length = 5 := by
  have eq : (launch y p base s).reg 2 =
      (launch y p base t).reg 2 := by
    rw [h.enter.2.2.2.2.2.1,k.enter.2.2.2.2.2.1,sp]
  obtain ⟨body,f₁,f₂,u,w,one,two,_⟩ :=
    (h.site v g).pair (k.site v j) eq left right time m₁ m₂ ram board₁ board₂ init₁ init₂ code₁ code₂
  refine ⟨_,body,f₁,f₂,u,w,h.finish v g one,?_⟩
  rw [h.trace k sp]
  refine ⟨k.finish v j two,?_⟩
  cases y <;> rfl

#print axioms Start.finish
#print axioms Start.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.EncodeArgs
