import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEncodePair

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

open Crypto.RISCV64 (BorrowAgreement)
open private transport from Proofs.KzgFrToBytes.RISCVEqual

/- The auxiliary scheduled execution determines the public trace. The serial
   continuation uses exactly the CPU obtained by the five replay segments,
   so changes made by the auxiliary environment cannot enter the next row. -/
structure Serial (parent : BorrowScope) (c : Invocation base) (body : List (List Access)) (u : CPU) : Prop where
  fixed : Nested.Fixed c body
  finalState : u = finished c
  result : Result c u
  kept : ∀ q, parent.protected q → ¬(scope base c.cpu).exclusive q → u.mem.cells q = c.cpu.mem.cells q
  bound : body.length ≤ stepBound

structure Recorded (h : Start y l p base s) (v : l.Valid)
    (g : Resources parent (Serializer.target base) l.scratch (launch y p base s))
    (env : MemorySchedule parent.protected) (time : Nat) (m : Machine)
    (args body : List (List Access)) (f : Machine) (u : CPU) : Prop where
  scheduled : ∃ t, Segment h v g env time m args body f t
  entry : PointArgs.Path p base s args (launch y p base s)
  callRun : Serial parent (h.invoke v g) body u
  value : Converted l.scratch l.count l.index y s.mem u.mem
  pc : u.pc = Serializer.link base y
  stack : u.reg 2 = s.reg 2

theorem Segment.record {h : Start y l p base s} {v : l.Valid}
    {g : Resources parent (Serializer.target base) l.scratch (launch y p base s)}
    {env : MemorySchedule parent.protected} {time : Nat} {m f : Machine} {args body}
    (run : Segment h v g env time m args body f t) :
    Recorded h v g env time m args body f (finished (h.invoke v g)) := by
  let c := h.invoke v g
  obtain ⟨a,b,d,e,z,path,_⟩ := run.callRun.fixed
  have result : Result c (finished c) := transport path (BorrowAgreement.refl _ _)
  obtain ⟨_,product⟩ := path.product
  have serial : Serial parent c body (finished c) :=
    ⟨run.callRun.fixed,rfl,result,fun q _ off => c.finished_frame product path.result q off,run.callRun.bound⟩
  have site := h.site v g
  have value : Converted l.scratch l.count l.index y c.cpu.mem (finished c).mem := by
    apply Transcript.converted
    · intro q hit away
      refine serial.kept q (site.held q hit) ?_
      rintro (dest | frame)
      · exact away (site.output ▸ dest)
      · exact site.apart q ⟨frame,hit⟩
    · rw [← site.output,← site.input]
      exact result.bytes
  obtain ⟨_,_,ret,_,_,stack,mem⟩ := h.enter
  refine ⟨⟨t,run⟩,run.entry,serial,?_,result.pc.trans ret,result.stack.trans stack⟩
  apply value.before v.ready v.range
  change ∀ q, l.scratch.Contains q → (launch y p base s).mem.cells q = _
  rw [mem]
  exact fun _ _ => rfl

#print axioms Segment.record
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.EncodeArgs
