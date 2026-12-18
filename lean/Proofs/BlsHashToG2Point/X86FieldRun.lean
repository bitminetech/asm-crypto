import Proofs.BlsHashToG2Point.X86FieldSetup
import Proofs.BlsFpFromBytes64.X86Equal

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.X86_64.Convert

open Crypto.BlsFpFromBytes64 (inputAt octets representative)
open Crypto.BlsFpFromBytes64.X86_64
variable {profile : Profile}

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event byteView ReportedAccess platformState savedReg)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (read_field_agree)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.FrFromDigest.X86_64 (observe)



variable {base : BitVec 64}

structure Run (c : Caller profile base) (log : List Event) (t : Cpu) : Prop where
  path : LinkedReplay (family profile base) c.clipped.authority c.cpu log t
  result : NativeResult c.clipped t
  trace : CallTrace c.clipped log
  frame : ∀ p, ¬(scopeAt profile base c.cpu).exclusive p →
    (byteView t.mem).cells p = (byteView c.cpu.mem).cells p
  rights : ∀ e ∈ log, CallAccess (scopeAt profile base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2)

theorem execute (c : Caller profile base) :
    ∃ log t, Run c log t := by

  obtain ⟨log,path,native,trace⟩ := full_execution c.clipped
  refine ⟨log,_,path,native,trace,?_,path.borrowed_accesses c.clipped.permissions⟩
  intro p away
  have keep := path.keeps_unwritable p (fun w => away (c.clipped.permissions.write p w))
  change some (none, (returned profile c.clipped.cpu).mem.read p) = some (none, c.clipped.cpu.mem.read p)
  rw [keep]

theorem pair (c d : Caller profile base) (same : SamePublic c.cpu d.cpu) :
    ∃ log s t, log.length = traceCount profile ∧ Run c log s ∧ Run d log t := by
  obtain ⟨e,s,a⟩ := execute c
  obtain ⟨f,t,b⟩ := execute d

  obtain ⟨eBody,eTail,ebA,etA,eEq⟩ := a.trace.observed
  obtain ⟨fBody,fTail,ebB,etB,fEq⟩ := b.trace.observed
  have eq : e = f := by
    rw [eEq,fEq,body_public c.clipped d.clipped same ebA ebB,
      tail_public c.clipped d.clipped same a.trace.body b.trace.body etA etB]
  rw [← eq] at b
  exact ⟨e,s,t,call_count _ a.trace,a,b⟩

theorem next {l : Layout} {k : Fin 4} {auth : Authority} {s t : Cpu} {log : List Event}
    (h : Setup l k profile auth base s) (run : Run (caller h) log t)
    (data : Fields l (byteView s.mem) k.val) : Fields l (byteView t.mem) (k.val+1) := by
  apply Fields.next h.room.valid data
  · apply h.room.frame
    intro p stk dst
    apply run.frame
    intro hit
    change (output s).Contains p ∨ (stack s).Contains p at hit
    rw [h.dst] at hit
    exact hit.elim dst stk
  · have val := run.result.value
    change (readWords (byteView t.mem) (output s).base).value =
      representative (BlsFpFromBytes64.reference (inputAt (byteView s.mem) (input s).base)) at val
    rw [h.src,h.dst] at val
    exact val

#print axioms execute
#print axioms pair
#print axioms next

end Crypto.BlsHashToG2Point.X86_64.Convert
