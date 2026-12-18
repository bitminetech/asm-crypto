import Proofs.BlsHashToG2Point.ARMFieldSetup
import Proofs.BlsFpFromBytes64.ARMEqual

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.ARM64.Convert

open Crypto.BlsFpFromBytes64 (inputAt octets representative)
open Crypto.BlsFpFromBytes64.ARM64
open Arm64
open Crypto.Baseline Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (read_field_agree)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.AES128CTR.ARM64 (RegisterFrame)
open Crypto.BlsFp12Mul.ARM64
  (view view_mem view_reg view_scoped code_view restrict_byte_read restrict_byte_write restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read8 restricted_read64)

private theorem view_words (sc : BorrowScope) (s : State) (p : Word) :
    readWords (view sc s).mem p = readWords s.mem p := by
  simp only [readWords, view_mem, restricted_read64]

private theorem view_input (sc : BorrowScope) (s : State) (p : Word) :
    inputAt (view sc s).mem p = inputAt s.mem p := by
  simp only [inputAt, octets, view_mem, restricted_read8]

private theorem lift_result {base : Word} (c : Caller base) {before serial native out : State}
    (model : Completed c.clipped before serial)
    (preserved : RegisterFrame platform c.clipped.cpu serial)
    (restore : serial = view (scopeAt base c.cpu) native)
    (stateEq : CPUProjection native = CPUProjection out)
    (cells : SameCellsOn (scopeAt base c.cpu).protected native.mem out.mem)
    (frame : ∀ p, ¬(scopeAt base c.cpu).exclusive p → native.mem.cells p = c.cpu.mem.cells p) :
    Result c out := by
  have cpu : CPUProjection serial = CPUProjection out := by rw [restore]; exact stateEq
  have regs (r : Reg) : out.readReg64 r = serial.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun s : State => s.readReg64 r) cpu).symm
  have words : readWords out.mem (output c.cpu).base = readWords native.mem (output c.cpu).base :=
    (read_field_agree _ c.outputValid (fun p h => cells p (.inr (.inl h)))).symm
  have numeric := model.value
  change (readWords serial.mem (output c.cpu).base).value =
    representative (BlsFpFromBytes64.reference (inputAt (view (scopeAt base c.cpu) c.cpu).mem (input c.cpu).base)) at numeric
  rw [restore, view_words, view_input] at numeric
  exact ⟨(congrArg Crypto.BlsFpNeg.Words.value words).trans numeric, (regs .x0).trans model.status,
    (congrArg State.pc cpu).symm.trans model.pc, (congrArg State.sp cpu).symm.trans model.sp,
    (congrArg State.status cpu).symm.trans model.live, fun r => (regs _).trans (model.savedRegs r),
    ⟨(regs .x18).trans (preserved.regs 18#5 (by decide)), (congrArg State.vregs cpu).symm.trans preserved.vectors,
      (congrArg State.fpsr cpu).symm.trans preserved.fpsr,
      (congrArg State.tpidrEl0 cpu).symm.trans preserved.threadPointer⟩,
    fun p held outside => (cells p held).symm.trans (frame p outside)⟩

variable {base : BitVec 64}

structure Run (c : Caller base) (log : List InstructionObservation) (t : Arm64.State) : Prop where
  path : LinkedExecution (imageAt base) c.cpu log t
  result : Result c t
  trace : Transcript base c.clipped.cpu log
  frame : ∀ p, ¬(scopeAt base c.cpu).exclusive p →
    t.mem.cells p = c.cpu.mem.cells p
  rights : ∀ e ∈ log, CallAccess (scopeAt base c.cpu) (observedAccessEvent e)

theorem execute (c : Caller base) :
    ∃ log t, Run c log t := by

  obtain ⟨events,path,result,trace⟩ := serial_run c.clipped
  have access := path.borrowed_accesses c.clipped.permissions
  obtain ⟨native,actual,restored,frame⟩ := restore_linked_path path c.cpu rfl
  exact ⟨events,native,actual,lift_result c result (completed_platform c.clipped.cpu)
    restored rfl (fun _ _ => rfl) frame,trace,frame,access⟩

theorem pair (c d : Caller base) (same : SamePublic c.cpu d.cpu) :
    ∃ log s t, log.length = 1001 ∧ Run c log s ∧ Run d log t := by
  obtain ⟨e,s,a⟩ := execute c
  obtain ⟨f,t,b⟩ := execute d

  have eq := public_trace c.clipped d.clipped ⟨same.pc,same.stack,same.source,same.destination,same.link⟩ a.trace b.trace
  subst f
  exact ⟨e,s,t,transcript_count a.trace,a,b⟩

theorem next {l : Layout} {k : Fin 4} {s t : Arm64.State} {log : List InstructionObservation}
    (h : Setup l k base s) (run : Run (caller h) log t)
    (data : Fields l s.mem k.val) : Fields l t.mem (k.val+1) := by
  apply Fields.next h.room.valid data
  · apply h.room.frame
    intro p stk dst
    apply run.frame
    intro hit
    change (output s).Contains p ∨ (stack s).Contains p at hit
    rw [h.dst] at hit
    exact hit.elim dst stk
  · have val := run.result.value
    change (readWords t.mem (output s).base).value =
      representative (BlsFpFromBytes64.reference (inputAt s.mem (input s).base)) at val
    rw [h.src,h.dst] at val
    exact val

#print axioms execute
#print axioms pair
#print axioms next

end Crypto.BlsHashToG2Point.ARM64.Convert
