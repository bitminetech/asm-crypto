import Proofs.BlsHashToG2Point.RISCVFieldSetup
import Proofs.BlsFpFromBytes64.RISCVEqual

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.Convert

open Crypto.BlsFpFromBytes64 (inputAt octets representative)
open Crypto.BlsFpFromBytes64.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (OwnedTiming PlacedSailTransfer)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (read_field_agree)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)

open Crypto.BlsFp6Mul.RISCV64
  (view view_mem view_register restrictMem restricted_scope restricted_read8 restricted_read64 restricted_exec restore_replay)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpNeg (Words)

private theorem view_words (sc : BorrowScope) (s : CPU) (p : Addr) :
    readWords (view sc s).mem p = readWords s.mem p := by
  simp only [readWords, view_mem, restricted_read64]

private theorem view_input (sc : BorrowScope) (s : CPU) (p : Addr) :
    inputAt (view sc s).mem p = inputAt s.mem p := by
  simp only [inputAt, octets, view_mem, restricted_read8]

private theorem restore_path {start s t : CPU} {sc : BorrowScope} {events : List (List Access)}
    (path : Path start s events t) (actual original : CPU) (entry : s = view sc actual)
    (pc : start.pc = original.pc) :
    ∃ out, Path original actual events out ∧ t = view sc out ∧
      ∀ p, ¬sc.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil => exact ⟨actual, .nil _, entry, fun _ _ => rfl⟩
  | segment im front _ ih =>
    obtain ⟨mid, head, projected, headFrame⟩ := restore_replay front actual entry
    obtain ⟨out, tail, endpoint, tailFrame⟩ := ih mid projected
    have addr : im.addr start = im.addr original := congrArg im.address pc
    rw [addr] at head
    exact ⟨out, .segment im head tail, endpoint, fun p away => (tailFrame p away).trans (headFrame p away)⟩

variable {base : BitVec 64}

structure Run (c : Caller base) (log : List (List Access)) (t : CPU) : Prop where
  path : Path c.cpu c.cpu log t
  result : Result c t
  trace : log = trace c.clipped.cpu
  frame : ∀ p, ¬(scopeAt base c.cpu).exclusive p →
    t.mem.cells p = c.cpu.mem.cells p
  rights : ∀ e ∈ log, ∀ a ∈ e, CallAccess (scopeAt base c.cpu) (memoryEvent a)

theorem execute (c : Caller base) :
    ∃ log t, Run c log t := by

  let sc := scopeAt base c.cpu
  obtain ⟨path,native⟩ := full_execution c.clipped
  have rights := path.borrowed_accesses c.clipped.permissions
  obtain ⟨out,full,projected,frame⟩ := restore_path path (sc := sc) c.cpu c.cpu rfl rfl
  have regs (r : Reg) : out.reg r = (returned c.clipped.cpu).reg r := by
    rw [projected, view_register]
  have ret : out.pc = (returned c.clipped.cpu).pc := (congrArg CPU.pc projected).symm
  have value := native.value
  change (readWords (returned c.clipped.cpu).mem (output c.cpu).base).value =
    representative (BlsFpFromBytes64.reference (inputAt (view sc c.cpu).mem (input c.cpu).base)) at value
  rw [projected, view_words, view_input] at value
  exact ⟨_,out,full,⟨value,(regs _).trans native.status,ret.trans native.pc,(regs _).trans native.stack,
    fun i => (regs _).trans (native.saved i),⟨(regs _).trans native.platform.1,(regs _).trans native.platform.2⟩,
    fun p _ away => frame p away⟩,rfl,frame,rights⟩

theorem pair (c d : Caller base) (same : SamePublic c.cpu d.cpu) :
    ∃ log s t, log.length = traceCount ∧ Run c log s ∧ Run d log t := by
  obtain ⟨e,s,a⟩ := execute c
  obtain ⟨f,t,b⟩ := execute d

  have eq := a.trace.trans ((public_trace c.clipped d.clipped ⟨same.pc,same.stack,same.output,same.input,same.link⟩).trans b.trace.symm)
  subst f
  exact ⟨e,s,t,by rw [a.trace,trace_count],a,b⟩

theorem next {l : Layout} {k : Fin 4} {s t : CPU} {log : List (List Access)}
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

end Crypto.BlsHashToG2Point.RISCV64.Convert
