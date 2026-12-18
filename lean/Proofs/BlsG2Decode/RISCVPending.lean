import Proofs.BlsG2Decode.RISCVCalls
import Proofs.BlsG2Decode.RISCVAdmission
import Proofs.BlsG2Decode.RISCVFinish

set_option maxRecDepth 22000

namespace Crypto.BlsG2Decode.RISCV64

open Crypto.RISCV64 (CPU Addr Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees SystemRegistersAgree)
open Crypto.Baseline (BorrowScope CallAccess Region)
open Crypto.AES128CTR.RISCV64 (observations runDecoded)
open Crypto.BlsG2Uncompress.RISCV64 (callerBytes)
open Crypto.BlsG2Double (readPoint)
open Crypto.BlsFp12Conjugate (slice slices_disjoint slice_inside)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

structure Pending (base : Addr) (initial s : CPU) : Prop where
  stack : s.reg 2#5 = initial.reg 2#5 - 416#64
  destination : s.reg 18#5 = initial.reg 11#5
  gp : s.reg 3#5 = initial.reg 3#5
  tp : s.reg 4#5 = initial.reg 4#5
  saved : Saved initial s
  outside : ∀ p, (scopeAt base initial).protected p → ¬(fullStack initial).Contains p →
    s.mem.cells p = initial.mem.cells p

theorem Pending.advance {base : Addr} {initial s t : CPU} (hold : Pending base initial s)
    (h : CallerMemory initial)
    (stack : t.reg 2#5 = s.reg 2#5) (dst : t.reg 18#5 = s.reg 18#5)
    (gp : t.reg 3#5 = s.reg 3#5) (tp : t.reg 4#5 = s.reg 4#5)
    (memory : ∀ p, (scopeAt base initial).protected p →
      (¬(fullStack initial).Contains p ∨ (savedSlot initial).Contains p) →
      t.mem.cells p = s.mem.cells p) :
    Pending base initial t :=
  ⟨stack.trans hold.stack,dst.trans hold.destination,gp.trans hold.gp,tp.trans hold.tp,
    fun p hit => (memory p (.inr (.inl (saved_inside h hit))) (.inr hit)).trans (hold.saved p hit),
    fun p held outside => (memory p held (.inl outside)).trans (hold.outside p held outside)⟩

theorem pending_launch {base : Addr} {s u : CPU} (h : CallerMemory s) (pc : s.pc = base)
    (agree : BorrowAgreement (scopeAt base s).protected (runDecoded parserLaunch s) u) :
    Pending base s u := by
  have entry := launch_parser_effect pc
  refine ⟨(native_agree_reg agree _).trans entry.stack, (native_agree_reg agree _).trans entry.output, ?_, ?_,
    saved_after_launch h entry agree, ?_⟩
  · exact (native_agree_reg agree _).trans (Crypto.AES128CTR.RISCV64.run_keeps_register _ _ _ (by decide +kernel))
  · exact (native_agree_reg agree _).trans (Crypto.AES128CTR.RISCV64.run_keeps_register _ _ _ (by decide +kernel))
  · intro p held outside
    exact (agree.memory p held).symm.trans
      (capture_outside h entry p (fun hit => outside (saved_inside h hit)))

structure ParserExit (base : Addr) (initial out : CPU) : Prop where
  pending : Pending base initial out
  pc : out.pc = base + 38#64
  status : out.reg 10#5 = BlsG2Uncompress.status (callerBytes initial)
  scratch : ∀ point, BlsG2Uncompress.reference (callerBytes initial) = some point →
    readPoint out.mem (pointSlot initial).base = point


theorem Pending.shared {base : Addr} {initial s : CPU} (hold : Pending base initial s)
    (res : Resources base initial) (p : Addr) (hit : (scopeAt base initial).shared p) :
    s.mem.cells p = initial.mem.cells p :=
  hold.outside p (.inl hit) (fun work => res.separated p (.inl work) hit)

theorem parser_enter {base : Addr} {s t : CPU} {env : MemorySchedule (scopeAt base s).protected}
    {i : Nat} {m n : Machine} {e : List (List Access)} (res : Resources base s) (pc : s.pc = base)
    (path : Path (scopeAt base s) env i m s e n t)
    (agree : BorrowAgreement (scopeAt base s).protected (runDecoded parserLaunch s) t) :
    Pending base s t ∧ ParserReady base s t := by
  have h := pending_launch res.memory pc agree
  have start := launch_parser_effect pc
  exact ⟨h, ⟨⟨h.stack, (native_agree_reg agree _).trans start.input,
    (native_agree_reg agree _).trans start.scratch⟩,
    agree.pc.symm.trans start.pc, (native_agree_reg agree _).trans start.link, h.shared res,
    path.read_stack res.memory.readStack, path.write_stack res.memory.writeStack⟩⟩

theorem parser_exit {base : Addr} {initial t : CPU} {env : MemorySchedule (scopeAt base initial).protected}
    {i : Nat} {m n : Machine} {e : List (List Access)} {c : BlsG2Uncompress.RISCV64.Invocation (parserBase base)}
    (res : Resources base initial) (hold : Pending base initial c.cpu)
    (ready : ParserReady base initial c.cpu)
    (run : Borrowed (scopeAt base initial) (BlsG2Uncompress.RISCV64.scope (parserBase base) c.cpu)
      env i m c.cpu e n t)
    (done : BlsG2Uncompress.RISCV64.ImageResult c t) : ParserExit base initial t := by
  have valid := full_stack_valid res.memory
  have same := parser_encoding res ready
  have dst : t.reg 18#5 = c.cpu.reg 18#5 := done.abi.saved (3 : Fin 13)
  refine ⟨hold.advance res.memory done.result.stack dst (done.fixed _ (by decide)) (done.fixed _ (by decide)) ?_,
    done.returned.trans ready.returnPC, by rw [done.result.status, same], ?_⟩
  · intro p held region
    apply run.frame p held
    intro owned
    rcases region with away | saved
    · exact away (parser_region ready.toParserPosition valid p owned)
    have endSlot : (Core.riscv.slot (initial.reg 2) .saved).Contains p := by
      exact Crypto.HMACSHA256.regionSlice_subset _ 3792 104 3792 112 valid (by decide) (by decide)
        (by change _ ≤ 3904; decide) p saved
    rcases owned with work | point
    · rw [ready.toParserPosition.frame] at work
      exact Core.riscv.separate _ valid .parser .saved (by decide) p ⟨work, endSlot⟩
    · change (callerOutput c.cpu).Contains p at point
      rw [ready.toParserPosition.point] at point
      exact Core.riscv.separate _ valid .point .saved (by decide) p ⟨point, endSlot⟩
  · intro point ref
    rw [← ready.scratch]
    exact done.result.coordinates point (by rw [same]; exact ref)

#print axioms Pending.advance
#print axioms pending_launch
#print axioms Pending.shared
#print axioms parser_enter
#print axioms parser_exit

end Crypto.BlsG2Decode.RISCV64
