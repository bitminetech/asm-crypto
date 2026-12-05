import Proofs.KzgFrPow.X86Output
import Proofs.KzgFrInverse.X86ReturnProof

noncomputable section

set_option autoImplicit false

namespace Crypto.Kzg.FrPow.X86_64

open X86 Crypto.Baseline
open Crypto.Kzg.FrInverse.X86_64
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (returnCode savedBase savedOffset HmacRoutine frame_saved_word)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.X86_64 (Event byteView savedReg)
open Crypto.P256.ModAdd.X86_64 (readLimbs)

def serial (s : Cpu) := execute (returnCode 72#64 4) (outputCopied s)
def finishEvents (s : Cpu) : List Event := publicEvents (returnCode 72#64 4) (outputCopied s)
def serialEvents (s : Cpu) : List Event := throughOutputEvents s ++ finishEvents s

theorem Invocation.final_cells {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) (p : Val)
    (away : ¬(outputArea c.cpu).Contains p) (stack : ¬(totalStack c.cpu).Contains p) :
    (byteView (outputCopied c.cpu).mem).cells p = (byteView c.cpu.mem).cells p :=
  (c.output_keeps p away (fun hit => stack (c.inside_stack 0 112 (by decide) p hit))).trans (c.initial_memory p stack)

private theorem Invocation.saved_word {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) (i : Fin 6) :
    (outputCopied c.cpu).mem.readSize .q ((innerSaves c.cpu).base + BitVec.ofNat 64 (savedOffset i)) =
      c.cpu.regs.get (savedReg i) := by
  have fit : savedOffset i + 8 ≤ 48 := by unfold savedOffset; have := i.isLt; omega
  have held := read64_in_region (innerSaves c.cpu) (c.slice_valid 120 48 (by decide)) (savedOffset i) fit
    (m := (outputCopied c.cpu).mem) (n := (savedPowerFrame c.cpu).mem) (by
      intro p hit
      have stack := c.inside_stack 120 48 (by decide) p hit
      have away (lo width : Nat) (below : lo + width ≤ 120) :
          ¬(regionSlice (totalStack c.cpu) lo width).Contains p :=
        fun seen => c.slice_disjoint lo width 120 48 (by omega) (by decide) (Or.inl below) p ⟨seen, hit⟩
      exact (c.output_keeps p (fun seen => c.stackOutput p ⟨stack, seen⟩) (away 0 112 (by decide))).trans
        ((copy32_frame (c.slice_valid 48 32 (by decide)) rfl c.one_copy_memory p (away 48 32 (by decide))).trans
          (copy32_frame (c.slice_valid 80 32 (by decide)) rfl c.base_copy_memory p (away 80 32 (by decide)))))
  have start : (innerSaves c.cpu).base = savedBase c.cpu := by
    change c.cpu.regs.get .rsp - 168#64 + 120#64 = c.cpu.regs.get .rsp - 48#64
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  exact held.trans (start.symm ▸ frame_saved_word HmacRoutine.entry c.cpu i)

private theorem Invocation.return_base {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    (outputCopied c.cpu).regs.get .rsp + 72#64 = (innerSaves c.cpu).base := by
  rw [c.output_regs.2.1]
  change (totalStack c.cpu).base + 48#64 + 72#64 = (totalStack c.cpu).base + 120#64
  rw [BitVec.add_assoc]
  rfl

private theorem Invocation.return_slot {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    (outputCopied c.cpu).regs.get .rsp + 72#64 + 48#64 = c.cpu.regs.get .rsp := by
  rw [c.return_base]
  change (totalStack c.cpu).base + 120#64 + 48#64 = _
  rw [BitVec.add_assoc]
  exact BitVec.sub_add_cancel _ _

theorem Invocation.return_link {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    (outputCopied c.cpu).mem.readSize .q ((outputCopied c.cpu).regs.get .rsp + 72#64 + 48#64) =
      c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) := by
  rw [c.return_slot]
  have read := read64_in_region (linkedReturn c.cpu) c.returnExtent 0 (by change 8 ≤ 8; decide)
    (m := (outputCopied c.cpu).mem) (n := c.cpu.mem) (by
      intro p h
      exact c.final_cells p (fun hit => c.outputReturn p ⟨hit, h⟩) (fun hit => c.returnSeparate p ⟨hit, h⟩))
  simpa only [linkedReturn, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using read

structure SerialResult {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) (s : Cpu) : Prop where
  pc : s.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : s.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  preserved : ∀ i : Fin 6, s.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  result : (readLimbs s.mem (outputArea c.cpu).base).value = answer c.cpu
  frame : ∀ p, ¬(totalStack c.cpu).Contains p → ¬(outputArea c.cpu).Contains p →
    (byteView s.mem).cells p = (byteView c.cpu.mem).cells p

theorem Invocation.serial_facts {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) : SerialResult c (serial c.cpu) := by
  have facts := execute_return (outputCopied c.cpu) 72#64 c.output_regs.2.2 (c.return_link.symm ▸ c.returnTarget)
  have same : (serial c.cpu).mem = (outputCopied c.cpu).mem := facts.2.2.1
  refine ⟨facts.2.1.trans c.return_link, ?_, ?_, ?_, ?_⟩
  · have dest : (serial c.cpu).regs.get .rsp = (outputCopied c.cpu).regs.get .rsp + 72#64 + 56#64 := facts.1
    rw [dest, show (56#64 : Val) = 48#64 + 8#64 from rfl, ← BitVec.add_assoc, c.return_slot]
  · intro i
    refine (facts.2.2.2.2 i).trans ?_
    rw [c.return_base]
    exact c.saved_word i
  · rw [same]
    exact c.output_value
  · intro p stack output
    rw [same]
    exact c.final_cells p output stack

theorem Invocation.finish_trace {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    LinkedReplay base c.authority (outputCopied c.cpu) (finishEvents c.cpu) (serial c.cpu) := by
  have grants : Crypto.Poly1305.X86_64.DataGrants c.authority (returnCode 72#64 4) (outputCopied c.cpu) := by
    apply return_grants (totalStack c.cpu).base 120 _ 72#64 c.output_regs.2.2 c.return_base
    · decide
    · intro j lo aligned hi
      by_cases onStack : j + 8 ≤ 168
      · exact c.stack_grant false j 8 onStack
      · have atReturn : j = 168 := by omega
        subst j
        rw [(setup_pointers c.pc c.live).entrySP.symm]
        have allowed := region_data _ _ c.returnExtent false c.returnRead 0 8 (by change 8 ≤ 8; decide)
        simpa only [linkedReturn, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using allowed
  have facts := execute_return (outputCopied c.cpu) 72#64 c.output_regs.2.2 (c.return_link.symm ▸ c.returnTarget)
  exact fragment_replay after_copy_checked c.output_regs.1
    (c.through_output.keeps_code (c.codeAccess .power) (c.code .power)) (c.codeAccess .power) grants facts.2.2.2.1

theorem Invocation.serial_trace {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    LinkedReplay base c.authority c.cpu (serialEvents c.cpu) (serial c.cpu) :=
  c.through_output.append c.finish_trace

end Crypto.Kzg.FrPow.X86_64
