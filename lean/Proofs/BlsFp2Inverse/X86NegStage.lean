import Proofs.BlsFp2Inverse.X86AddOperands
import Proofs.BlsFp2Neg.X86Serial
import Proofs.BlsFpNeg.X86StandardEntryPath

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline

variable {fast : Bool}
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.BlsFpNeg (modulus modulusWords negateWords)
open Crypto.BlsFpNeg.X86_64 (memoryWords writeWords)
open Crypto.BlsFpNeg.X86_64.Standard (fullCode entry_serial prefix_preserves)

theorem negate_grants {base : Val} {c : Invocation fast base} {before entry : Cpu}
    (regs : ChildRegisters fast .imag base c.cpu before entry) :
    Crypto.BlsFpNeg.X86_64.Standard.ActualRules.EntryGrants (codeBase fast base .negate) c.authority entry := by
  have src : entry.regs.get .rdi = ((Slot.temporary 48).area (layout c.cpu)).base := by
    simpa [Site.sources] using regs.sources
  have dst : entry.regs.get .rsi = ((Slot.output 48).area (layout c.cpu)).base := regs.dest
  refine ⟨(c.codeRights .negate).code, ?_, ?_, ?_, ?_⟩
  · intro j fits
    simp only [src]
    exact read_slot c (.temporary 48) (by decide) _ (slot_contains_byte c _ (by decide) j fits)
  · intro j fits
    exact c.readNegPool.read _ (caller_region_contains_offset _ c.readNegPool.extent _ fits)
  · intro j fits
    simp only [dst]
    exact write_destination c .imag _ (slot_contains_byte c _ (by decide) j fits)
  · intro j fits
    simp only [← nested_return_base regs.nested]
    exact c.readStack _ (nestedFrame_inside c _ (nested_return_inside c _
      (caller_region_contains_offset _ (nested_return_valid c) _ fits)))

theorem negate_run {base : Val} {c : Invocation fast base} {before entry : Cpu}
    (regs : ChildRegisters fast .imag base c.cpu before entry) (ctx : CallContext c entry)
    (valid : (memoryWords entry (entry.regs.get .rdi)).value < modulus) :
    let out := execute fullCode entry
    ∃ events, LinkedReplay (family fast base) c.authority entry events out ∧
      Crypto.BlsFpNeg.X86_64.Standard.ActualRules.Replay (codeBytes fast .negate) (codeBase fast base .negate)
        c.authority entry fullCode events out ∧
      byteView out.mem = writeWords (byteView entry.mem) (entry.regs.get .rsi)
        (negateWords (memoryWords entry (entry.regs.get .rdi))) ∧
      out.ms = none ∧ out.rip = resume .imag base ∧
      out.regs.get .rsp = (layout c.cpu).temporary := by
  have dst : entry.regs.get .rsi = ((Slot.output 48).area (layout c.cpu)).base := regs.dest
  have pConst : memoryWords entry (entry.rip + BitVec.ofNat 64 Crypto.BlsFpNeg.StandardImage.x86ModulusOffset) =
      modulusWords := by
    rw [regs.pc, target_image]
    exact ctx.negPool
  have outside (j : Fin 8) : 48 ≤ (entry.regs.get .rsp + BitVec.ofNat 64 j.val - entry.regs.get .rsi).toNat := by
    rw [← nested_return_base regs.nested, dst]
    apply caller_outside_delta ((Slot.output 48).area (layout c.cpu))
      (slot_valid (valid_layout c) (.output 48) (by decide))
    intro cell
    have link := nested_return_inside c _ (caller_region_contains_offset _ (nested_return_valid c) _ j.isLt)
    exact nestedFrame_apart_slot c (.output 48) (by decide) _ ⟨link, cell⟩
  obtain ⟨written, running, returns, stack, _, _⟩ := entry_serial entry regs.live pConst valid
    (by rw [regs.returnAddress]; exact c.canonicalResume .imag) outside
  obtain ⟨events, path⟩ := Crypto.BlsFpNeg.X86_64.Standard.ActualRules.entry_path (regs.pc.trans (target_image fast base .imag)) (ctx.loaded .negate)
    regs.live (negate_grants regs) (c.codeRights .negate).separate
  exact ⟨events, lift_negate path, path, written, running, returns.trans regs.returnAddress,
    by rw [stack, regs.nested]; change c.cpu.regs.get .rsp - 160#64 + 8#64 = c.cpu.regs.get .rsp - 152#64; bv_omega⟩

end Crypto.BlsFp2Inverse.X86_64
