import Proofs.BlsFp2Inverse.X86AddOperands
import Proofs.BlsFp2Square.X86ScalarResult
import Proofs.BlsFp2Mul.X86ScalarRegisters

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFpMul.X86_64 (modulusWords)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.ChaCha20.X86_64 (execute)

theorem add_boundary {base : Val} {c : Invocation base} {before entry : Cpu}
    (regs : ChildRegisters .norm base c.cpu before entry) (ctx : CallContext c entry)
    (left : (memoryWords entry (entry.regs.get .rsi)).value < modulus)
    (right : (memoryWords entry (entry.regs.get .rdx)).value < modulus) :
    Crypto.BlsFpAdd.X86_64.Boundary entry := by
  have dst : entry.regs.get .rdi = ((Slot.output 0).area (layout c.cpu)).base := regs.dest
  have constant : Crypto.BlsFpAdd.X86_64.constantAddr entry = (pool base).base := by
    unfold Crypto.BlsFpAdd.X86_64.constantAddr
    rw [regs.pc]
    exact add_pool base
  have resultValid := slot_valid (valid_layout c) (.output 0) (by decide)
  have writable (p : Val) (inside : ((Slot.output 0).area (layout c.cpu)).Contains p) :
      (scope base c.cpu).exclusive p :=
    .inl (slot_inside (valid_layout c) (.output 0) (by decide) p inside)
  refine ⟨left, right, ?_, ?_, ?_, ?_⟩
  · rw [constant, pool_base]
    exact ctx.pool
  · intro i
    rw [constant, dst]
    apply caller_outside_delta _ resultValid
    intro cell
    have pooled := caller_region_contains_offset _ c.readPool.extent i.val (by
      have h := i.isLt; change i.val < 56; omega)
    exact c.noConstantsWrite _ (writable _ cell) (.inr (.inr pooled))
  · intro i
    rw [← nested_return_base regs.nested, dst]
    apply caller_outside_delta _ resultValid
    intro cell
    have link := nested_return_inside c _ (caller_region_contains_offset _ (nested_return_valid c) _ i.isLt)
    exact c.outputStack _ ⟨slot_inside (valid_layout c) (.output 0) (by decide) _ cell,
      nestedFrame_inside c _ link⟩
  · rw [regs.returnAddress]
    exact c.canonicalResume .norm

theorem add_run {base : Val} {c : Invocation base} {before entry : Cpu}
    (regs : ChildRegisters .norm base c.cpu before entry) (ctx : CallContext c entry)
    (boundary : Crypto.BlsFpAdd.X86_64.Boundary entry) :
    let out := execute Crypto.BlsFpAdd.X86_64.code entry
    ∃ trace, LinkedReplay (family base) c.authority entry trace out ∧
      Crypto.P256.ModAdd.X86_64.Replay Crypto.BlsFpAdd.x86Instructions (codeBase base .add)
        c.authority entry Crypto.BlsFpAdd.X86_64.code trace out ∧
      Nonempty (Crypto.BlsFp2Square.X86_64.ScalarResult .add entry out) ∧
      Crypto.BlsFp2Mul.X86_64.CapturedRegisters entry out := by
  obtain ⟨trace, path⟩ := Crypto.BlsFpAdd.X86_64.path (by exact regs.pc) (ctx.loaded .add)
    regs.live (add_grants regs) (c.codeRights .add).separate
  have valid : (Crypto.BlsFp2Mul.fieldRegion (entry.regs.get .rdi)).Valid := by
    have dst : entry.regs.get .rdi = ((Slot.output 0).area (layout c.cpu)).base := regs.dest
    rw [dst]
    exact slot_valid (valid_layout c) (.output 0) (by decide)
  exact ⟨trace, lift_add path, path,
    Crypto.BlsFp2Square.X86_64.addition_value entry regs.live boundary valid,
    Crypto.BlsFp2Mul.X86_64.addition_registers entry regs.live⟩

end Crypto.BlsFp2Inverse.X86_64
