import Proofs.BlsFpPow.RISCVStandardAccumulatorSeed
import Proofs.BlsFpPow.RISCVStandardScanStart

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (execute runCopy Copied)

open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsFp12Conjugate.RISCV64 (source target)
open Crypto.HMACSHA256 (regionSlice_inside)

structure TailReady {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  stack : s.reg 2#5 = localBase c.cpu
  reads : ∀ p, (fullStack c.cpu).Contains p → s.mem.canRead p 1 = true
  pc : s.pc = base + 420#64
  saved : ReadSame s.mem (savedImage c.cpu) (saveArea c.cpu)
  output : (readLimbs s.mem (outputArea c.cpu).base).value = tableValue c c.exponentWords.value
  external : ∀ p, ¬(fullStack c.cpu).Contains p → ¬(outputArea c.cpu).Contains p → s.mem.cells p = c.cpu.mem.cells p

private theorem copy_ready {base : Addr} (c : Invocation base) {s out : CPU}
    {events : List (List Crypto.RISCV64.Access)}
    (frame : CallerFrame c s) (path : Serial base s events out) (effect : Copied s out 6)
    (dest : target s = (outputArea c.cpu).base) (position : s.pc = base + 402#64)
    (value : (readLimbs s.mem (source s)).value = tableValue c c.exponentWords.value) :
    TailReady c out := by
  have targetShape : copiedRegion (target s) 6 = outputArea c.cpu := by
    rw [copiedRegion, dest]
    rfl
  have fixed (p : Addr) (clear : ¬(outputArea c.cpu).Contains p) : out.mem.cells p = s.mem.cells p :=
    Copied.preserves effect (targetShape.symm ▸ c.output.extent) p (targetShape.symm ▸ clear)
  refine ⟨effect.stack.trans frame.work.stack, fun p h => path.keeps_read p 1 (frame.work.readable_stack p h),
    ?_, ?_, ?_, fun p offStack offOutput => (fixed p offOutput).trans (frame.work.external p offStack)⟩
  · rw [effect.pc, if_pos rfl, position, BitVec.add_assoc]
    rfl
  · intro p saved
    have inside := regionSlice_inside _ _ _ c.stack_valid (by change 896 + 112 ≤ 1008; decide) p saved
    exact (fixed p (fun h => c.stackOutput p ⟨inside, h⟩)).trans (frame.saved p saved)
  · rw [← dest, Copied.words effect]
    exact value

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3500000 in
theorem copy_output_exact {base : Addr} (c : Invocation base) {s : CPU} (value : Evaluated c s) (images : Images base s) :
    let first := execute outputArgs s
    Serial base s (copySetupEvents outputArgs s) (runCopy first 6) ∧ TailReady c (runCopy first 6) ∧
      CopyAddresses first (base + 402#64) (slot c.cpu 0).base (outputArea c.cpu).base := by
  let first := execute outputArgs s
  have prep := output_args_path c value.pc images
  have pointers := output_pointers s
  have frame := value.frame.pure pointers.stack pointers.destination pointers.exponent pointers.memory
  have baseSource : source first = (slot c.cpu 0).base := by
    rw [pointers.src, value.frame.work.stack, slot_address,
      show BitVec.ofNat 64 (48 * (0 : Slot).val) = 0#64 from rfl, BitVec.add_zero]
  have dest : target first = (outputArea c.cpu).base := pointers.dst.trans value.frame.output
  have position : first.pc = base + BitVec.ofNat 64 CopySite.output.offset := by
    rw [pointers.pc, value.pc, BitVec.add_assoc]
    rfl
  have apart : (outputArea c.cpu).Disjoint (slot c.cpu 0) :=
    fun p h => c.stackOutput p ⟨slot_in_stack c 0 h.2, h.1⟩
  have windows := CopyWindows.intro_regions (slot c.cpu 0) (outputArea c.cpu) rfl rfl baseSource dest
    (c.slotWindow 0) c.output (fun p h => frame.work.readable_stack p (slot_in_stack c 0 h))
    (fun p h => by rw [mem_write_stable frame.work.perms]; exact c.writableOutput p h) (.inr apart)
  have place := images.wrapper_run prep
  obtain ⟨copy, effect⟩ := run_copy_exact c .output first position pointers.count place.wrapper
    place.wrapPlacement windows 6 (by decide)
  have inputValue : (readLimbs first.mem (source first)).value = tableValue c c.exponentWords.value := by
    rw [baseSource, pointers.memory]
    exact value.value
  have ready : TailReady c (runCopy first 6) := copy_ready c frame copy effect dest position inputValue
  exact ⟨prep.append copy, ready, ⟨position, baseSource, dest⟩⟩

theorem copy_output {base : Addr} (c : Invocation base) {s : CPU} (value : Evaluated c s) (images : Images base s) :
    ∃ out events, events.length = 39 ∧ Serial base s events out ∧ TailReady c out := by
  obtain ⟨run, ready, _⟩ := copy_output_exact c value images
  exact ⟨_, _, rfl, run, ready⟩

end Crypto.BlsFpPow.RISCV64.Standard
