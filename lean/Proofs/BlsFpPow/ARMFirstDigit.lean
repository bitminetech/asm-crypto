import Proofs.BlsFpPow.ARMAccumulator

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Crypto.Poly1305.ARM64 (run_append)

def keepTop (r : Nat) : Bool := decide (r = 19 ∨ r = 20 ∨ r = 21)

private theorem pointer_keeps (s : State) :
    RegisterFrame keepTop s (runDecoded (selectIndex ++ copyPointers) s) :=
  decoded_register_frame _ _ _ (by decide +kernel)

private theorem copy_keeps_index (s : State) :
    RegisterFrame keepTop s (runDecoded copy48 s) :=
  decoded_register_frame _ _ _ (by decide +kernel)

def initialPrepared (s : State) : State := runDecoded copyPointers (runDecoded selectIndex s)
def initialCopied (s : State) : State := runDecoded copy48 (initialPrepared s)

theorem initial_copy {base : Word} (c : Invocation base) {s : State} (start : Scanned c s)
    (i : Fin 16) (chosen : s.readReg64 .x22 = BitVec.ofNat 64 i.val) :
    CopyAccess (initialPrepared s) (slot c.cpu 0).base (slot c.cpu (tableSlot i)).base ∧
      pairTarget (initialPrepared s) = (slot c.cpu 0).base ∧
      pairSource (initialPrepared s) = (slot c.cpu (tableSlot i)).base := by
  have selected := select_index s i.val chosen
  have ptr := copy_pointers (runDecoded selectIndex s) (tableOffset i.val) selected.offset
  have w := start.frame.working.move (ptr.memory.trans selected.memory) (ptr.stack.trans selected.stack)
  refine ⟨CopyAccess.stack_from_slot c w 0 (tableSlot i) (accumulator_apart c i), ?_, ?_⟩
  · exact ptr.target.trans (selected.stack.trans (start.frame.working.stack.trans (slot_zero c).symm))
  · change pairSource (runDecoded copyPointers (runDecoded selectIndex s)) = _
    rw [ptr.source, selected.stack, start.frame.working.stack]
    exact (slot_table c.cpu i).symm

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6500000 in
theorem copy_initial_digit_exact {base : Word} (c : Invocation base) {s : State} (start : Scanned c s)
    (i : Fin 16) (chosen : s.readReg64 .x22 = BitVec.ofNat 64 i.val)
    (pc : s.pc = base + 224#64) (image : (imageAt base .wrapper).CodeLoaded s.mem) :
    ∃ events, LinkedExecution (imageAt base) s events (initialCopied s) ∧ Accumulator c (initialCopied s) i.val ∧
      (initialCopied s).pc = base + 272#64 ∧ (initialCopied s).readReg64 .x21 = s.readReg64 .x21 := by
  let offset := runDecoded selectIndex s
  let ready := initialPrepared s
  let out := initialCopied s
  have selected := select_index s i.val chosen
  have ptr := copy_pointers offset (tableOffset i.val) selected.offset
  have readyMem : ready.mem = s.mem := ptr.memory.trans selected.memory
  have readyStack : ready.sp = s.sp := ptr.stack.trans selected.stack
  have readyLive : ready.status = .Running := ptr.status.trans (selected.status.trans start.frame.active)
  have readyPC : ready.pc = base + BitVec.ofNat 64 248 := by
    change (runDecoded copyPointers (runDecoded selectIndex s)).pc = _
    rw [ptr.pc, selected.pc, pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have native : runDecoded (selectIndex ++ copyPointers) s = ready := by
    rw [run_append]
    rfl
  have setupBytes : Checked 224 (selectIndex ++ copyPointers) := by decide +kernel
  obtain ⟨_, _, before⟩ := wrapper_fragment setupBytes pc image (native.symm ▸ readyLive)
  rw [native] at before
  have savedRegs := pointer_keeps s
  rw [native] at savedRegs
  have w := start.frame.working.move readyMem readyStack
  obtain ⟨grants, dst, src⟩ := initial_copy c start i chosen
  obtain ⟨_, walk, copy⟩ := CopySite.topDigit.execute readyPC readyLive (before.keeps_code image) grants dst src
  have linked := before.append walk
  have counter := (copy_keeps_index ready).regs 21#5 (by decide)
  have saved := (start.frame.saved.same readyMem).copy 0 copy
  refine ⟨_, linked, ⟨⟨?_, saved, copy.live.trans readyLive,
    copy.destination.trans ((savedRegs.regs 19#5 (by decide)).trans start.frame.destination),
    copy.exponent.trans ((savedRegs.regs 20#5 (by decide)).trans start.frame.exponent)⟩, ?_, ?_⟩,
      ?_, counter.trans (savedRegs.regs 21#5 (by decide))⟩
  · refine ⟨copy.stack.trans w.stack, copy.keeps_external c w 0, ?_, ?_⟩
    · intro a num h
      exact linked_keeps_read walk a num (w.readable a num h)
    · intro a num
      exact (linked_keeps_write walk a num).trans (w.writable a num)
  · intro j
    change (readWords (runDecoded copy48 (initialPrepared s)).mem (slot c.cpu (tableSlot j)).base).value = _
    rw [copy.slot_kept c 0 (tableSlot j) (accumulator_apart c j), readyMem]
    exact start.entries j
  · change (readWords (runDecoded copy48 (initialPrepared s)).mem (slot c.cpu 0).base).value = _
    rw [copy.words, readyMem]
    exact start.entries i
  · change (runDecoded copy48 (initialPrepared s)).pc = _
    rw [copy.pc, readyPC, BitVec.add_assoc]
    rfl

theorem copy_initial_digit {base : Word} (c : Invocation base) {s : State} (start : Scanned c s)
    (i : Fin 16) (chosen : s.readReg64 .x22 = BitVec.ofNat 64 i.val)
    (pc : s.pc = base + 224#64) (image : (imageAt base .wrapper).CodeLoaded s.mem) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧ Accumulator c out i.val ∧
      out.pc = base + 272#64 ∧ out.readReg64 .x21 = s.readReg64 .x21 :=
  ⟨initialCopied s, copy_initial_digit_exact c start i chosen pc image⟩

end Crypto.BlsFpPow.ARM64
