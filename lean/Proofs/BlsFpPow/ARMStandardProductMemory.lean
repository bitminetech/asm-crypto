import Proofs.BlsFpPow.ARMStandardProduct

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul.ARM64 (frameMemory)
open Crypto.BlsFpPow.ARM64 (fullStack savedArea read_store read_words_of_cells write_words_outside)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.Kzg.FrInverse.ARM64 (subregion_member)

private theorem frame_keeps {base : Word} (c : Invocation base) {s t : State} (w : WorkingMemory c s)
    (memory : t.mem = s.mem) (stack : t.sp = s.sp)
    (p : Word) (outside : ¬(calleeArea c.cpu).Contains p) :
    (frameMemory t).cells p = s.mem.cells p := by
  have pos : t.sp - 32#64 = (calleeArea c.cpu).base := by rw [stack, w.stack, callee_top]
  unfold frameMemory
  rw [pos, memory]
  exact writeWords_outside _ _ _ 4 _ (caller_outside_delta _ c.callee_valid _ outside)

theorem product_keeps {base : Word} (c : Invocation base) {s t out : State} (w : WorkingMemory c s)
    (childMemory : t.mem = s.mem) (childStack : t.sp = s.sp)
    (dst : Slot) {value : Words} (result : out.mem = Crypto.BlsFpNeg.ARM64.writeWords (frameMemory t) (slot c.cpu dst).base value)
    (p : Word) (outsideDestination : ¬(slot c.cpu dst).Contains p)
    (outsideChild : ¬(calleeArea c.cpu).Contains p) : out.mem.cells p = s.mem.cells p := by
  rw [result]
  exact (write_words_outside (frameMemory t) (slot c.cpu dst).base value
    (slot_valid c dst) p outsideDestination).trans (frame_keeps c w childMemory childStack p outsideChild)

theorem product_outside_stack {base : Word} (c : Invocation base) {s t out : State} (w : WorkingMemory c s)
    (childMemory : t.mem = s.mem) (childStack : t.sp = s.sp)
    (dst : Slot) {value : Words}
    (result : out.mem = Crypto.BlsFpNeg.ARM64.writeWords (frameMemory t) (slot c.cpu dst).base value)
    (p : Word) (outside : ¬(fullStack c.cpu).Contains p) : out.mem.cells p = c.cpu.mem.cells p := by
  have notDest : ¬(slot c.cpu dst).Contains p := fun h => outside (slot_in_stack c dst h)
  have notChild : ¬(calleeArea c.cpu).Contains p := fun h =>
    outside (subregion_member c.validStack (by change 0 + 32 ≤ 944; decide) h)
  exact (product_keeps c w childMemory childStack dst result p notDest notChild).trans (w.sameOutsideStack p outside)

theorem product_keeps_slot {base : Word} (c : Invocation base) {s t out : State} (w : WorkingMemory c s)
    (childMemory : t.mem = s.mem) (childStack : t.sp = s.sp)
    (dst source : Slot) {value : Words}
    (result : out.mem = Crypto.BlsFpNeg.ARM64.writeWords (frameMemory t) (slot c.cpu dst).base value)
    (separate : (slot c.cpu dst).Disjoint (slot c.cpu source)) :
    readWords out.mem (slot c.cpu source).base = readWords s.mem (slot c.cpu source).base := by
  apply read_words_of_cells _ _ _ (slot_valid c source) (by change 48 ≤ 48; decide)
  intro p here
  exact product_keeps c w childMemory childStack dst result p (fun hit => separate p ⟨hit, here⟩)
    (fun child => callee_slot c source p ⟨child, here⟩)

theorem product_value {base : Word} (c : Invocation base) {t out : State} {value : Words} (dst : Slot)
    (result : out.mem = Crypto.BlsFpNeg.ARM64.writeWords (frameMemory t) (slot c.cpu dst).base value) :
    readWords out.mem (slot c.cpu dst).base = value := by
  rw [result, read_store]

open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsFpMul.ARM64 (tableInput stagedCode)
open Crypto.BlsFpMul (referenceValue)

structure SlotProduct {base : Word} (c : Invocation base) (s out : State)
    (dst left right : Slot) (result : Words) : Prop where
  value : (readWords out.mem (slot c.cpu dst).base).value =
    referenceValue (readWords s.mem (slot c.cpu left).base).value
      (readWords s.mem (slot c.cpu right).base).value
  held : ∀ a, ¬(fullStack c.cpu).Contains a → out.mem.cells a = c.cpu.mem.cells a
  saved : ∀ p, (savedArea c.cpu).Contains p → out.mem.cells p = (Crypto.HMACSHA256.ARM64.frameMem c.cpu 96#64).cells p
  other : ∀ j, (slot c.cpu dst).Disjoint (slot c.cpu j) →
    readWords out.mem (slot c.cpu j).base = readWords s.mem (slot c.cpu j).base
  returnPC : out.pc = s.pc + 4#64
  stack : out.sp = s.sp
  active : out.status = .Running
  status : out.readReg64 .x0 = 0
  destination : out.readReg64 .x19 = s.readReg64 .x19
  exponent : out.readReg64 .x20 = s.readReg64 .x20
  index : out.readReg64 .x21 = s.readReg64 .x21
  digit : out.readReg64 .x22 = s.readReg64 .x22
  cursor : out.readReg64 .x23 = s.readReg64 .x23

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem execute_product {base : Word} (c : Invocation base) (site : MulSite) {s : State}
    {dst left right : Slot} (ready : SlotOperation c s dst left right)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (wrapperLoaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (productLoaded : (imageAt base .product).CodeLoaded s.mem) (live : s.status = .Running) :
    let child := execute site.instruction s
    let out := runDecoded stagedCode child
    ∃ value events, SlotProduct c s out dst left right value ∧
      LinkedExecution (imageAt base) s (instructionObservation site.instruction s :: events) out := by
  let child := execute site.instruction s
  let out := runDecoded stagedCode child
  have entered := site.target pc
  change child.pc = _ ∧ child.readReg64 .lr = _ ∧ child.mem = _ ∧ child.sp = _ ∧ child.status = _ at entered
  obtain ⟨value, events, number, memory, ret, stack, status, zero, path⟩ :=
    execute_slot_product c site ready pc wrapperLoaded productLoaded live
  obtain ⟨_, _, _, _, _, _, _, r19, r20, r21, r22⟩ :=
    Crypto.BlsFpMul.ARM64.staged_serial child (ready.child c site pc)
  have r23 := (Crypto.BlsFpMul.ARM64.staged_untouched child).regs 23#5 (by decide)
  refine ⟨value, events, ⟨?_, ?_, ?_, ?_, ret, stack, status, zero, ?_, ?_, ?_, ?_, ?_⟩, path⟩
  · rw [product_value c dst memory]
    exact number
  · intro p outside
    exact product_outside_stack c ready.memory entered.2.2.1 entered.2.2.2.1 dst memory p outside
  · intro p saved
    exact (product_keeps c ready.memory entered.2.2.1 entered.2.2.2.1 dst memory p
      (fun h => slot_saved c dst p ⟨h, saved⟩) (fun h => child_saved c p ⟨h, saved⟩)).trans (ready.memory.saved p saved)
  · intro j separate
    exact product_keeps_slot c ready.memory entered.2.2.1 entered.2.2.2.1 dst j memory separate
  · exact r19.trans (site.keeps_register s .x19 (by decide))
  · exact r20.trans (site.keeps_register s .x20 (by decide))
  · exact r21.trans (site.keeps_register s .x21 (by decide))
  · exact r22.trans (site.keeps_register s .x22 (by decide))
  · exact r23.trans (site.keeps_register s .x23 (by decide))

end Crypto.BlsFpPow.ARM64.Standard
