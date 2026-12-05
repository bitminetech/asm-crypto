import Proofs.BlsFpPow.ARMProductMemory

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul (referenceValue)
open Crypto.BlsFpMul.ARM64 (Operands tableInput)
open Crypto.Poly1305.ARM64 (call_state)

theorem MulSite.keeps_register (site : MulSite) (s : State) (r : Reg) (different : r ≠ .lr) :
    (site.entry s).readReg64 r = s.readReg64 r := by
  unfold MulSite.entry MulSite.instruction
  rw [call_state]
  cases r with
  | gpr r =>
    have neq : r ≠ 30#5 := fun h => different (by rw [h])
    simp [Reg.lr, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, neq]
  | sp | xzr => rfl

theorem WorkingMemory.move {base : Word} {c : Invocation base} {s t : State} (w : WorkingMemory c s)
    (memory : t.mem = s.mem) (stack : t.sp = s.sp) : WorkingMemory c t := by
  refine ⟨stack.trans w.stack, ?_, ?_, ?_⟩
  · intro a outside
    rw [memory]
    exact w.sameOutsideStack a outside
  · intro a size granted
    rw [memory]
    exact w.readable a size granted
  · intro a size
    rw [memory]
    exact w.writable a size

structure SlotOperation {base : Word} (c : Invocation base) (s : State) (dst left right : Slot) : Prop where
  memory : WorkingMemory c s
  destination : s.readReg64 .x0 = (slot c.cpu dst).base
  first : s.readReg64 .x1 = (slot c.cpu left).base
  second : s.readReg64 .x2 = (slot c.cpu right).base
  rightCanonical : (tableInput s.mem (slot c.cpu right).base).value < modulus

structure SlotProduct {base : Word} (c : Invocation base) (s out : State)
    (dst left right : Slot) (result : Words) : Prop where
  native : ProductResult s out result
  value : (readWords out.mem (slot c.cpu dst).base).value =
    referenceValue (readWords s.mem (slot c.cpu left).base).value (readWords s.mem (slot c.cpu right).base).value
  held : ∀ a, ¬(fullStack c.cpu).Contains a → out.mem.cells a = c.cpu.mem.cells a
  other : ∀ j, (slot c.cpu dst).Disjoint (slot c.cpu j) →
    readWords out.mem (slot c.cpu j).base = readWords s.mem (slot c.cpu j).base

set_option maxRecDepth 12000 in
theorem SlotOperation.child {base : Word} (c : Invocation base) (site : MulSite) {s : State}
    {dst left right : Slot} (ready : SlotOperation c s dst left right)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset) : Operands (site.entry s) := by
  let t := site.entry s
  have pushed := site.target pc
  change t.pc = _ ∧ t.readReg64 .lr = _ ∧ t.mem = _ ∧ t.sp = _ ∧ t.status = _ at pushed
  have enterDst : t.readReg64 .x0 = (slot c.cpu dst).base :=
    (site.keeps_register s .x0 (by decide)).trans ready.destination
  have enterLeft : t.readReg64 .x1 = (slot c.cpu left).base :=
    (site.keeps_register s .x1 (by decide)).trans ready.first
  have enterRight : t.readReg64 .x2 = (slot c.cpu right).base :=
    (site.keeps_register s .x2 (by decide)).trans ready.second
  have enterCanonical : (tableInput t.mem (slot c.cpu right).base).value < modulus := by
    rw [pushed.2.2.1]
    exact ready.rightCanonical
  exact child_operands c (ready.memory.move pushed.2.2.1 pushed.2.2.2.1) dst left right
    pushed.1 enterDst enterLeft enterRight enterCanonical

set_option maxRecDepth 12000 in
theorem execute_product {base : Word} (c : Invocation base) (site : MulSite) {s : State}
    {dst left right : Slot} (ready : SlotOperation c s dst left right)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset) (live : s.status = .Running)
    (wrapper : (imageAt base .wrapper).CodeLoaded s.mem)
    (child : (imageAt base .product).CodeLoaded s.mem) :
    ∃ events value, LinkedExecution (imageAt base) s events (site.result s) ∧
      SlotProduct c s (site.result s) dst left right value := by
  obtain ⟨value, _, actual, _, walked⟩ := site.product_path pc wrapper child live (ready.child c site pc)
  refine ⟨_, value, walked, ⟨actual, ?_, ?_, ?_⟩⟩
  · rw [← ready.destination, product_value actual, actual.number, ready.first, ready.second]
    rfl
  · exact product_outside_stack c ready.memory actual dst ready.destination
  · intro j separate
    exact product_keeps_slot c ready.memory actual dst j ready.destination separate

end Crypto.BlsFpPow.ARM64
