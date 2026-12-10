import Proofs.BlsFpPow.ARMStandardOperands

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (fragment_replay)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpMul.ARM64 (StagedOperands tableInput frameMemory stagedCode staged_serial)
open Crypto.BlsFpMul.ARM64.StandardCall (image_decodes allowedCode)
open Crypto.BlsFpMul (referenceValue)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
/-- A call and the exact staged multiplier execute as one linked path. The caller
must separately derive the operand and disjoint-output conditions. -/
theorem MulSite.product_path {base : Word} {s : State} (site : MulSite)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (wrapperLoaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (productLoaded : (imageAt base .product).CodeLoaded s.mem)
    (live : s.status = .Running) (operands : StagedOperands (execute site.instruction s)) :
    let child := execute site.instruction s
    let out := runDecoded stagedCode child
    ∃ value events,
      value.value = referenceValue (tableInput child.mem (child.readReg64 .x0)).value
        (tableInput child.mem (child.readReg64 .x1)).value ∧
      out.mem = Crypto.BlsFpNeg.ARM64.writeWords (frameMemory child) (child.readReg64 .x2) value ∧
      out.pc = s.pc + 4#64 ∧ out.sp = s.sp ∧ out.status = .Running ∧ out.readReg64 .x0 = 0 ∧
      LinkedExecution (imageAt base) s (instructionObservation site.instruction s :: events) out := by
  let child := execute site.instruction s
  have entered := site.target pc
  change child.pc = _ ∧ child.readReg64 .lr = _ ∧ child.mem = _ ∧ child.sp = _ ∧ child.status = _ at entered
  obtain ⟨value, number, memory, returned, stack, status, zero, _, _, _, _⟩ := staged_serial child operands
  have active : (runDecoded stagedCode child).status = .Running := status.trans (entered.2.2.2.2.trans live)
  have childPC : child.pc = productBase base + BitVec.ofNat 64 0 := by simpa using entered.1
  have childLoaded : (imageAt base .product).CodeLoaded child.mem := by rw [entered.2.2.1]; exact productLoaded
  obtain ⟨events, path⟩ := fragment_replay image_decodes childPC childLoaded active
  have callee := replay_linked (imageAt := imageAt base) (routine := Image.product) path allowedCode
  have call := wrapper_call site pc wrapperLoaded live
  exact ⟨value, events, number, memory, returned.trans entered.2.1, stack.trans entered.2.2.2.1,
    active, zero, call.append callee⟩

end Crypto.BlsFpPow.ARM64.Standard

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (call_state)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpMul.ARM64 (StagedOperands tableInput)

theorem MulSite.keeps_register (site : MulSite) (s : State) (r : Reg) (different : r ≠ .lr) :
    (execute site.instruction s).readReg64 r = s.readReg64 r := by
  unfold MulSite.instruction
  rw [call_state]
  cases r with
  | gpr r =>
    have neq : r ≠ 30#5 := fun h => different (by rw [h])
    simp [Reg.lr, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, neq]
  | sp | xzr => rfl

theorem WorkingMemory.move {base : Word} {c : Invocation base} {s t : State} (w : WorkingMemory c s)
    (memory : t.mem = s.mem) (stack : t.sp = s.sp) : WorkingMemory c t := by
  refine ⟨stack.trans w.stack, ?_, ?_, ?_, ?_⟩
  · intro a outside
    rw [memory]
    exact w.sameOutsideStack a outside
  · intro a size granted
    rw [memory]
    exact w.readable a size granted
  · intro a size
    rw [memory]
    exact w.writable a size
  · intro p saved
    rw [memory]
    exact w.saved p saved

structure SlotOperation {base : Word} (c : Invocation base) (s : State) (dst left right : Slot) : Prop where
  memory : WorkingMemory c s
  destination : s.readReg64 .x2 = (slot c.cpu dst).base
  first : s.readReg64 .x0 = (slot c.cpu left).base
  second : s.readReg64 .x1 = (slot c.cpu right).base
  rightCanonical : (tableInput s.mem (slot c.cpu right).base).value < modulus
  outputLeft : (slot c.cpu dst).Disjoint (slot c.cpu left)
  outputRight : (slot c.cpu dst).Disjoint (slot c.cpu right)

set_option maxRecDepth 12000 in
theorem SlotOperation.child {base : Word} (c : Invocation base) (site : MulSite) {s : State}
    {dst left right : Slot} (ready : SlotOperation c s dst left right)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset) : StagedOperands (execute site.instruction s) := by
  let t := execute site.instruction s
  have entered := site.target pc
  change t.pc = _ ∧ t.readReg64 .lr = _ ∧ t.mem = _ ∧ t.sp = _ ∧ t.status = _ at entered
  have enterDst : t.readReg64 .x2 = (slot c.cpu dst).base :=
    (site.keeps_register s .x2 (by decide)).trans ready.destination
  have enterLeft : t.readReg64 .x0 = (slot c.cpu left).base :=
    (site.keeps_register s .x0 (by decide)).trans ready.first
  have enterRight : t.readReg64 .x1 = (slot c.cpu right).base :=
    (site.keeps_register s .x1 (by decide)).trans ready.second
  have enterCanonical : (tableInput t.mem (slot c.cpu right).base).value < modulus := by
    rw [entered.2.2.1]
    exact ready.rightCanonical
  exact child_operands c (ready.memory.move entered.2.2.1 entered.2.2.2.1) dst left right
    entered.1 enterDst enterLeft enterRight enterCanonical

end Crypto.BlsFpPow.ARM64.Standard

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsFpMul.ARM64 (tableInput frameMemory stagedCode)
open Crypto.BlsFpMul (referenceValue)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem execute_slot_product {base : Word} (c : Invocation base) (site : MulSite) {s : State}
    {dst left right : Slot} (ready : SlotOperation c s dst left right)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (wrapperLoaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (productLoaded : (imageAt base .product).CodeLoaded s.mem)
    (live : s.status = .Running) :
    let child := execute site.instruction s
    let out := runDecoded stagedCode child
    ∃ value events,
      value.value = referenceValue (tableInput s.mem (slot c.cpu left).base).value
        (tableInput s.mem (slot c.cpu right).base).value ∧
      out.mem = Crypto.BlsFpNeg.ARM64.writeWords (frameMemory child) (slot c.cpu dst).base value ∧
      out.pc = s.pc + 4#64 ∧ out.sp = s.sp ∧ out.status = .Running ∧ out.readReg64 .x0 = 0 ∧
      LinkedExecution (imageAt base) s (instructionObservation site.instruction s :: events) out := by
  let child := execute site.instruction s
  have entered := site.target pc
  change child.pc = _ ∧ child.readReg64 .lr = _ ∧ child.mem = _ ∧ child.sp = _ ∧ child.status = _ at entered
  have first : child.readReg64 .x0 = (slot c.cpu left).base :=
    (site.keeps_register s .x0 (by decide)).trans ready.first
  have second : child.readReg64 .x1 = (slot c.cpu right).base :=
    (site.keeps_register s .x1 (by decide)).trans ready.second
  have output : child.readReg64 .x2 = (slot c.cpu dst).base :=
    (site.keeps_register s .x2 (by decide)).trans ready.destination
  obtain ⟨value, events, number, memory, ret, stack, status, zero, path⟩ :=
    site.product_path pc wrapperLoaded productLoaded live (ready.child c site pc)
  rw [entered.2.2.1, first, second] at number
  rw [output] at memory
  exact ⟨value, events, number, memory, ret, stack, status, zero, path⟩

end Crypto.BlsFpPow.ARM64.Standard
