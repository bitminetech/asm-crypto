import Proofs.P256PointLoad.RISCVFieldPath

namespace Crypto.P256.PointLoad.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.PointLoad.ARM64 (Slot SlotOwner SlotValues Operand plan fieldValue setSlot valueOf value_range)
open Crypto.P256.ModMul (radix)

set_option maxRecDepth 19000
set_option maxHeartbeats 12500000

theorem Native.keeps_table {base : Addr} {c : Invocation base} {events} {s : CPU}
    (history : Native c c.cpu events s) :
    ∀ p, (tableAt base).Contains p → s.mem.cells p = c.cpu.mem.cells p :=
  fun p h => history.frame.2 p (fun hit => c.separated p hit (.inr (.inl h)))

theorem Native.keeps_input {base : Addr} {c : Invocation base} {events} {s : CPU}
    (history : Native c c.cpu events s) :
    ∀ p, (inputAt c.cpu).Contains p → s.mem.cells p = c.cpu.mem.cells p :=
  fun p h => history.frame.2 p (fun hit => c.separated p hit (.inr (.inr h)))

private theorem operand_value {base : Addr} {c : Invocation base} {s : CPU} {trace}
    (history : Native c c.cpu trace s) {known : SlotValues}
    (valid : (workAt c.cpu).Holds s.mem known) (operand : Operand) {value : Nat}
    (someValue : valueOf known operand = some value) :
    (readLimbs s.mem ((workAt c.cpu).operand (tableAt base) operand).base).value = value ∧ value < prime := by
  cases operand with
  | slot slot => exact valid slot value someValue
  | encoding =>
    have mem := read_limbs_on c.tableValid history.keeps_table 72 (by change 72 + 32 ≤ 304; decide)
    have loaded : readLimbs s.mem ((workAt c.cpu).operand (tableAt base) .encoding).base = encodingWords :=
      mem.trans c.encoding
    cases Option.some.inj someValue
    exact ⟨(congrArg Words.value loaded).trans encoding_words_value, encoding_words_range⟩
  | curveCoefficient =>
    have mem := read_limbs_on c.tableValid history.keeps_table 272 (by change 272 + 32 ≤ 304; decide)
    have loaded : readLimbs s.mem ((workAt c.cpu).operand (tableAt base) .curveCoefficient).base = coefficientWords :=
      mem.trans c.coefficient
    cases Option.some.inj someValue
    exact ⟨(congrArg Words.value loaded).trans coefficient_words_value, coefficient_words_range⟩

private theorem child_memory {base : Addr} {c : Invocation base} {s : CPU}
    {i : Fin 9} (layout : ChildLayout c i s) (op : ARM64.FieldOp) (p : Addr)
    (apart : ¬(childScratch c.cpu).Contains p) :
    (fieldMemory op s).cells p = s.mem.cells p := by
  cases op
  · have frame : Crypto.P256.ModMul.RISCV64.stackRegion s = childScratch c.cpu := layout.scratch
    exact Crypto.P256.ModMul.RISCV64.save_outside s (frame ▸ child_valid c) p (frame ▸ apart)
  · rfl
  · rfl

private theorem child_saved {base : Addr} {c : Invocation base} {s : CPU}
    {i : Fin 9} (layout : ChildLayout c i s) (op : ARM64.FieldOp) (p : Addr)
    (held : (savedAt c.cpu).Contains p) :
    (fieldMemory op s).cells p = s.mem.cells p := by
  have layoutSaved : savedAt c.cpu = regionSlice (stackAt c.cpu) 160 104 := by
    have address : c.cpu.reg 2 - 240#64 + 128#64 = c.cpu.reg 2 - 272#64 + 160#64 := by bv_omega
    exact congrArg (fun a => Region.mk a 104) address
  have noAliasing : (childScratch c.cpu).Disjoint (savedAt c.cpu) := by
    rw [layoutSaved]
    exact regionSlices_disjoint _ _ _ _ _ c.stackValid (by decide) (by change 160 + 104 ≤ 272; decide)
  exact child_memory layout op p (fun overlap => noAliasing p ⟨overlap, held⟩)

private theorem slot_after_child {base : Addr} {c : Invocation base} {s : CPU}
    {i : Fin 9} (layout : ChildLayout c i s) (op : ARM64.FieldOp) (slot : Slot) :
    (workAt c.cpu).words (fieldMemory op s) slot = (workAt c.cpu).words s.mem slot := by
  have apart : (childScratch c.cpu).Disjoint ((workAt c.cpu).buffer slot.owner) := by
    cases slot.owner
    · exact child_locals_disjoint c
    · exact child_point_disjoint c
  exact (work_valid c).words_preserved slot.owner
    (fun p h => child_memory layout op p (fun other => apart p ⟨other, h⟩)) slot rfl

theorem saved_apart {base : Addr} (c : Invocation base) (slot : Slot) :
    ((workAt c.cpu).slot slot).Disjoint (savedAt c.cpu) := by
  have savedLayout : savedAt c.cpu = regionSlice (stackAt c.cpu) 160 104 := by
    have address : c.cpu.reg 2 - 240#64 + 128#64 = c.cpu.reg 2 - 272#64 + 160#64 := by bv_omega
    exact congrArg (fun a => Region.mk a 104) address
  have stackSeparate : (workAt c.cpu).locals.Disjoint (savedAt c.cpu) := by
    rw [savedLayout]
    exact regionSlices_disjoint _ _ _ _ _ c.stackValid (by decide) (by change 160 + 104 ≤ 272; decide)
  have buffer : ((workAt c.cpu).buffer slot.owner).Disjoint (savedAt c.cpu) := by
    cases slot.owner
    · exact stackSeparate
    · exact fun p hit => c.stackOutput p ⟨regionSlice_inside _ 160 104 c.stackValid
        (by change 160 + 104 ≤ 272; decide) p (savedLayout ▸ hit.2), hit.1⟩
  exact disjoint_subsets buffer ((work_valid c).slot_inside slot) (fun _ h => h)

theorem planned_call_observed {base : Addr} {c : Invocation base} {s : CPU} {trace} {known : SlotValues}
    (history : Native c c.cpu trace s) (engine : Engine c s) (slots : (workAt c.cpu).Holds s.mem known)
    (i : Fin 9) (site : s.pc = base + BitVec.ofNat 64 (argumentOffset i)) {a b : Nat}
    (left : valueOf known (plan i).lhs = some a) (right : valueOf known (plan i).rhs = some b) :
    ∃ out, Native c s (fieldTrace i s) out ∧ out.pc = base + BitVec.ofNat 64 (linkOffset i) ∧
      Engine c out ∧ (workAt c.cpu).Holds out.mem (setSlot known (plan i).target (fieldValue (plan i).operation prime a b)) := by
  let callee := entered i s
  let op := operationAt i
  let out := Crypto.Secp256k1.PointDouble.RISCV64.fieldRun op callee
  have entry := enter_call_effect i base s site
  have layout := child_layout engine i site
  have savedRegs := entered_preserves i s
  have leftValue : (fieldRead callee 10).value = a ∧ a < prime := by
    rw [fieldRead, show callee.mem = s.mem from entry.memory, show callee.reg 10 = _ from congrArg Region.base layout.left]
    exact operand_value history slots _ left
  have rightValue : (fieldRead callee 11).value = b ∧ b < prime := by
    rw [fieldRead, show callee.mem = s.mem from entry.memory, show callee.reg 11 = _ from congrArg Region.base layout.right]
    exact operand_value history slots _ right
  have constants : callee.reg 12 = (tableAt base).base := entry.constants.trans engine.pool
  have modulo : fieldRead callee 12 = primeWords := by
    have stable := read_limbs_on c.tableValid history.keeps_table 0 (by change 32 ≤ 304; decide)
    rw [fieldRead, constants, show callee.mem = _ from entry.memory]
    rw [BitVec.add_zero] at stable
    exact stable.trans c.prime
  have inverse : callee.mem.read64 (callee.reg 12 + 32#64) = 1#64 := by
    rw [constants, show callee.mem = _ from entry.memory]
    exact (read_word_on c.tableValid history.keeps_table 32 (by change 40 ≤ 304; decide)).trans c.inverse
  have linkAlign : (callee.reg 1).toNat % 2 = 0 := by
    have off : ∀ j : Fin 9, (BitVec.ofNat 64 (linkOffset j)).toNat % 2 = 0 := by decide +kernel
    rw [show callee.reg 1 = _ from entry.link]
    have aligned := off i
    have start := c.codeAligned
    rw [BitVec.toNat_add]
    omega
  have arithmetic : Crypto.Secp256k1.PointDouble.RISCV64.Operands op callee := by
    refine ⟨?_, ?_, linkAlign, fun _ => ⟨layout.footprints, ?_⟩⟩
    · rw [leftValue.1, modulo, prime_words_value]
      exact leftValue.2
    · rw [rightValue.1, modulo, prime_words_value]
      exact rightValue.2
    · rw [modulo, inverse]
      exact modulus_inverse
  obtain ⟨answer, run, effect⟩ := run_child engine i site arithmetic
  have number := effect.value
  rw [operation_plan, modulo, prime_words_value, leftValue.1, rightValue.1] at number
  have write : out.mem = Crypto.P256.ModAdd.ARM64.writeLimbs (fieldMemory op callee) ((workAt c.cpu).slot (plan i).target).base answer := by
    rw [← show callee.reg 13 = _ from congrArg Region.base layout.result]
    exact effect.memory
  refine ⟨out, run, effect.pc.trans entry.link, ?_, ?_⟩
  · refine ⟨run.keeps_geometry engine.geometry, effect.input.trans (savedRegs.1.trans engine.input),
      effect.output.trans (savedRegs.2.1.trans engine.output), effect.pool.trans (savedRegs.2.2.trans engine.pool),
      effect.stack.trans (entry.stack.trans engine.stack), ?_⟩
    intro p held
    have gap := caller_outside_delta _ ((work_valid c).slot (plan i).target) p (fun overlap => saved_apart c _ p ⟨overlap, held⟩)
    rw [write]
    exact (writeWords_outside _ _ _ 4 p gap).trans
      ((child_saved layout op p held).trans (by rw [entry.memory]; exact engine.saved p held))
  · intro slot value knownValue
    have read := (work_valid c).words_written (fieldMemory op callee) (plan i).target slot answer
    have same := slot_after_child layout op slot
    rw [write, read, same, entry.memory]
    by_cases hit : slot = (plan i).target
    · simp only [setSlot, if_pos hit, Option.some.injEq] at knownValue
      rw [if_pos hit, number, ← knownValue]
      exact ⟨rfl, value_range ..⟩
    · rw [if_neg hit]
      simp only [setSlot, if_neg hit] at knownValue
      exact slots _ _ knownValue

theorem planned_call {base : Addr} {c : Invocation base} {s : CPU} {trace} {known : SlotValues}
    (history : Native c c.cpu trace s) (engine : Engine c s) (slots : (workAt c.cpu).Holds s.mem known)
    (i : Fin 9) (site : s.pc = base + BitVec.ofNat 64 (argumentOffset i)) {a b : Nat}
    (left : valueOf known (plan i).lhs = some a) (right : valueOf known (plan i).rhs = some b) :
    ∃ events out, Native c s events out ∧ out.pc = base + BitVec.ofNat 64 (linkOffset i) ∧
      Engine c out ∧ (workAt c.cpu).Holds out.mem (setSlot known (plan i).target (fieldValue (plan i).operation prime a b)) := by
  obtain ⟨out, run, pc, next, result⟩ := planned_call_observed history engine slots i site left right
  exact ⟨_, out, run, pc, next, result⟩

end Crypto.P256.PointLoad.RISCV64
