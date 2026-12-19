import Proofs.P256PointLoad.X86FieldPath
import Proofs.P256ModPow.X86Memory

namespace Crypto.P256.PointLoad.X86_64

open Crypto.Ed25519.ScalarMul.X86_64 (reordered)
open X86
open Crypto.Baseline (Region)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlice_subset regionSlices_disjoint disjoint_subsets)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.P256.ModPow.X86_64 (write_one_outside)
open Crypto.P256.PointLoad.ARM64 (Slot SlotOwner SlotValues FieldOp plan valueOf setSlot fieldValue value_range)

set_option maxRecDepth 21000
set_option maxHeartbeats 12500000

theorem view_cells (left right : Mem) (p : Val) (equal : left.read p = right.read p) :
    (byteView left).cells p = (byteView right).cells p := by
  change (Arm64.Memory.ofFn left.read).cells p = (Arm64.Memory.ofFn right.read).cells p
  simp [Arm64.Memory.ofFn, equal]

theorem field_read_view (m : Mem) (p : Val) : readLimbs m p = Crypto.P256.ModAdd.ARM64.readLimbs (byteView m) p := by
  simp only [readLimbs, Crypto.P256.ModAdd.ARM64.readLimbs, byteView_read64]

theorem history_keeps_table {base : Val} {c : Invocation base} {events} {s : Cpu}
    (history : LinkedReplay (family base) c.authority c.cpu events s) :
    ∀ p, (tableAt base).Contains p → (byteView s.mem).cells p = (byteView c.cpu.mem).cells p := by
  intro p holds
  apply view_cells
  exact history.keeps_unwritable p (fun write => c.separated _ (c.permissions.write _ write) (.inr (.inl holds)))

theorem history_keeps_input {base : Val} {c : Invocation base} {events} {s : Cpu}
    (history : LinkedReplay (family base) c.authority c.cpu events s) :
    ∀ p, (inputAt c.cpu).Contains p → (byteView s.mem).cells p = (byteView c.cpu.mem).cells p := by
  intro p holds
  apply view_cells
  exact history.keeps_unwritable p (fun write => c.separated _ (c.permissions.write _ write) (.inr (.inr (.inl holds))))

private theorem operand_value {base : Val} {c : Invocation base} {s : Cpu} {trace}
    (history : LinkedReplay (family base) c.authority c.cpu trace s) {known : SlotValues}
    (valid : (workAt c.cpu).Holds (byteView s.mem) known) (operand : ARM64.Operand) {value : Nat}
    (someValue : valueOf known operand = some value) :
    (readLimbs s.mem ((workAt c.cpu).operand (tableAt base) operand).base).value = value ∧ value < prime := by
  rw [field_read_view]
  cases operand with
  | slot slot => exact valid slot value someValue
  | encoding =>
    have mem := read_limbs_on c.readConstants.valid (history_keeps_table history) 72 (by change 72 + 32 ≤ 304; decide)
    have original := (field_read_view _ _).symm.trans c.encoding
    have loaded : Crypto.P256.ModAdd.ARM64.readLimbs (byteView s.mem)
        ((workAt c.cpu).operand (tableAt base) .encoding).base = encodingWords := mem.trans original
    cases Option.some.inj someValue
    exact ⟨(congrArg Words.value loaded).trans encoding_words_value, encoding_words_range⟩
  | curveCoefficient =>
    have mem := read_limbs_on c.readConstants.valid (history_keeps_table history) 272 (by change 272 + 32 ≤ 304; decide)
    have original := (field_read_view _ _).symm.trans c.coefficient
    have loaded : Crypto.P256.ModAdd.ARM64.readLimbs (byteView s.mem)
        ((workAt c.cpu).operand (tableAt base) .curveCoefficient).base = coefficientWords := mem.trans original
    cases Option.some.inj someValue
    exact ⟨(congrArg Words.value loaded).trans coefficient_words_value, coefficient_words_range⟩

private theorem link_in_child {base : Val} (c : Invocation base) :
    ∀ p, (childLink c.cpu).Contains p → (childStack c.cpu).Contains p :=
  regionSlice_subset _ 48 8 0 56 c.writeStack.valid (by decide) (by decide) (by change 56 ≤ 240; decide)

private theorem scratch_in_child {base : Val} (c : Invocation base) :
    ∀ p, (childScratch c.cpu).Contains p → (childStack c.cpu).Contains p :=
  regionSlice_subset _ 0 48 0 56 c.writeStack.valid (by decide) (by decide) (by change 56 ≤ 240; decide)

private theorem child_link_valid {base : Val} (c : Invocation base) : (childLink c.cpu).Valid :=
  regionSlice_valid _ _ _ c.writeStack.valid (by change 48 + 8 ≤ 240; decide)

private theorem slot_in_buffer {base : Val} (c : Invocation base) (slot : Slot) :
    (childStack c.cpu).Disjoint ((workAt c.cpu).slot slot) := by
  have buffer : (childStack c.cpu).Disjoint ((workAt c.cpu).buffer slot.owner) := by
    cases slot.owner
    · exact child_locals_disjoint c
    · exact child_point_disjoint c
  exact disjoint_subsets buffer (fun _ h => h) ((work_valid c).slot_inside slot)

private theorem parent_saved_layout (s : Cpu) : savedAt s = regionSlice (stackAt s) 192 48 := by
  have address : Crypto.HMACSHA256.X86_64.savedBase s = s.regs.get .rsp - 240#64 + 192#64 := by
    change s.regs.get .rsp - 48#64 = _
    bv_omega
  exact congrArg (fun p => Region.mk p 48) address

theorem saved_apart {base : Val} (c : Invocation base) (slot : Slot) :
    ((workAt c.cpu).slot slot).Disjoint (savedAt c.cpu) := by
  have stackSeparate : (workAt c.cpu).locals.Disjoint (savedAt c.cpu) := by
    rw [parent_saved_layout]
    exact regionSlices_disjoint _ _ _ _ _ c.writeStack.valid (by decide) (by change 192 + 48 ≤ 240; decide)
  have buffer : ((workAt c.cpu).buffer slot.owner).Disjoint (savedAt c.cpu) := by
    cases slot.owner
    · exact stackSeparate
    · exact fun p hit => c.stackOutput p ⟨regionSlice_inside _ 192 48 c.writeStack.valid
        (by change 192 + 48 ≤ 240; decide) p (parent_saved_layout c.cpu ▸ hit.2), hit.1⟩
  exact disjoint_subsets buffer ((work_valid c).slot_inside slot) (fun _ h => h)

private theorem call_frame_byte {base : Val} {c : Invocation base} {s : Cpu} {i : Fin 9}
    (call : EnteredCall i base s (entered i s))
    (layout : ChildLayout c i (entered i s)) (p : Val) (away : ¬(childLink c.cpu).Contains p) :
    (byteView (entered i s).mem).cells p = (byteView s.mem).cells p := by
  apply view_cells
  rw [call.memory, ← call.stack, show (entered i s).regs.get .rsp = _ from congrArg Region.base layout.link]
  exact write_one_outside s.mem _ (child_link_valid c) (by change 8 ≤ 8; decide) _ p away

private theorem field_frame_byte {base : Val} {c : Invocation base} {s : Cpu} {i : Fin 9}
    (layout : ChildLayout c i s) (op : FieldOp) (p : Val)
    (away : ¬(childStack c.cpu).Contains p) (other : ¬((workAt c.cpu).slot (plan i).target).Contains p) :
    (fieldMemory op s).cells p = (byteView s.mem).cells p := by
  have gap := caller_outside_delta _ ((work_valid c).slot (plan i).target) p other
  have dest : s.regs.get .rcx = ((workAt c.cpu).slot (plan i).target).base := congrArg Region.base layout.result
  cases op
  · apply view_cells
    apply Crypto.P256.ModMul.X86_64.pushed_byte
    apply caller_outside_delta (Crypto.P256.ModMul.X86_64.scratchRegion (reordered s)) layout.footprints.scratch
    intro hit
    exact away (scratch_in_child c p (layout.scratch ▸ hit))
  · rw [fieldMemory, dest]
    exact writeWords_outside _ _ _ 4 p gap
  · rw [fieldMemory, dest]
    exact writeWords_outside _ _ _ 4 p gap

private theorem call_regions {base : Val} {c : Invocation base} {i : Fin 9} {s : Cpu}
    (layout : ChildLayout c i s) :
    (Crypto.P256.ModMul.X86_64.resultRegion (reordered s)).Disjoint (Crypto.P256.ModMul.X86_64.tableRegion (reordered s)) ∧
    (Crypto.P256.ModMul.X86_64.resultRegion (reordered s)).Disjoint (Crypto.P256.ModMul.X86_64.linkRegion (reordered s)) := by
  have exclusive (p : Val) (owns : ((workAt c.cpu).slot (plan i).target).Contains p) :
      (borrowScope base c.cpu).exclusive p := by
    have contained := (work_valid c).slot_inside (plan i).target p owns
    cases owner : (plan i).target.owner
    · apply Or.inr
      exact regionSlice_inside _ _ _ c.writeStack.valid (by change 56 + 128 ≤ 240; decide) p
        (by simpa only [owner] using contained)
    · exact .inl (by simpa only [owner] using contained)
  constructor
  · rw [layout.result, layout.table]
    intro p hit
    exact c.separated p (exclusive p hit.1) (.inr (.inl (regionSlice_inside _ 0 40 c.readConstants.valid
      (by change 40 ≤ 304; decide) p hit.2)))
  · rw [layout.result, layout.link]
    exact fun p hit => slot_in_buffer c _ p ⟨link_in_child c p hit.2, hit.1⟩

private theorem leaf_operands {base : Val} {c : Invocation base} {i : Fin 9} {s : Cpu}
    (layout : ChildLayout c i s) (running : s.ms = none)
    (left : (fieldRead s .rdi).value < (fieldRead s .rdx).value)
    (right : (fieldRead s .rsi).value < (fieldRead s .rdx).value)
    (returns : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) : LeafOperands s := by
  obtain ⟨table, link⟩ := call_regions layout
  have modulusSpan : (regionSlice (Crypto.P256.ModMul.X86_64.tableRegion (reordered s)) 0 32).Disjoint
      (Crypto.P256.ModMul.X86_64.resultRegion (reordered s)) := fun p h =>
    table p ⟨h.2, regionSlice_inside _ 0 32 layout.footprints.table (by change 32 ≤ 40; decide) p h.1⟩
  refine ⟨running, left, right, ?_, ?_, returns⟩
  · intro i
    apply caller_outside_delta (Crypto.P256.ModMul.X86_64.resultRegion (reordered s)) layout.footprints.result
    intro inside
    apply modulusSpan _ ⟨?_, inside⟩
    have valid := regionSlice_valid _ 0 32 layout.footprints.table (by change 32 ≤ 40; decide)
    have inModulus := caller_region_contains_offset _ valid i.val (by change i.val < 32; exact i.isLt)
    simpa only [regionSlice, Crypto.P256.ModMul.X86_64.tableRegion, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using inModulus
  · intro i
    apply caller_outside_delta (Crypto.P256.ModMul.X86_64.resultRegion (reordered s)) layout.footprints.result
    intro inside
    exact link _ ⟨inside, caller_region_contains_offset _ (layout.link ▸ child_link_valid c) _ i.isLt⟩

theorem planned_call_observed {base : Val} {c : Invocation base} {s : Cpu} {trace} {known : SlotValues}
    (history : LinkedReplay (family base) c.authority c.cpu trace s) (engine : Engine c s)
    (slots : (workAt c.cpu).Holds (byteView s.mem) known)
    (i : Fin 9) (site : s.rip = base + BitVec.ofNat 64 (argumentOffset i)) {a b : Nat}
    (left : valueOf known (plan i).lhs = some a) (right : valueOf known (plan i).rhs = some b) :
    ∃ out, LinkedReplay (family base) c.authority s (fieldTrace i s) out ∧
      out.rip = base + BitVec.ofNat 64 (linkOffset i) ∧ Engine c out ∧
      (workAt c.cpu).Holds (byteView out.mem) (setSlot known (plan i).target (fieldValue (plan i).operation prime a b)) ∧ ChildReady c (operationAt i) (entered i s) := by
  let callee := entered i s
  let op := operationAt i
  let out := fieldRun op callee
  have target := child_canonical c i
  have entry := enter_call_effect i base s engine.running site target
  have layout := child_layout engine i site target
  have frame := layout.footprints
  have callFrame (p : Val) (outside : ¬(childStack c.cpu).Contains p) :
      (byteView callee.mem).cells p = (byteView s.mem).cells p :=
    call_frame_byte entry layout p (fun hit => outside (link_in_child c p hit))
  have operand (which : ARM64.Operand) {value : Nat} (selected : valueOf known which = some value) :
      (readLimbs callee.mem ((workAt c.cpu).operand (tableAt base) which).base).value = value ∧ value < prime := by
    have valid := (work_valid c).operand c.readConstants.valid rfl which
    have apart := (work_valid c).operand_disjoint c.readConstants.valid rfl (child_locals_disjoint c)
      (child_point_disjoint c) (child_table_disjoint c) which
    have same := read_limbs_on valid (fun p hit => callFrame p (fun opposite => apart p ⟨opposite, hit⟩)) 0
      (by cases which <;> change 32 ≤ 32 <;> decide)
    rw [BitVec.add_zero] at same
    rw [field_read_view, same, ← field_read_view]
    exact operand_value history slots which selected
  have leftValue : (fieldRead callee .rdi).value = a ∧ a < prime := by
    rw [fieldRead, show callee.regs.get .rdi = _ from congrArg Region.base layout.left]
    exact operand _ left
  have rightValue : (fieldRead callee .rsi).value = b ∧ b < prime := by
    rw [fieldRead, show callee.regs.get .rsi = _ from congrArg Region.base layout.right]
    exact operand _ right
  have tableAgreement (p : Val) (held : (tableAt base).Contains p) :
      (byteView callee.mem).cells p = (byteView c.cpu.mem).cells p :=
    (callFrame p (fun overlap => child_table_disjoint c p ⟨overlap, held⟩)).trans
      (history_keeps_table history p held)
  have ptr : callee.regs.get .rdx = (tableAt base).base := entry.constants.trans engine.pool
  have primeMemory : fieldRead callee .rdx = primeWords := by
    have same := read_limbs_on c.readConstants.valid tableAgreement 0 (by change 32 ≤ 304; decide)
    rw [BitVec.add_zero] at same
    rw [fieldRead, ptr, field_read_view]
    exact same.trans ((field_read_view _ _).symm.trans c.prime)
  have inv : callee.mem.readSize .q (callee.regs.get .rdx + 32#64) = 1#64 := by
    rw [ptr, byteView_read64]
    exact (read_word_on c.readConstants.valid tableAgreement 32 (by change 40 ≤ 304; decide)).trans
      ((byteView_read64 _ _).symm.trans c.inverse)
  have returns : canonical (callee.mem.readSize .q (callee.regs.get .rsp)) = true := by
    rw [show callee.mem.readSize .q (callee.regs.get .rsp) = _ from entry.link]
    exact link_canonical c i
  have leftReduced : (fieldRead callee .rdi).value < (fieldRead callee .rdx).value := by
    rw [leftValue.1, primeMemory, prime_words_value]
    exact leftValue.2
  have rightReduced : (fieldRead callee .rsi).value < (fieldRead callee .rdx).value := by
    rw [rightValue.1, primeMemory, prime_words_value]
    exact rightValue.2
  have mod : Crypto.P256.ModMul.Modulus (fieldRead callee .rdx).value
      (callee.mem.readSize .q (callee.regs.get .rdx + 32#64)).toNat := by
    rw [primeMemory, inv]
    exact modulus_inverse
  have values : ∃ words, FieldEffect op callee out words := by
    change ∃ words, FieldEffect op callee (fieldRun op callee) words
    cases op with
    | mul => exact mul_field_effect callee frame entry.live returns mod rightReduced
    | add => exact add_field_effect callee (leaf_operands layout entry.live leftReduced rightReduced returns)
    | sub => exact sub_field_effect callee (leaf_operands layout entry.live leftReduced rightReduced returns)
  obtain ⟨answer, run, effect, ready⟩ := run_child_observed engine i site values (fun _ => mul_inputs (reordered callee) frame entry.live mod rightReduced)
  have number := effect.value
  rw [operation_plan, primeMemory, prime_words_value, leftValue.1, rightValue.1] at number
  have writes : byteView out.mem = Crypto.P256.ModAdd.ARM64.writeLimbs (fieldMemory op callee)
      ((workAt c.cpu).slot (plan i).target).base answer := by
    rw [← show callee.regs.get .rcx = _ from congrArg Region.base layout.result]
    exact effect.memory
  have stable (p : Val) (away : ¬(childStack c.cpu).Contains p)
      (other : ¬((workAt c.cpu).slot (plan i).target).Contains p) :
      (fieldMemory op callee).cells p = (byteView s.mem).cells p :=
    (field_frame_byte layout op p away other).trans (callFrame p away)
  have callCanonical : canonical ((execute (callArguments i) s).rip + 5#64 + displacement i) = true := by
    have prep := prepare_arguments i s engine.running
    have address : ∀ j : Fin 9,
        BitVec.ofNat 64 (branchOffset j) + 5#64 + displacement j = BitVec.ofNat 64 (targetOffset j) := by decide +kernel
    have ready : (execute (callArguments i) s).rip = base + BitVec.ofNat 64 (branchOffset i) := by
      rw [prep.pc, site, BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl
    have located : (execute (callArguments i) s).rip + 5#64 + displacement i = base + BitVec.ofNat 64 (targetOffset i) := by
      calc
        _ = base + (BitVec.ofNat 64 (branchOffset i) + 5#64 + displacement i) := by simp only [ready, BitVec.add_assoc]
        _ = _ := by rw [address]
    rwa [located]
  have regs := entered_preserves i s engine.running callCanonical
  refine ⟨out, run, effect.pc.trans entry.link, ?_, ?_, ready⟩
  · refine ⟨fun image => run.keeps_code (c.executable image) (engine.images image),
      effect.input.trans (regs.1.trans engine.input), effect.output.trans (regs.2.1.trans engine.output),
      effect.constants.trans (regs.2.2.trans engine.pool), ?_, effect.live, ?_⟩
    · rw [effect.stack, entry.stack, BitVec.sub_add_cancel]
      exact engine.stack
    · intro p saved
      have parent : (childStack c.cpu).Disjoint (savedAt c.cpu) := by
        rw [parent_saved_layout]
        exact regionSlices_disjoint _ _ _ _ _ c.writeStack.valid (by decide) (by change 192 + 48 ≤ 240; decide)
      have outside : ¬((workAt c.cpu).slot (plan i).target).Contains p := fun overlap => saved_apart c _ p ⟨overlap, saved⟩
      have gap := caller_outside_delta _ ((work_valid c).slot (plan i).target) p outside
      have equal := (writeWords_outside (fieldMemory op callee) _ (Crypto.P256.ModAdd.ARM64.wordAt answer) 4 p gap).trans
        (stable p (fun hit => parent p ⟨hit, saved⟩) outside)
      rw [← byteView_read out.mem p, writes]
      exact (read8_of_cell p equal).trans (engine.saved p saved)
  · intro slot value initialized
    have read := (work_valid c).words_written (fieldMemory op callee) (plan i).target slot answer
    rw [writes, read]
    by_cases hit : slot = (plan i).target
    · simp only [setSlot, if_pos hit, Option.some.injEq] at initialized
      rw [if_pos hit, number, ← initialized]
      exact ⟨rfl, value_range ..⟩
    · rw [if_neg hit]
      simp only [setSlot, if_neg hit] at initialized
      have toOld := read_limbs_on ((work_valid c).slot slot) (fun p inside =>
        stable p (fun wrong => slot_in_buffer c slot p ⟨wrong, inside⟩)
          (fun other => (work_valid c).disjoint (Ne.symm hit) p ⟨other, inside⟩)) 0 (by change 32 ≤ 32; decide)
      have same : (workAt c.cpu).words (fieldMemory op callee) slot = (workAt c.cpu).words (byteView s.mem) slot := by
        simpa only [WorkingMemory.words, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using toOld
      rw [same]
      exact slots _ _ initialized

theorem planned_call {base : Val} {c : Invocation base} {s : Cpu} {trace} {known : SlotValues}
    (history : LinkedReplay (family base) c.authority c.cpu trace s) (engine : Engine c s)
    (slots : (workAt c.cpu).Holds (byteView s.mem) known)
    (i : Fin 9) (site : s.rip = base + BitVec.ofNat 64 (argumentOffset i)) {a b : Nat}
    (left : valueOf known (plan i).lhs = some a) (right : valueOf known (plan i).rhs = some b) :
    ∃ events out, LinkedReplay (family base) c.authority s events out ∧
      out.rip = base + BitVec.ofNat 64 (linkOffset i) ∧ Engine c out ∧
      (workAt c.cpu).Holds (byteView out.mem) (setSlot known (plan i).target (fieldValue (plan i).operation prime a b)) := by
  obtain ⟨out, path, pc, next, known, _⟩ := planned_call_observed history engine slots i site left right
  exact ⟨_, out, path, pc, next, known⟩

end Crypto.P256.PointLoad.X86_64
