import Proofs.BlsFp2Inverse.ARMReturn

namespace Crypto.BlsFp2Inverse.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp2Mul (fieldValue read_field_agree coeffs fieldRegion)
open Crypto.BlsFpNeg (Words modulus ofLE_words)
open Crypto.HMACSHA256 (regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open EthLib.Base.ByteOrder (ofLE)

theorem memory_frame {l : Layout} {spill : Region} {m out : Arm64.Memory} {run : List Site}
    (body : MemoryRun l spill m run out) (p : Address)
    (outside : ∀ site ∈ run, ¬(site.destination.area l).Contains p) (notStack : ¬spill.Contains p) :
    out.cells p = m.cells p := by
  induction body with
  | done => rfl
  | cons first rest ih =>
    exact (ih (fun site seen => outside site (List.mem_cons_of_mem _ seen))).trans
      (first.frame p (outside _ (List.Mem.head _)) notStack)

private theorem slot_shape (l : Layout) (slot : Slot) : slot.area l = fieldRegion (slot.area l).base := by
  cases slot <;> rfl

private theorem slot_input_after_enter {base : Address} (c : Invocation base) (saved : Captured c.cpu (captured c.cpu))
    (n : Nat) (track : (Slot.input n).tracked) :
    valueAt (layout c.cpu) (captured c.cpu).mem (.input n) = valueAt (layout c.cpu) c.cpu.mem (.input n) := by
  rw [value_at_tracked track, value_at_tracked track, saved.memory]
  apply congrArg Words.value
  have shape := slot_shape (layout c.cpu) (.input n)
  apply read_field_agree _ (shape ▸ slot_valid (valid_layout c) _ track)
  intro p hit
  have input := slot_inside (valid_layout c) (.input n) track p (shape.symm ▸ hit)
  exact saved_memory_outside c p (fun onStack => c.inputStack p ⟨input, saved_frame_inside c p onStack⟩)

private theorem saved_vs_dest {base : Address} (c : Invocation base) (site : Site) :
    (site.destination.area (layout c.cpu)).Disjoint (savedFrame c.cpu) := by
  have tempAway : (temporaryArea (layout c.cpu)).Disjoint (savedFrame c.cpu) := by
    rw [temporary_slice, savedFrame]
    exact regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by decide) (by change 1136 + 32 ≤ 1168; decide)
  have outAway : (outputArea (layout c.cpu)).Disjoint (savedFrame c.cpu) :=
    fun p h => c.outputStack p ⟨h.1, saved_frame_inside c p h.2⟩
  intro p ⟨here, inSaved⟩
  have inside := slot_inside (valid_layout c) site.destination (tracked_destination site) p here
  cases site
  · exact tempAway p ⟨inside, inSaved⟩
  · exact tempAway p ⟨inside, inSaved⟩
  · exact outAway p ⟨inside, inSaved⟩
  · exact tempAway p ⟨inside, inSaved⟩
  · exact outAway p ⟨inside, inSaved⟩
  · exact tempAway p ⟨inside, inSaved⟩
  · exact outAway p ⟨inside, inSaved⟩

theorem saved_word_after_body {base : Address} (c : Invocation base) {s : State}
    (saved : Captured c.cpu (captured c.cpu)) (ptr : Pointers c.cpu s)
    (body : MemoryRun (layout c.cpu) (nestedFrame c.cpu) (captured c.cpu).mem sites s.mem) (i : Fin 4) :
    s.mem.read64 (released s + BitVec.ofNat 64 (8 * i.val)) = c.cpu.readReg64 (savedReg i.val) := by
  let p := released s + BitVec.ofNat 64 (8 * i.val)
  have same : s.mem.read64 p = (captured c.cpu).mem.read64 p := by
    apply read64_eq_of_cells
    intro j
    have whereAt : (savedFrame c.cpu).Contains (p + BitVec.ofNat 64 j.val) := by
      dsimp only [p]
      rw [released_address ptr, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ (saved_frame_valid c) _ (by
        have := i.isLt; have := j.isLt; change 8 * i.val + j.val < 32; omega)
    have disjoint : (nestedFrame c.cpu).Disjoint (savedFrame c.cpu) :=
      regionSlices_disjoint _ 0 1040 1136 32 (frame_valid c) (by decide) (by change 1136 + 32 ≤ 1168; decide)
    exact memory_frame body _ (fun site _ fact => saved_vs_dest c site _ ⟨fact, whereAt⟩)
      (fun hit => disjoint _ ⟨hit, whereAt⟩)
  rw [same, saved.memory, saved_memory_formula]
  dsimp only [p]
  rw [released_address ptr, saved_frame_base]
  exact writeWords_word _ _ _ _ _ i.isLt (by decide)

def inputValue (s : State) : Crypto.BlsFp2Add.Element :=
  (coeffs s.mem (layout s).input).bytes

def outputValue (origin result : State) : Nat × Nat :=
  (coeffs result.mem (layout origin).output).values

theorem initial_values {base : Address} (c : Invocation base) (saved : Captured c.cpu (captured c.cpu)) :
    valueAt (layout c.cpu) (captured c.cpu).mem (.input 0) = ofLE (inputValue c.cpu).c0 ∧
      valueAt (layout c.cpu) (captured c.cpu).mem (.input 48) = ofLE (inputValue c.cpu).c1 := by
  constructor
  · rw [slot_input_after_enter c saved 0 (by decide), value_at_tracked (by decide : (Slot.input 0).tracked)]
    change fieldValue c.cpu.mem ((layout c.cpu).input + 0#64) = _
    rw [BitVec.add_zero]
    exact (ofLE_words _).symm
  · rw [slot_input_after_enter c saved 48 (by decide), value_at_tracked (by decide : (Slot.input 48).tracked)]
    exact (ofLE_words _).symm

private theorem abi_coverage : ∀ i : Fin 13,
    keptRegister (18 + i.val) = true ∨
      ∃ j : Fin 4, savedReg j.val = .gpr (BitVec.ofNat 5 (18 + i.val)) := by decide +kernel

theorem serial_abi {base : Address} (c : Invocation base) {middle : State}
    (capturedFacts : Captured c.cpu (captured c.cpu)) (ptr : Pointers c.cpu middle)
    (body : MemoryRun (layout c.cpu) (nestedFrame c.cpu) (captured c.cpu).mem sites middle.mem)
    (kept : Kept (captured c.cpu) middle) (finalStack : (returned middle).sp = c.cpu.sp) :
    ModeledCPUABI c.cpu (returned middle) := by
  have live := (enter_kept c.cpu).trans (kept.trans (returned_kept middle))
  refine ⟨?_, finalStack, live.vectors, live.fpsr, live.threadPointer⟩
  funext i
  rcases abi_coverage i with present | ⟨j, saved⟩
  · have bound : 18 + i.val < 2^5 := by have := i.isLt; omega
    have selected : keptRegister (BitVec.ofNat 5 (18 + i.val)).toNat = true := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
      exact present
    exact live.regs _ selected
  · simp only [nonvolatile, ← saved]
    rw [returned_saved, saved_word_after_body c capturedFacts ptr body]

structure SerialResult {base : Address} (c : Invocation base) (out : State) : Prop where
  value : outputValue c.cpu out = reference (inputValue c.cpu)
  code : out.readReg64 .x0 = 0#64
  returns : out.pc = c.cpu.readReg64 .lr
  stack : out.sp = c.cpu.sp
  abi : ModeledCPUABI c.cpu out
  frame : ∀ p, ¬(frame c.cpu).Contains p → ¬(outputArea (layout c.cpu)).Contains p →
    out.mem.cells p = c.cpu.mem.cells p
  live : out.status = .Running

theorem canonical_input {base : Address} (c : Invocation base) :
    ofLE (inputValue c.cpu).c0 < modulus ∧ ofLE (inputValue c.cpu).c1 < modulus := by
  have low := c.canonical.1
  have high := c.canonical.2
  constructor
  ·
    change ofLE (Crypto.BlsFpNeg.ARM64.readWords c.cpu.mem (layout c.cpu).input).bytes < modulus
    rw [ofLE_words]
    exact low
  ·
    change ofLE (Crypto.BlsFpNeg.ARM64.readWords c.cpu.mem ((layout c.cpu).input + 48#64)).bytes < modulus
    rw [ofLE_words]
    exact high

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem result_after_body {base : Address} (c : Invocation base) {middle : State}
    (saved : Captured c.cpu (captured c.cpu)) (ptr : Pointers c.cpu middle)
    (live : middle.status = .Running) (stable : Kept (captured c.cpu) middle)
    (mem : MemoryRun (layout c.cpu) (nestedFrame c.cpu) (captured c.cpu).mem sites middle.mem) :
    SerialResult c (returned middle) := by
  have values := initial_values c saved
  obtain ⟨lowBytes, highBytes⟩ := canonical_input c
  have result := memory_reference (valid_layout c) (slot_nested_apart c) mem _ values.1 values.2 lowBytes highBytes
  have originalLink := saved_word_after_body c saved ptr mem (1 : Fin 4)
  have finalStack : (returned middle).sp = c.cpu.sp := by
    change released middle + 32#64 = c.cpu.sp
    rw [released_address ptr, saved_frame_base, BitVec.sub_add_cancel]
  have output : outputValue c.cpu (returned middle) = reference (inputValue c.cpu) := by
    change outputValue c.cpu middle = _
    unfold outputValue
    change (fieldValue middle.mem (layout c.cpu).output,
      fieldValue middle.mem ((layout c.cpu).output + 48#64)) = _
    simpa only [Slot.area, outputArea, Crypto.HMACSHA256.regionSlice, BitVec.add_zero] using result
  refine ⟨output, ?_, ?_, finalStack, serial_abi c saved ptr mem stable finalStack, ?_, live⟩
  · simp (config := {decide := true}) [returned, State.readReg64, State.writeReg64, State.setPC,
      RegFile.read, RegFile.write, Reg.x0, Reg.x19, Reg.x20, Reg.x29, Reg.lr]
  · exact originalLink
  · intro p noStack noOutput
    have preserve := memory_frame mem p (fun site _ h => (destination_owned c site p h).elim noOutput noStack)
      (fun h => noStack (nested_inside c p h))
    change middle.mem.cells p = c.cpu.mem.cells p
    rw [preserve, saved.memory]
    exact saved_memory_outside c p (fun h => noStack (saved_frame_inside c p h))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem serial {base : Address} (c : Invocation base) :
    ∃ out trace, LinkedExecution (imageAt base) c.cpu trace out ∧ SerialResult c out := by
  obtain ⟨_, before, saved, context⟩ := start_body c
  have values := initial_values c saved
  obtain ⟨lowBytes, highBytes⟩ := canonical_input c
  have atFirst : (captured c.cpu).pc = base + BitVec.ofNat 64 (setupOffset .squareReal) := by
    rw [saved.pc, c.pc]
    rfl
  obtain ⟨middle, _, bodyPath, ptr, ctx, pc, live, stable, mem⟩ :=
    body_run c (captured_pointers saved) context atFirst (saved.live.trans c.live)
      (values.1.symm ▸ lowBytes) (values.2.symm ▸ highBytes)
  obtain ⟨_, finish⟩ := leave_run c ptr ctx pc live
  exact ⟨returned middle, _, before.append (bodyPath.append finish), result_after_body c saved ptr live stable mem⟩

end Crypto.BlsFp2Inverse.ARM64
