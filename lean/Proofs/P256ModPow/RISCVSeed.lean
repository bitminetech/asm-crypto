import Proofs.P256ModPow.RISCVInvocation

namespace Crypto.P256.ModPow.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word)
open Crypto.HMACSHA256.RISCV64 (enteredFrame enteredFrame_outside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.ModAdd (Words)

theorem memory_copy_words (m source : Arm64.Memory) (dest src : Addr) :
    readLimbs (writeWords m dest (fun i => source.read64 (src + BitVec.ofNat 64 (8 * i))) 4) dest =
      readLimbs source src := by
  let data := fun i => source.read64 (src + BitVec.ofNat 64 (8 * i))
  have words (i : Fin 4) :
      (writeWords m dest data 4).read64 (dest + BitVec.ofNat 64 (8 * i.val)) = data i.val :=
    writeWords_word m dest data 4 i.val i.isLt (by decide)
  have first := words 0
  change (writeWords m dest data 4).read64 (dest + 0#64) = source.read64 (src + 0#64) at first
  rw [BitVec.add_zero, BitVec.add_zero] at first
  unfold readLimbs
  rw [first, show (writeWords m dest data 4).read64 (dest + 8#64) = source.read64 (src + 8#64) from words 1,
    show (writeWords m dest data 4).read64 (dest + 16#64) = source.read64 (src + 16#64) from words 2,
    show (writeWords m dest data 4).read64 (dest + 24#64) = source.read64 (src + 24#64) from words 3]

theorem word_writes_frame (m : Arm64.Memory) (r : Region) (space : r.Valid) (width : 32 ≤ r.bytes)
    (words : Nat → Addr) (p : Addr) (outside : ¬r.Contains p) :
    (writeWords m r.base words 4).cells p = m.cells p :=
  writeWords_outside m r.base words 4 p (width.trans (caller_outside_delta r space p outside))

namespace Invocation
variable {base : Addr} (c : Invocation base)

theorem opened_state : Opened c.cpu (opened c.cpu) := opened_effect c.cpu

attribute [local irreducible] opened

theorem opened_area : workArea (opened c.cpu) = regionSlice (stack c.cpu) 0 96 := by
  change (⟨(opened c.cpu).reg 2 - 32#64, 96⟩ : Region) = regionSlice (stack c.cpu) 0 96
  rw [c.opened_state.stack, BitVec.sub_sub]
  rw [stack, stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem area_inside (p : Addr) (h : (workArea (opened c.cpu)).Contains p) : (stack c.cpu).Contains p :=
  regionSlice_inside _ 0 96 c.stack_valid (by change 96 ≤ 208; decide) p (c.opened_area ▸ h)

theorem opened_table : tableRegion (opened c.cpu) = regionSlice (configuration c.cpu) 0 40 := by
  change (⟨(opened c.cpu).reg 19, 40⟩ : Region) = ⟨c.cpu.reg 13 + 0#64, 40⟩
  rw [c.opened_state.table, BitVec.add_zero]

theorem opened_exp : exponentRegion (opened c.cpu) = exponentInput c.cpu := by
  change (⟨(opened c.cpu).reg 18, 32⟩ : Region) = ⟨c.cpu.reg 12, 32⟩
  rw [c.opened_state.exponent]

theorem opened_layout : RoundLayout (opened c.cpu) := by
  constructor
  · rw [c.opened_area]
    exact regionSlice_valid _ 0 96 c.stack_valid (by change 96 ≤ 208; decide)
  · rw [c.opened_exp]
    exact c.exponent.extent
  · rw [c.opened_table]
    exact regionSlice_valid _ 0 40 c.table.extent (by change 40 ≤ 72; decide)
  · intro p ⟨localCell, exp⟩
    exact c.stackExponent p ⟨c.area_inside p localCell, c.opened_exp ▸ exp⟩
  · intro p ⟨localCell, table⟩
    rw [c.opened_table] at table
    exact c.stackConfig p ⟨c.area_inside p localCell, regionSlice_inside _ 0 40 c.table.extent
      (by change 40 ≤ 72; decide) p table⟩

theorem input_inside (p : Addr) (h : (inputSlot (opened c.cpu)).Contains p) : (stack c.cpu).Contains p :=
  c.area_inside p (regionSlice_inside _ 32 32 c.opened_layout.stack (by change 64 ≤ 96; decide) p h)

theorem result_inside (p : Addr) (h : (resultSlot (opened c.cpu)).Contains p) : (stack c.cpu).Contains p :=
  c.area_inside p (regionSlice_inside _ 64 32 c.opened_layout.stack (by change 96 ≤ 96; decide) p h)

theorem saved_valid : (spillRegion c.cpu).Valid :=
  regionSlice_valid _ 96 104 c.stack_valid (by change 200 ≤ 208; decide)

theorem saved_inside (p : Addr) (h : (spillRegion c.cpu).Contains p) : (stack c.cpu).Contains p :=
  regionSlice_inside _ 96 104 c.stack_valid (by change 200 ≤ 208; decide) p h

theorem saved_base : (spillRegion c.cpu).base = c.cpu.reg 2 - 176#64 + 64#64 := by
  change (c.cpu.reg 2 - 208#64 + 96#64) = _
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem opened_cell (p : Addr) (away : ¬(stack c.cpu).Contains p) :
    (opened c.cpu).mem.cells p = c.cpu.mem.cells p := by
  have outside := caller_outside_delta _ c.saved_valid p (fun h => away (c.saved_inside p h))
  rw [c.saved_base] at outside
  rw [c.opened_state.memory]
  exact enteredFrame_outside .entry c.cpu p outside

theorem copies_separate : CopySeparation (opened c.cpu) := by
  let s := opened c.cpu
  have config (i : Nat) (hi : i < 4) (j : Fin 8) :
      (configuration c.cpu).Contains (s.reg 19 + BitVec.ofNat 64 (40 + 8 * i) + BitVec.ofNat 64 j.val) := by
    simp only [s, c.opened_state.table, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.table.extent _ (by
      change 40 + 8 * i + j.val < 72
      have := j.isLt
      omega)
  constructor
  · intro i hi j
    let p := s.reg 11 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j.val
    have within : (input c.cpu).Contains p := by
      simp only [p, s, c.opened_state.source, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ c.source.extent _ (by
        change 8 * i + j.val < 32
        have := j.isLt
        omega)
    have apart : ¬(inputSlot s).Contains p := fun h => c.stackInput p ⟨c.input_inside p h, within⟩
    have delta := caller_outside_delta _ c.opened_layout.left_valid p apart
    rwa [input_slot_base] at delta
  · intro i hi j
    let p := s.reg 19 + BitVec.ofNat 64 (40 + 8 * i) + BitVec.ofNat 64 j.val
    have apart : ¬(inputSlot s).Contains p := fun h => c.stackConfig p ⟨c.input_inside p h, config i hi j⟩
    have delta := caller_outside_delta _ c.opened_layout.left_valid p apart
    rwa [input_slot_base] at delta
  · intro i hi j
    let p := s.reg 19 + BitVec.ofNat 64 (40 + 8 * i) + BitVec.ofNat 64 j.val
    have apart : ¬(resultSlot s).Contains p := fun h => c.stackConfig p ⟨c.result_inside p h, config i hi j⟩
    have delta := caller_outside_delta _ c.opened_layout.result_valid p apart
    rwa [result_slot_base] at delta

def loopStart : CPU := readyState (opened c.cpu)

theorem entry_exact : run enter c.cpu = c.loopStart := enter_exec c.cpu

theorem entered : Initialized (opened c.cpu) c.loopStart := initialized_effect _ c.copies_separate

attribute [local irreducible] loopStart

theorem loop_begin : c.loopStart.pc = base + 86#64 := by
  rw [c.entered.pc, c.opened_state.pc, c.pc, BitVec.add_assoc]
  rfl

theorem ready_pointers : Pointers (opened c.cpu) c.loopStart :=
  ⟨c.entered.registers 2 (by decide) (by decide), c.entered.registers 9 (by decide) (by decide),
    c.entered.registers 18 (by decide) (by decide), c.entered.registers 19 (by decide) (by decide)⟩

set_option maxHeartbeats 3200000 in
theorem initialized_cell (p : Addr) (awayInput : ¬(inputSlot (opened c.cpu)).Contains p)
    (awayResult : ¬(resultSlot (opened c.cpu)).Contains p) :
    c.loopStart.mem.cells p = (opened c.cpu).mem.cells p := by
  let s := opened c.cpu
  have first := word_writes_frame s.mem (inputSlot s) c.opened_layout.left_valid (by change 32 ≤ 32; decide)
    (fun i => s.mem.read64 (s.reg 11 + BitVec.ofNat 64 (8 * i))) p awayInput
  have second := word_writes_frame (baseMemory s) (resultSlot s) c.opened_layout.result_valid
    (by change 32 ≤ 32; decide) (fun i => s.mem.read64 (s.reg 19 + BitVec.ofNat 64 (40 + 8 * i))) p awayResult
  rw [input_slot_base] at first
  rw [result_slot_base] at second
  change (baseMemory s).cells p = s.mem.cells p at first
  change (initializedMemory s).cells p = (baseMemory s).cells p at second
  have started : c.loopStart.mem.cells p = (initializedMemory s).cells p :=
    congrArg (fun m : Arm64.Memory => m.cells p) c.entered.memory
  exact started.trans (second.trans first)

theorem ready_cell (p : Addr) (away : ¬(stack c.cpu).Contains p) :
    c.loopStart.mem.cells p = c.cpu.mem.cells p :=
  (c.initialized_cell p (fun h => away (c.input_inside p h)) (fun h => away (c.result_inside p h))).trans
    (c.opened_cell p away)

theorem ready_modulus : modulus c.loopStart = initialModulus c.cpu := by
  have same : (tableRegion c.loopStart).base = (configuration c.cpu).base := by
    rw [c.ready_pointers.table_region, c.opened_table]
    exact BitVec.add_zero _
  unfold modulus
  rw [same, read_limbs_of_agreement c.cpu.mem c.loopStart.mem (configuration c.cpu) c.table.extent (by decide : 32 ≤ 72)
    (fun p h => c.ready_cell p (fun k => c.stackConfig p ⟨k, h⟩))]

theorem ready_inverse : inverse c.loopStart = initialInverse c.cpu := by
  have same : (tableRegion c.loopStart).base = (configuration c.cpu).base := by
    rw [c.ready_pointers.table_region, c.opened_table]
    exact BitVec.add_zero _
  unfold inverse
  rw [same, read_word_of_agreement c.cpu.mem c.loopStart.mem (configuration c.cpu) c.table.extent
    (fun p h => c.ready_cell p (fun k => c.stackConfig p ⟨k, h⟩)) 32 (by decide : 40 ≤ 72)]

theorem ready_exponent : exponentValue c.loopStart = initialExponent c.cpu := by
  unfold exponentValue
  rw [c.ready_pointers.exponent_region, c.opened_exp,
    read_limbs_of_agreement c.cpu.mem c.loopStart.mem (exponentInput c.cpu) c.exponent.extent (by decide : 32 ≤ 32)
      (fun p h => c.ready_cell p (fun k => c.stackExponent p ⟨k, h⟩))]

theorem ready_base : multiplicand c.loopStart = initialBase c.cpu := by
  let s := opened c.cpu
  have apart := regionSlices_disjoint (workArea s) 32 32 64 32 c.opened_layout.stack (by decide)
    (by change 96 ≤ 96; decide)
  have before := read_limbs_of_agreement (baseMemory s) c.loopStart.mem (inputSlot s)
    c.opened_layout.left_valid (by change 32 ≤ 32; decide) (fun p hit => by
      rw [c.entered.memory, initializedMemory, ← result_slot_base]
      exact word_writes_frame _ _ c.opened_layout.result_valid (by change 32 ≤ 32; decide) _ p
        (fun other => apart p ⟨hit, other⟩))
  have original : readLimbs s.mem (s.reg 11) = readLimbs c.cpu.mem (input c.cpu).base := by
    rw [c.opened_state.source]
    exact read_limbs_of_agreement _ _ (input c.cpu) c.source.extent (by decide : 32 ≤ 32)
      (fun p h => c.opened_cell p (fun k => c.stackInput p ⟨k, h⟩))
  unfold multiplicand
  rw [c.ready_pointers.initial_slot, before, baseMemory, input_slot_base, memory_copy_words, original]

theorem ready_one : accumulator c.loopStart = encodeMont (initialModulus c.cpu) 1 := by
  let s := opened c.cpu
  have original : readLimbs s.mem (s.reg 19 + 40#64) =
      readLimbs c.cpu.mem ((configuration c.cpu).base + 40#64) := by
    rw [c.opened_state.table]
    let tail := regionSlice (configuration c.cpu) 40 32
    have fits : 40 + 32 ≤ (configuration c.cpu).bytes := by change 72 ≤ 72; decide
    exact read_limbs_of_agreement _ _ tail (regionSlice_valid _ _ _ c.table.extent fits) (by decide : 32 ≤ 32)
      (fun p h => c.opened_cell p (fun k => c.stackConfig p ⟨k, regionSlice_inside _ _ _ c.table.extent fits p h⟩))
  have addr (i : Nat) : s.reg 19 + BitVec.ofNat 64 (40 + 8 * i) =
      s.reg 19 + 40#64 + BitVec.ofNat 64 (8 * i) := by rw [BitVec.ofNat_add, BitVec.add_assoc]
  unfold accumulator
  rw [c.ready_pointers.result_slot, c.entered.memory, initializedMemory, result_slot_base]
  rw [show (fun i => (opened c.cpu).mem.read64 ((opened c.cpu).reg 19 + BitVec.ofNat 64 (40 + 8 * i))) =
      (fun i => s.mem.read64 (s.reg 19 + 40#64 + BitVec.ofNat 64 (8 * i))) from
    funext fun i => congrArg s.mem.read64 (addr i)]
  rw [memory_copy_words, original]
  exact c.one

theorem ready_round : RoundReady c.loopStart := by
  refine ⟨c.ready_pointers.layout c.opened_layout, ?_, ?_, ?_⟩
  · rw [c.ready_modulus, c.ready_inverse]
    exact c.operands
  · rw [c.ready_modulus, c.ready_base]
    exact c.reduced
  · rw [c.ready_modulus, c.ready_one]
    exact Nat.mod_lt _ c.operands.positive

theorem ready_seed : accumulator c.loopStart =
    referenceValue (modulus c.loopStart) (multiplicand c.loopStart) (exponentValue c.loopStart / 2 ^ 256) := by
  rw [c.ready_modulus, c.ready_exponent, c.ready_one]
  have fits : initialExponent c.cpu < 2 ^ 256 := (readLimbs c.cpu.mem (exponentInput c.cpu).base).value_lt
  simp only [Nat.div_eq_of_lt fits, referenceValue, pow_zero]

def loopEnd : CPU := runRounds 256 c.loopStart

theorem loop_completed : CompleteRounds 256 c.loopStart c.loopEnd :=
  rounds_effect (c.codeAligned .power) 256 c.loopStart (by decide) (fun _ => c.loop_begin) c.ready_round
    (fun _ => c.entered.index) c.ready_seed

end Invocation

end Crypto.P256.ModPow.RISCV64
