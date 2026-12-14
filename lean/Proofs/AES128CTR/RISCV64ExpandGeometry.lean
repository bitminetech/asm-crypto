import Proofs.AES128CTR.RISCV64ExpandRegions
import Proofs.AES128CTR.RISCV64SubWordGeometry
import Proofs.AES128CTR.RISCV64Literals

namespace Crypto.AES128CTR.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU)
open Crypto.Reference (AES128Key)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice frame_base_end regionSlice regionSlice_valid
  regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.HMACSHA256.ARM64 (writeWords_outside read64_eq_of_cells)
open Crypto.Poly1305.RISCV64 (savedBase)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset read8_of_cell write64_cells_outside)

structure ExpandLayout (base : BitVec 64) (s : CPU) : Prop where
  available : 672 ≤ (s.reg 2#5).toNat
  inputValid : (expandInputRegion s).Valid
  scheduleValid : (expandScheduleRegion s).Valid
  constValid : (constantRegion base).Valid

theorem ExpandRegions.layout {base : BitVec 64} {s : CPU} (r : ExpandRegions base s) : ExpandLayout base s :=
  ⟨r.available, r.inputValid, r.scheduleValid, r.constValid⟩

structure ExpandSeparation (base : BitVec 64) (s : CPU) : Prop where
  stackInput : (expandStackRegion s).Disjoint (expandInputRegion s)
  stackSchedule : (expandStackRegion s).Disjoint (expandScheduleRegion s)
  stackConstants : (expandStackRegion s).Disjoint (constantRegion base)
  scheduleConstants : (expandScheduleRegion s).Disjoint (constantRegion base)

private theorem expand_slice (s : CPU) (offset bytes : Nat) (fit : offset ≤ 672) :
    regionSlice (expandStackRegion s) offset bytes = ⟨s.reg 2#5 - BitVec.ofNat 64 (672 - offset), bytes⟩ :=
  stackRegion_slice _ 672 offset bytes fit

private theorem expand_word_slice (s : CPU) (off len : Nat) :
    regionSlice (expandStackRegion s) (320 + off) len = ⟨expandStack s + BitVec.ofNat 64 off, len⟩ := by
  change (⟨(s.reg 2#5 - 672#64) + BitVec.ofNat 64 (320 + off), len⟩ : Region) = _
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  congr 1
  change (s.reg 2#5 - 672#64) + 320#64 + BitVec.ofNat 64 off = s.reg 2#5 - 352#64 + BitVec.ofNat 64 off
  simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem expand_subword_stack (s : CPU) :
    stackRegion (expandStack s) 320 = regionSlice (expandStackRegion s) 0 320 := by
  rw [expand_slice _ 0 _ (by decide)]
  change (⟨s.reg 2#5 - 352#64 - 320#64, 320⟩ : Region) = ⟨s.reg 2#5 - 672#64, 320⟩
  rw [BitVec.sub_sub]
  rfl

private theorem expand_key_access (base : BitVec 64) (s : CPU) (regions : ExpandLayout base s)
    (apart : ExpandSeparation base s) : ExpandKeyInput s := by
  have stack : (expandStackRegion s).Valid := stackRegion_valid _ _ regions.available
  have across := regions_disjoint_swap apart.stackInput
  refine ⟨?_, ?_⟩
  · intro i
    have away := region_subrange_outside regions.inputValid stack across i.val 560 104 i.isLt (by change _ ≤ 672; decide)
    change 104 ≤ ((expandInputRegion s).base + BitVec.ofNat 64 i.val - (regionSlice (expandStackRegion s) 560 104).base).toNat at away
    rw [expand_slice _ 560 _ (by decide)] at away
    exact away
  · intro j
    have away := region_subrange_outside regions.inputValid stack across (8 + j.val) 320 8
      (by change _ < 16; have := j.isLt; omega) (by change _ ≤ 672; decide)
    change 8 ≤ ((expandInputRegion s).base + BitVec.ofNat 64 (8 + j.val) - (regionSlice (expandStackRegion s) 320 8).base).toNat at away
    rw [expand_slice _ 320 _ (by decide), BitVec.ofNat_add, ← BitVec.add_assoc] at away
    exact away

private theorem expand_outside_slice (s : CPU) (valid : (expandStackRegion s).Valid) (p : BitVec 64)
    (outside : ¬(expandStackRegion s).Contains p) (off len : Nat) (fits : off + len ≤ 672) :
    len ≤ (p - (regionSlice (expandStackRegion s) off len).base).toNat :=
  caller_outside_delta _ (regionSlice_valid _ _ _ valid fits) p
    (fun hit => outside (regionSlice_inside _ _ _ valid fits p hit))

private theorem outside_subword_of_stack (s current : CPU) (sp : current.reg 2#5 = expandStack s)
    (valid : (expandStackRegion s).Valid) (p : BitVec 64) (outside : ¬(expandStackRegion s).Contains p) :
    OutsideSubWord current p := by
  have box := expand_outside_slice s valid p outside 496 64 (by decide)
  rw [show 496 = 320 + 176 by decide, expand_word_slice] at box
  have stack := expand_outside_slice s valid p outside 0 320 (by decide)
  rw [← expand_subword_stack] at stack
  refine ⟨?_, ?_⟩
  · rw [subWordBuffer, sp]; exact box
  · rw [sp]; exact stack

private theorem expand_literal_exterior {base s} (regions : ExpandLayout base s) (apart : ExpandSeparation base s)
    (i : Fin 30) : ¬ (expandStackRegion s).Contains (literalAddress base i) :=
  fun hit => apart.stackConstants _ ⟨hit, caller_region_contains_offset _ regions.constValid i.val i.isLt⟩

private theorem expand_prepared_literals (base : BitVec 64) (s : CPU) (pc : s.pc = expandPC base 0)
    (regions : ExpandLayout base s) (apart : ExpandSeparation base s) (entry : ExpandKeyInput s)
    (loaded : CtrLiteralsLoaded base s.mem) : CtrLiteralsLoaded base (expandPrepare s).mem := by
  apply loaded.transfer
  intro i
  let p := literalAddress base i
  have valid : (expandStackRegion s).Valid := stackRegion_valid _ _ regions.available
  have away := expand_literal_exterior regions apart i
  have saved := expand_outside_slice s valid p away 560 104 (by decide)
  have first := expand_outside_slice s valid p away 320 8 (by decide)
  have second := expand_outside_slice s valid p away 328 8 (by decide)
  rw [expand_slice _ 560 _ (by decide)] at saved
  rw [show 320 = 320 + 0 by decide, expand_word_slice, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at first
  rw [show 328 = 320 + 8 by decide, expand_word_slice] at second
  rw [expand_prepared_memory base s pc entry]
  unfold expandCopiedMemory
  rw [write64_cells_outside _ _ _ _ (show 8 ≤ (p - (expandStack s + 8#64)).toNat from second)]
  rw [write64_cells_outside _ _ _ _ (show 8 ≤ (p - expandStack s).toNat from first)]
  unfold expandSavedMemory
  exact writeWords_outside _ _ _ 13 _ saved

private theorem expand_raw_literal_exterior {base s} (regions : ExpandLayout base s) (apart : ExpandSeparation base s)
    (current : CPU) (sp : current.reg 2#5 = expandStack s) (i : Fin 30) :
    OutsideRawExpansion current (literalAddress base i) := by
  have valid : (expandStackRegion s).Valid := stackRegion_valid _ _ regions.available
  have away := expand_literal_exterior regions apart i
  have raw := expand_outside_slice s valid _ away 320 176 (by decide)
  rw [expand_slice _ 320 _ (by decide)] at raw
  exact ⟨outside_subword_of_stack s current sp valid _ away, by rw [sp]; exact raw⟩

private theorem expand_constants_of_regions (base : BitVec 64) (s : CPU) (pc : s.pc = expandPC base 0)
    (regions : ExpandLayout base s) (apart : ExpandSeparation base s)
    (loaded : CtrLiteralsLoaded base (expandPrepare s).mem) : ExpansionConstants (expandPrepare s) := by
  obtain ⟨_, _, _, table, sp, _, _⟩ := expand_prepare_effect base s pc
  exact expansion_constants_of_image base (expandPrepare s) loaded table
    (fun i => expand_raw_literal_exterior regions apart _ sp ⟨i.val, lt_trans i.isLt (by decide)⟩)

attribute [local irreducible] runDecoded expandPrepare runRawExpansion

set_option maxRecDepth 8192 in
private theorem expand_raw_word_of_regions (base : BitVec 64) (s current : CPU) (n : Fin 40)
    (pc : current.pc = expandPC base 0x36) (index : current.reg 19#5 = BitVec.ofNat 64 (n.val + 4))
    (aligned : base.toNat % 2 = 0) (regions : ExpandLayout base s) (separate : ExpandSeparation base s)
    (sp : current.reg 2#5 = expandStack s) (image : CtrLiteralsLoaded base current.mem)
    (constantOff : n.val % 4 = 0 → ¬(expandStackRegion s).Contains (current.reg 20#5)) :
    ExpandWordAccess current n := by
  have stack : (expandStackRegion s).Valid := stackRegion_valid _ _ regions.available
  refine ⟨?_, fun rotates => outside_subword_of_stack s current sp stack _ (constantOff rotates)⟩
  intro rotates
  let loaded := runDecoded expandLoadPrevious current
  let ready := subWordPrepare loaded
  obtain ⟨read, loadMem, kept, cursor⟩ := expand_load_previous_effect base current n pc index
  have word : loaded.reg 21#5 = (rawWord current (n.val + 3)).zeroExtend 64 := by
    rw [show loaded.reg 21#5 = _ from read, (expand_word_addresses current n index).1]
    rfl
  have loadPC : loaded.pc = expandPC base 0x48 := by rw [show loaded.pc = _ from cursor, if_pos rotates]
  obtain ⟨_, prepareRegs, pos, prepFrame⟩ := subword_prepare_effect base loaded _ word loadPC
  have readySP : ready.reg 2#5 = expandStack s :=
    (prepareRegs 2#5 (by decide) (by decide) (by decide)).trans ((kept 2#5 (by decide) (by decide) (by decide)).trans sp)
  have available : 320 ≤ (expandStack s).toNat := by
    have start : (expandStack s).toNat + 352 = (s.reg 2#5).toNat :=
      frame_base_end _ _ (by have := regions.available; omega)
    have := regions.available
    omega
  have slice : planeRegion (subWordBuffer ready) = regionSlice (expandStackRegion s) 496 64 := by
    rw [subWordBuffer, readySP, show 496 = 320 + 176 by decide, expand_word_slice]
    rfl
  have box : subWordBuffer loaded = subWordBuffer ready :=
    congrArg (· + 176#64) (((kept 2#5 (by decide) (by decide) (by decide)).trans sp).trans readySP.symm)
  have dataLiterals : (planeRegion (subWordBuffer ready)).Disjoint (constantRegion base) := by
    rw [slice]
    exact disjoint_subsets separate.stackConstants
      (regionSlice_inside _ _ _ stack (by change _ ≤ 672; decide)) (fun _ h => h)
  have imageReady : CtrLiteralsLoaded base ready.mem := by
    apply image.transfer
    intro i
    have here := caller_region_contains_offset _ regions.constValid i.val i.isLt
    have off := caller_outside_delta (planeRegion (subWordBuffer ready))
      (by rw [slice]; exact regionSlice_valid _ _ _ stack (by change _ ≤ 672; decide)) _
      (fun h => dataLiterals _ ⟨h, here⟩)
    rw [← box] at off
    exact (prepFrame _ off).trans (congrArg (fun m : Arm64.Memory => m.cells (literalAddress base i)) loadMem)
  exact subword_access_of_regions base ready pos aligned (by rw [readySP]; exact available)
    (by rw [slice]; exact regionSlice_valid _ _ _ stack (by change _ ≤ 672; decide))
    (by rw [readySP, expand_subword_stack, slice]; exact regionSlices_disjoint _ _ _ _ _ stack (by decide) (by change _ ≤ 672; decide))
    regions.constValid
    (by
      rw [readySP, expand_subword_stack]
      exact disjoint_subsets separate.stackConstants
        (regionSlice_inside _ _ _ stack (by change _ ≤ 672; decide)) (fun _ h => h))
    dataLiterals imageReady

set_option maxRecDepth 8192 in
private theorem expand_raw_access (base : BitVec 64) (s : CPU) (key : AES128Key)
    (pc : s.pc = expandPC base 0) (aligned : base.toNat % 2 = 0) (regions : ExpandLayout base s)
    (apart : ExpandSeparation base s) (entry : ExpandKeyInput s) (constants : ExpansionConstants (expandPrepare s))
    (image : CtrLiteralsLoaded base (expandPrepare s).mem)
    (encoded : ∀ i : Fin 16, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 i.val) = key[i].toBitVec) :
    RawExpansionAccess (expandPrepare s) 40 := by
  let opened := expandPrepare s
  obtain ⟨_, _, index, table, sp, _, cursor⟩ := expand_prepare_effect base s pc
  have initial := expand_prepared_words base s key pc entry encoded
  have prefixes (n : Nat) (fits : n ≤ 40) : RawExpansionAccess opened n := by
    induction n with
    | zero => intro i h; omega
    | succ n ih =>
      have previous := ih (by omega)
      intro i through
      by_cases early : i.val < n
      · exact previous i early
      · have current := raw_expansion_effect base opened key n (by omega) cursor aligned index initial constants previous
        have ordinal : i.val = n := by omega
        let now := runRawExpansion opened i.val
        have same : now = runRawExpansion opened n := congrArg (runRawExpansion opened) ordinal
        have here : now.pc = expandPC base 0x36 := by rw [same, current.pc, if_pos (show n < 40 by omega)]
        have nowIndex : now.reg 19#5 = BitVec.ofNat 64 (i.val + 4) := by rw [same, current.cursor, ordinal]
        have onStack : now.reg 2#5 = expandStack s := by rw [same, current.stack]; exact sp
        have constOff (rotates : i.val % 4 = 0) : ¬(expandStackRegion s).Contains (now.reg 20#5) := by
          rw [same, current.roundConstant, table]
          apply fun h => apart.stackConstants _ ⟨h, ?_⟩
          exact caller_region_contains_offset _ regions.constValid ((n + 3) / 4)
            (by change _ < 30; have := i.isLt; omega)
        have literals : CtrLiteralsLoaded base now.mem := image.transfer (fun j => by
          rw [same]
          exact current.exterior _ (expand_raw_literal_exterior regions apart opened sp j))
        exact expand_raw_word_of_regions base s now i here nowIndex aligned regions apart onStack literals constOff
  exact prefixes 40 (by decide)

private theorem expand_schedule_separation (base : BitVec 64) (s ready : CPU)
    (regions : ExpandLayout base s) (apart : ExpandSeparation base s)
    (sp : ready.reg 2#5 = expandStack s) (output : ready.reg 18#5 = s.reg 11#5) : ScheduleDisjoint ready := by
  let stack := expandStackRegion s
  let source := regionSlice stack 320 176
  let scratch := regionSlice stack 304 16
  have valid : stack.Valid := stackRegion_valid _ _ regions.available
  have srcValid : source.Valid := regionSlice_valid _ _ _ valid (by change _ ≤ 672; decide)
  have scratchValid : scratch.Valid := regionSlice_valid _ _ _ valid (by change _ ≤ 672; decide)
  have srcApart : source.Disjoint (expandScheduleRegion s) :=
    disjoint_subsets apart.stackSchedule (regionSlice_inside _ _ _ valid (by change _ ≤ 672; decide)) (fun _ h => h)
  have scratchApart : scratch.Disjoint source :=
    regionSlices_disjoint _ _ _ _ _ valid (by decide) (by change _ ≤ 672; decide)
  have outputApart : (expandScheduleRegion s).Disjoint scratch :=
    disjoint_subsets (regions_disjoint_swap apart.stackSchedule) (fun _ h => h)
      (regionSlice_inside _ _ _ valid (by change _ ≤ 672; decide))
  have sourceBase : source.base = expandStack s :=
    congrArg Region.base (expand_slice _ 320 176 (by decide))
  have scratchBase : scratch.base = expandStack s - 16#64 := by
    dsimp only [scratch, stack]
    rw [expand_slice _ 304 _ (by decide)]
    change s.reg 2#5 - 368#64 = s.reg 2#5 - 352#64 - 16#64
    rw [BitVec.sub_sub]
    rfl
  constructor
  · intro r i j
    let off := 16 * r.val + 8 * (i.val % 2) + j.val
    have fits : off < source.bytes := by
      have := r.isLt
      have := j.isLt
      change 16 * r.val + 8 * (i.val % 2) + j.val < 176
      omega
    have h1 := region_byte_outside srcValid regions.scheduleValid srcApart off fits
    have h2 := region_byte_outside srcValid scratchValid (regions_disjoint_swap scratchApart) off fits
    have address : scheduleSourceAddress ready r i + BitVec.ofNat 64 j.val = source.base + BitVec.ofNat 64 off := by
      unfold scheduleSourceAddress off
      rw [sp, sourceBase, BitVec.add_assoc, ← BitVec.ofNat_add]
    refine ⟨?_, ?_⟩
    · rw [address, output]; exact h1
    · rw [address, sp, ← scratchBase]; exact h2
  · intro r i j
    let off := 64 * r.val + 8 * i.val + j.val
    have fits : off < (expandScheduleRegion s).bytes := by
      have := r.isLt
      have := i.isLt
      have := j.isLt
      change 64 * r.val + 8 * i.val + j.val < 704
      omega
    unfold expandedSlotAddress mixLaneAddress
    rw [output, sp, ← scratchBase, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    simpa only [off, Nat.add_assoc] using region_byte_outside regions.scheduleValid scratchValid outputApart off fits

set_option maxRecDepth 8192 in
private theorem expand_schedule_slot (base : BitVec 64) (s current : CPU) (r : Fin 11)
    (regions : ExpandLayout base s) (apart : ExpandSeparation base s)
    (sp : current.reg 2#5 = expandStack s) (output : current.reg 18#5 = s.reg 11#5)
    (pc : current.pc = expandPC base 0xba) (index : current.reg 19#5 = BitVec.ofNat 64 r.val)
    (loaded : CtrLiteralsLoaded base current.mem) : ScheduleBitsliceAccess current := by
  let ready := enterScheduleSlot current
  obtain ⟨arg, direction, _, _, mem, kept⟩ := schedule_call_effect base current pc
  have stack := (kept 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans sp
  have slot : ready.reg 10#5 = s.reg 11#5 + BitVec.ofNat 64 (64 * r.val) := by
    rw [show ready.reg 10#5 = _ from arg, (schedule_slot_index current r index).1, output]
  have room : 16 ≤ (expandStack s).toNat := by
    have top : (expandStack s).toNat + 352 = (s.reg 2#5).toNat :=
      frame_base_end _ _ (by have := regions.available; omega)
    have := regions.available
    omega
  have stackSlice : stackRegion (expandStack s) 16 = regionSlice (expandStackRegion s) 304 16 := by
    rw [expand_slice _ 304 _ (by decide)]
    change (⟨s.reg 2#5 - 352#64 - 16#64, 16⟩ : Region) = ⟨s.reg 2#5 - 368#64, 16⟩
    rw [BitVec.sub_sub]
    rfl
  have dataSlice : planeRegion (ready.reg 10#5) = regionSlice (expandScheduleRegion s) (64 * r.val) 64 := by
    rw [slot]; rfl
  have fits : 64 * r.val + 64 ≤ (expandScheduleRegion s).bytes := by have := r.isLt; change _ ≤ 704; omega
  have slotValid := regionSlice_valid _ _ _ regions.scheduleValid fits
  have stackInside := regionSlice_inside _ 304 16 (stackRegion_valid _ _ regions.available) (by change _ ≤ 672; decide)
  have literalFits : 14 + 8 ≤ (constantRegion base).bytes := by change _ ≤ 30; decide
  have value : ready.mem.read64 (ready.reg 11#5) = 0#64 := by
    rw [direction, mem]
    refine (read64_eq_of_cells _ (fun j => ?_)).trans (loaded_bitslice_direction base current.mem loaded false)
    have here := bitslice_direction_byte base false regions.constValid j
    have off := caller_outside_delta (regionSlice (expandScheduleRegion s) (64 * r.val) 64) slotValid _
      (fun h => apart.scheduleConstants _ ⟨regionSlice_inside _ _ _ regions.scheduleValid fits _ h, here⟩)
    have pointer := (schedule_slot_index current r index).1
    rw [output] at pointer
    rw [pointer]
    exact writeWords_outside _ _ _ _ _ off
  refine ⟨?_, value⟩
  apply bitslice_separation_of_regions ready
  · rw [stack]; exact room
  · rw [dataSlice]; exact regionSlice_valid _ _ _ regions.scheduleValid fits
  · rw [stack, stackSlice, dataSlice]
    exact disjoint_subsets apart.stackSchedule
      (regionSlice_inside _ _ _ (stackRegion_valid _ _ regions.available) (by change _ ≤ 672; decide))
      (regionSlice_inside _ _ _ regions.scheduleValid fits)
  · rw [direction, ← bitslice_direction_slice]
    exact regionSlice_valid _ _ _ regions.constValid literalFits
  · rw [stack, stackSlice, direction, ← bitslice_direction_slice]
    exact disjoint_subsets apart.stackConstants stackInside (regionSlice_inside _ _ _ regions.constValid literalFits)

attribute [local irreducible] runScheduleRounds

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1300000 in
theorem expand_access_of_regions (base : BitVec 64) (s : CPU) (key : AES128Key)
    (pc : s.pc = expandPC base 0) (aligned : base.toNat % 2 = 0) (regions : ExpandLayout base s)
    (apart : ExpandSeparation base s) (loaded : CtrLiteralsLoaded base s.mem)
    (encoded : ∀ i : Fin 16, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 i.val) = key[i].toBitVec) :
    ExpandLeafAccess s := by
  let opened := expandPrepare s
  let words := executeExpandRaw s
  let ready := expandScheduleStart s
  have entry := expand_key_access base s regions apart
  have initialImage := expand_prepared_literals base s pc regions apart entry loaded
  have constants := expand_constants_of_regions base s pc regions apart initialImage
  have accesses := expand_raw_access base s key pc aligned regions apart entry constants initialImage encoded
  obtain ⟨_, out, index, _, sp, _, cursor⟩ := expand_prepare_effect base s pc
  have raw : RawExpansionProgress base opened words key 40 :=
    raw_expansion_effect base opened key 40 (by decide) cursor aligned index
      (expand_prepared_words base s key pc entry encoded) constants accesses
  have reset : ready = (words.advance 2).put 19#5 0#64 := by
    change (words.advance 2).put 19#5 (words.reg 0#5 + 0#64) = _
    rw [show words.reg 0#5 = 0#64 from rfl]
    rfl
  have readySP : ready.reg 2#5 = expandStack s := by
    rw [reset]
    simpa (config := {decide := true}) only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, if_false] using raw.stack.trans sp
  have output : ready.reg 18#5 = s.reg 11#5 := by
    rw [reset]
    simpa (config := {decide := true}) only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, if_false] using raw.schedule.trans out
  have count : ready.reg 19#5 = 0#64 := by rw [reset, Crypto.RISCV64.reg_put]; rfl
  have readyPC : ready.pc = expandPC base 0xba := by
    rw [reset, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, show words.pc = expandPC base 0xb8 from raw.pc]
    exact expand_pc_plus base 0xb8 2
  have separate := expand_schedule_separation base s ready regions apart readySP output
  have readyImage : CtrLiteralsLoaded base ready.mem := initialImage.transfer (fun j => by
    rw [reset]
    exact raw.exterior _ (expand_raw_literal_exterior regions apart opened sp j))
  have prefixes (n : Nat) :
      ∀ i : Fin 11, i.val < n → ScheduleBitsliceAccess (runScheduleRounds ready i.val) := by
    induction n with
    | zero => intro i fit; omega
    | succ n ih =>
      intro i fit
      by_cases earlier : i.val < n
      · exact ih i earlier
      · have exactIndex : i.val = n := by omega
        let current := runScheduleRounds ready i.val
        have past := schedule_prefix_effect base ready i.val i.isLt.le readyPC aligned count separate
          (fun j h => ih j (by omega))
        have atLoop : current.pc = expandPC base 0xba := by rw [show current.pc = _ from past.pc, if_pos i.isLt]
        have currentImage : CtrLiteralsLoaded base current.mem := readyImage.transfer (fun j => by
          let p := literalAddress base j
          have here := caller_region_contains_offset _ regions.constValid j.val j.isLt
          have away : OutsideSchedule ready p := by
            constructor
            · rw [output]
              exact caller_outside_delta _ regions.scheduleValid p (fun h => apart.scheduleConstants p ⟨h, here⟩)
            · rw [readySP]
              have valid : (expandStackRegion s).Valid := stackRegion_valid _ _ regions.available
              have off := expand_outside_slice s valid p (expand_literal_exterior regions apart j) 304 16 (by decide)
              rw [expand_slice _ 304 _ (by decide)] at off
              simpa only [leafStack, expandStack, Crypto.Poly1305.RISCV64.reservedStack, BitVec.sub_sub] using off
          exact past.outside _ away)
        exact expand_schedule_slot base s current i regions apart (past.stack.trans readySP)
          (past.baseKey.trans output) atLoop past.index currentImage
  refine ⟨⟨entry, constants, accesses, separate, fun i => prefixes 11 i i.isLt⟩, ?_⟩
  intro i j
  have sv : (expandStackRegion s).Valid := stackRegion_valid _ _ regions.available
  let saved := regionSlice (expandStackRegion s) 560 104
  have fit : 8 * i.val + j.val < saved.bytes := by have := i.isLt; have := j.isLt; change _ < 104; omega
  have away := region_byte_outside (regionSlice_valid _ _ _ sv (by change _ ≤ 672; decide)) regions.scheduleValid
    (disjoint_subsets apart.stackSchedule (regionSlice_inside _ _ _ sv (by change _ ≤ 672; decide)) (fun _ h => h))
    (8 * i.val + j.val) fit
  change 704 ≤ (saved.base + BitVec.ofNat 64 (8 * i.val + j.val) - s.reg 11#5).toNat at away
  dsimp only [saved] at away
  rw [expand_slice _ 560 _ (by decide), BitVec.ofNat_add, ← BitVec.add_assoc] at away
  exact away

end Crypto.AES128CTR.RISCV64
