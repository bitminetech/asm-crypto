import Proofs.AES128CTR.X86SubWordGeometry
import Proofs.AES128CTR.X86CalleeRegions

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Region)
open Crypto.Reference (AES128Key)
open Crypto.HMACSHA256 (stackRegion stackRegion_slice regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.HMACSHA256.X86_64 (savedBase store64_outside)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)

structure ExpandLayout (base : Val) (s : Cpu) : Prop where
  stackValid : (expandStackRegion s).Valid
  keyValid : (expandKeyRegion s).Valid
  outputValid : (expandScheduleRegion s).Valid
  literalsValid : (literalRegion base).Valid
  stackKey : (expandStackRegion s).Disjoint (expandKeyRegion s)
  stackOutput : (expandStackRegion s).Disjoint (expandScheduleRegion s)
  stackLiterals : (expandStackRegion s).Disjoint (literalRegion base)
  outputLiterals : (expandScheduleRegion s).Disjoint (literalRegion base)

private theorem expand_up (s : Cpu) (i size : Nat) :
    regionSlice (expandStackRegion s) (360 + i) size = ⟨expandStack s + BitVec.ofNat 64 i, size⟩ := by
  change (⟨expandStack s - 360#64 + BitVec.ofNat 64 (360 + i), size⟩ : Region) = _
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 360 = 360#64 from rfl, BitVec.sub_add_cancel]

private theorem expand_down (s : Cpu) (i size : Nat) (fit : i ≤ 360) :
    regionSlice (expandStackRegion s) i size = ⟨expandStack s - BitVec.ofNat 64 (360 - i), size⟩ := by
  exact stackRegion_slice (expandStack s) 360 i size fit

private theorem expand_saved_slice (s : Cpu) (length : Nat) :
    regionSlice (expandStackRegion s) 608 length = ⟨savedBase s, length⟩ := by
  rw [show 608 = 360 + 248 by decide, expand_up]
  change (⟨s.regs.get .rsp - 48#64 - 248#64 + 248#64, length⟩ : Region) = ⟨s.regs.get .rsp - 48#64, length⟩
  rw [BitVec.sub_add_cancel]

private theorem expand_slice_apart {base : Val} {s : Cpu} (r : ExpandLayout base s) (p : Val)
    (off : ¬(expandStackRegion s).Contains p) (i size : Nat) (fit : i + size ≤ 664) :
    size ≤ (p - (regionSlice (expandStackRegion s) i size).base).toNat :=
  caller_outside_delta _ (regionSlice_valid _ _ _ r.stackValid fit) p
    (fun h => off (regionSlice_inside _ _ _ r.stackValid fit p h))

private theorem expand_key_access {base : Val} {s : Cpu} (r : ExpandLayout base s) : ExpandKeyInput s := by
  constructor
  · intro i
    have here := caller_region_contains_offset _ r.keyValid i.val i.isLt
    have away := expand_slice_apart r _ (fun h => r.stackKey _ ⟨h, here⟩) 608 48 (by decide)
    rw [expand_saved_slice] at away
    exact away
  · intro j
    have here := caller_region_contains_offset _ r.keyValid (8 + j.val) (by change _ < 16; have := j.isLt; omega)
    have away := expand_slice_apart r _ (fun h => r.stackKey _ ⟨h, here⟩) 360 8 (by decide)
    rw [show 360 = 360 + 0 by decide, expand_up, BitVec.add_zero, BitVec.ofNat_add, ← BitVec.add_assoc] at away
    exact away

private theorem expand_literal_preserved {base : Val} {s : Cpu} (r : ExpandLayout base s)
    (live : s.ms = none) (pc : s.rip = expandPC base 0) (loaded : CtrLiteralsLoaded base s.mem) :
    CtrLiteralsLoaded base (expandPrepare s).mem := by
  intro i
  let p := (literalRegion base).base + BitVec.ofNat 64 i.val
  have here : (literalRegion base).Contains p := caller_region_contains_offset _ r.literalsValid _ i.isLt
  have off : ¬(expandStackRegion s).Contains p := fun h => r.stackLiterals p ⟨h, here⟩
  have saved := expand_slice_apart r p off 608 48 (by decide)
  have first := expand_slice_apart r p off 360 8 (by decide)
  have second := expand_slice_apart r p off 368 8 (by decide)
  rw [expand_saved_slice] at saved
  rw [show 360 = 360 + 0 by decide, expand_up, BitVec.add_zero] at first
  rw [show 368 = 360 + 8 by decide, expand_up] at second
  obtain ⟨_, _, _, _, _, memory, _, _⟩ := expand_prepare_effect base s live pc
  rw [memory]
  exact (store64_outside _ _ _ _ second).trans ((store64_outside _ _ _ _ first).trans
    ((encrypt4_pushes_outside s p saved).trans (loaded i)))

private theorem expand_off_subword {base : Val} {s current : Cpu} (r : ExpandLayout base s)
    (sp : current.regs.get .rsp = expandStack s) (p : Val) (off : ¬(expandStackRegion s).Contains p) :
    OutsideSubWord current p := by
  have data := expand_slice_apart r p off 536 64 (by decide)
  have stack := expand_slice_apart r p off 0 360 (by decide)
  rw [show 536 = 360 + 176 by decide, expand_up] at data
  rw [expand_down _ 0 _ (by decide)] at stack
  exact ⟨by rw [subWordBuffer, sp]; exact data, by rw [sp]; exact stack⟩

private theorem expand_off_raw {base : Val} {s current : Cpu} (r : ExpandLayout base s)
    (sp : current.regs.get .rsp = expandStack s) (p : Val) (off : ¬(expandStackRegion s).Contains p) :
    OutsideRawExpansion current p := by
  have raw := expand_slice_apart r p off 360 176 (by decide)
  rw [show 360 = 360 + 0 by decide, expand_up, BitVec.add_zero] at raw
  exact ⟨expand_off_subword r sp p off, by rw [sp]; exact raw⟩

private theorem expand_subword_layout {base : Val} {s current : Cpu} (r : ExpandLayout base s)
    (sp : current.regs.get .rsp = expandStack s) : SubWordLayout base current := by
  have frame : subwordStackRegion current = regionSlice (expandStackRegion s) 0 360 := by
    unfold subwordStackRegion stackRegion
    rw [sp, expand_down _ 0 _ (by decide)]
  have data : subwordDataRegion current = regionSlice (expandStackRegion s) 536 64 := by
    unfold subwordDataRegion subWordBuffer planeRegion
    rw [sp, show 536 = 360 + 176 by decide, expand_up]
  refine ⟨?_, ?_, r.literalsValid, ?_, ?_, ?_⟩
  · rw [frame]; exact regionSlice_valid _ _ _ r.stackValid (by change _ ≤ 664; decide)
  · rw [data]; exact regionSlice_valid _ _ _ r.stackValid (by change _ ≤ 664; decide)
  · rw [frame, data]; exact regionSlices_disjoint _ _ _ _ _ r.stackValid (by decide) (by change _ ≤ 664; decide)
  · rw [frame]; exact disjoint_subsets r.stackLiterals
      (regionSlice_inside _ _ _ r.stackValid (by change _ ≤ 664; decide)) (fun _ h => h)
  · rw [data]; exact disjoint_subsets r.stackLiterals
      (regionSlice_inside _ _ _ r.stackValid (by change _ ≤ 664; decide)) (fun _ h => h)

set_option maxRecDepth 8192 in
private theorem expand_word_access_of_regions (base : Val) (s current : Cpu) (n : Fin 40)
    (r : ExpandLayout base s) (image : canonicalSpan base (literalsOffset + literals.size))
    (live : current.ms = none) (pc : current.rip = expandPC base 0x34)
    (index : current.regs.get .r12 = BitVec.ofNat 64 (n.val + 4)) (sp : current.regs.get .rsp = expandStack s)
    (constOff : rotateExpansionWord n → ¬(expandStackRegion s).Contains (current.regs.get .r13))
    (loaded : CtrLiteralsLoaded base current.mem) : ExpandWordAccess base current n := by
  have skip : canonical (expandPC base 0xfa) = true := image _ (by decide)
  refine ⟨skip, image _ (by decide), ?_, fun h => expand_off_subword r sp _ (constOff h)⟩
  intro rotates
  let read := expandReadAndTest current
  let ready := rotateSubWordEntry read
  obtain ⟨_, regs, mem, running, cursor⟩ := expand_read_and_test_effect base current n live pc index skip
  have addr : read.rip = expandPC base 0x46 := by rw [show read.rip = _ from cursor, if_pos (show n.val % 4 = 0 from rotates)]
  obtain ⟨_, kept, readyLive, readyPC, frame⟩ := rotate_subword_entry_effect read running
  have readSP : read.regs.get .rsp = expandStack s := (regs _ (by decide)).trans sp
  have placed : ready.regs.get .rsp = expandStack s := (kept _ (by decide)).trans readSP
  have atCall : ready.rip = expandPC base 0xb2 := by
    rw [show ready.rip = _ from readyPC, addr, expandPC, expandPC, BitVec.add_assoc]
    rfl
  have literals : CtrLiteralsLoaded base ready.mem := by
    intro i
    let p := (literalRegion base).base + BitVec.ofNat 64 i.val
    have here : (literalRegion base).Contains p := caller_region_contains_offset _ r.literalsValid _ i.isLt
    exact (frame p (expand_off_subword r readSP p (fun h => r.stackLiterals p ⟨h, here⟩)).buffer).trans
      ((congrArg (fun m : Mem => m.read p) mem).trans (loaded i))
  exact subword_access_of_regions base ready (expand_subword_layout r placed) readyLive atCall image literals

set_option maxRecDepth 8192 in
private theorem constant_member {base : Val} {s : Cpu} (r : ExpandLayout base s) (i : Nat) (fit : i < 10) :
    (literalRegion base).Contains (base + BitVec.ofNat 64 roundConstantOffset + BitVec.ofNat 64 i) := by
  rw [round_constant_offset, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc (base + BitVec.ofNat 64 literalsOffset),
    ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ r.literalsValid (136 + i) (by change _ < 168; omega)

attribute [local irreducible] expandPrepare runRawExpansion

set_option maxRecDepth 8192 in
private theorem expand_raw_access_of_regions (base : Val) (s start : Cpu) (key : AES128Key) (r : ExpandLayout base s)
    (cursor : start.rip = expandPC base 0x34) (live : start.ms = none) (initialIndex : start.regs.get .r12 = 4#64)
    (table : start.regs.get .r13 = base + BitVec.ofNat 64 roundConstantOffset)
    (stack : start.regs.get .rsp = expandStack s)
    (initial : ∀ i : Fin 44, i.val < 4 → rawWord start i.val = (initialWords key).getD i.val 0)
    (image : canonicalSpan base (literalsOffset + literals.size)) (loaded : CtrLiteralsLoaded base start.mem) :
    ExpansionConstants start ∧ RawExpansionAccess base start 40 := by
  have literalOutside (i : Fin literals.size) :
      OutsideRawExpansion start ((literalRegion base).base + BitVec.ofNat 64 i.val) := by
    have here := caller_region_contains_offset _ r.literalsValid i.val i.isLt
    exact expand_off_raw r stack _ (fun h => r.stackLiterals _ ⟨h, here⟩)
  have constants := expansion_constants_of_image base start loaded table
    (fun i => expand_off_raw r stack _ (fun h => r.stackLiterals _ ⟨h, constant_member r i.val i.isLt⟩))
  refine ⟨constants, ?_⟩
  have prefixes (n : Nat) (bound : n ≤ 40) : RawExpansionAccess base start n := by
    induction n with
    | zero => intro i fit; omega
    | succ n ih =>
      have previous := ih (by omega)
      intro i fit
      by_cases old : i.val < n
      · exact previous i old
      · let now := runRawExpansion start i.val
        have checked := raw_expansion_effect base start key i.val i.isLt.le cursor live initialIndex initial constants
          (fun j h => previous j (by omega))
        have atWord : now.rip = expandPC base 0x34 := by rw [show now.rip = _ from checked.pc, if_pos i.isLt]
        have rcon (rotates : rotateExpansionWord i) : ¬(expandStackRegion s).Contains (now.regs.get .r13) := by
          rw [show now.regs.get .r13 = _ from checked.roundConstant, table]
          have exactMode : i.val % 4 = 0 := rotates
          exact fun h => r.stackLiterals _ ⟨h, constant_member r ((i.val + 3) / 4) (by have := i.isLt; omega)⟩
        have literals : CtrLiteralsLoaded base now.mem := fun j =>
          (checked.exterior _ (literalOutside j)).trans (loaded j)
        exact expand_word_access_of_regions base s now i r image checked.running atWord checked.cursor
          (checked.stack.trans stack) rcon literals
  exact prefixes 40 (by decide)

private theorem schedule_stack_slice (s : Cpu) :
    regionSlice (expandStackRegion s) 320 40 = stackRegion (expandStack s) 40 :=
  expand_down _ 320 _ (by decide)

private theorem schedule_source_slice (s : Cpu) :
    regionSlice (expandStackRegion s) 360 176 = ⟨expandStack s, 176⟩ := by
  rw [show 360 = 360 + 0 by decide, expand_up, BitVec.add_zero]

private theorem expand_schedule_layout {base : Val} {s ready : Cpu} (r : ExpandLayout base s)
    (sp : ready.regs.get .rsp = expandStack s) (output : ready.regs.get .rbp = s.regs.get .rsi) :
    ScheduleDisjoint ready := by
  let scratch := regionSlice (expandStackRegion s) 320 40
  let raw := regionSlice (expandStackRegion s) 360 176
  have temp : scratch.Valid := regionSlice_valid _ _ _ r.stackValid (by change _ ≤ 664; decide)
  have source : raw.Valid := regionSlice_valid _ _ _ r.stackValid (by change _ ≤ 664; decide)
  have rawBase : raw.base = expandStack s := congrArg Region.base (schedule_source_slice s)
  have stackBase : scratch.base = expandStack s - 40#64 := congrArg Region.base (schedule_stack_slice s)
  have rawIn := regionSlice_inside _ 360 176 r.stackValid (by change _ ≤ 664; decide)
  have tempIn := regionSlice_inside _ 320 40 r.stackValid (by change _ ≤ 664; decide)
  have across : scratch.Disjoint raw := regionSlices_disjoint _ _ _ _ _ r.stackValid (by decide) (by change _ ≤ 664; decide)
  constructor
  · intro j i k
    let off := 16 * j.val + 8 * (i.val % 2) + k.val
    have fit : off < raw.bytes := by have := j.isLt; have := k.isLt; change _ < 176; dsimp [off]; omega
    have eq : scheduleSourceAddress ready j i + BitVec.ofNat 64 k.val = raw.base + BitVec.ofNat 64 off := by
      unfold scheduleSourceAddress off
      rw [sp, rawBase, BitVec.add_assoc, ← BitVec.ofNat_add]
    refine ⟨?_, ?_⟩
    · rw [eq, output]
      exact region_byte_outside source r.outputValid (disjoint_subsets r.stackOutput rawIn (fun _ h => h)) off fit
    · rw [eq, sp, ← stackBase]
      exact region_byte_outside source temp (regions_disjoint_swap across) off fit
  · intro j i k
    let off := 64 * j.val + 8 * i.val + k.val
    have fit : off < (expandScheduleRegion s).bytes := by
      have := j.isLt; have := i.isLt; have := k.isLt
      change _ < 704
      dsimp [off]
      omega
    unfold scheduleAddress laneAddress
    rw [output, sp, ← stackBase, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    simpa only [off, Nat.add_assoc] using region_byte_outside r.outputValid temp
      (disjoint_subsets (regions_disjoint_swap r.stackOutput) (fun _ h => h) tempIn) off fit


set_option maxRecDepth 8192 in
private theorem schedule_slot_access (base : Val) (s current : Cpu) (i : Fin 11) (r : ExpandLayout base s)
    (sp : current.regs.get .rsp = expandStack s) (out : current.regs.get .rbp = s.regs.get .rsi)
    (pc : current.rip = expandPC base 0x113) (live : current.ms = none)
    (count : current.regs.get .r12 = BitVec.ofNat 64 i.val)
    (image : canonicalSpan base (literalsOffset + literals.size)) (loaded : CtrLiteralsLoaded base current.mem) :
    ScheduleRoundAccess base current := by
  let staged := scheduleStaged current
  let ready := enterScheduleSlot current
  let slot := regionSlice (expandScheduleRegion s) (64 * i.val) 64
  let stack := regionSlice (expandStackRegion s) 320 40
  let link := regionSlice (expandStackRegion s) 352 8
  have bitTarget : canonical (encryptBitslicePC base) = true := image _ (by decide)
  obtain ⟨call, data, direction, _⟩ := schedule_call_effect base current live pc bitTarget
  obtain ⟨stores, _, kept, _, _⟩ := stage_schedule_round_effect current live
  have stageSP : staged.regs.get .rsp = expandStack s :=
    (kept _ (by decide) (by decide) (by decide) (by decide)).trans sp
  have readySP : ready.regs.get .rsp = expandStack s - 8#64 := by rw [call.stack, encryptCallStack, stageSP]
  have shape : bitsliceFrameRegion ready = stack := by
    unfold bitsliceFrameRegion leafStack stack
    rw [readySP, expand_down _ 320 _ (by decide), BitVec.sub_sub]
    rfl
  have destination : planeRegion (ready.regs.get .rdi) = slot := by
    rw [data, scheduleSlot, count, (schedule_shift i).1, out]
    rfl
  have slotFits : 64 * i.val + 64 ≤ (expandScheduleRegion s).bytes := by have := i.isLt; change _ ≤ 704; omega
  have valid : slot.Valid := regionSlice_valid _ _ _ r.outputValid slotFits
  have validStack : stack.Valid := regionSlice_valid _ _ _ r.stackValid (by change _ ≤ 664; decide)
  have validLink : link.Valid := regionSlice_valid _ _ _ r.stackValid (by change _ ≤ 664; decide)
  have inside := regionSlice_inside _ _ _ r.outputValid slotFits
  have stackInside := regionSlice_inside _ 320 40 r.stackValid (by change _ ≤ 664; decide)
  have linkInside := regionSlice_inside _ 352 8 r.stackValid (by change _ ≤ 664; decide)
  have linkBase : link.base = encryptCallStack staged := by
    rw [encryptCallStack, stageSP]
    exact congrArg Region.base (expand_down s 352 8 (by decide))
  have slotBase : slot.base = scheduleSlot current := by
    unfold scheduleSlot
    rw [count, (schedule_shift i).1, out]
    rfl
  have literals : CtrLiteralsLoaded base ready.mem := by
    intro j
    let p := (literalRegion base).base + BitVec.ofNat 64 j.val
    have here : (literalRegion base).Contains p := caller_region_contains_offset _ r.literalsValid _ j.isLt
    have off := caller_outside_delta link validLink p (fun h => r.stackLiterals p ⟨linkInside p h, here⟩)
    have noSlot := caller_outside_delta slot valid p (fun h => r.outputLiterals p ⟨inside p h, here⟩)
    rw [linkBase] at off
    rw [slotBase] at noSlot
    exact (call.outside p off).trans (by
      rw [show staged.mem = _ from stores, lane_stores_outside _ _ _ _ p noSlot]
      exact loaded j)
  have apart : (bitsliceFrameRegion ready).Disjoint (planeRegion (ready.regs.get .rdi)) := by
    rw [shape, destination]
    exact disjoint_subsets r.stackOutput stackInside inside
  have outside : (bitsliceFrameRegion ready).Disjoint (literalRegion base) := by
    rw [shape]
    exact disjoint_subsets r.stackLiterals stackInside (fun _ h => h)
  have slice := bitslice_direction_slice base false
  have modeValid : (⟨ready.regs.get .rsi, 8⟩ : Region).Valid := by
    rw [direction, ← slice]
    exact regionSlice_valid _ _ _ r.literalsValid (by change 152 + 8 ≤ 168; decide)
  have modeInside : ∀ p, (⟨ready.regs.get .rsi, 8⟩ : Region).Contains p → (literalRegion base).Contains p := by
    rw [direction, ← slice]
    exact regionSlice_inside _ _ _ r.literalsValid (by change 152 + 8 ≤ 168; decide)
  have transpose := bitslice_separation_of_regions base ready call.pc (by rw [shape]; exact validStack)
    (by rw [destination]; exact valid) r.literalsValid apart outside modeValid
    (disjoint_subsets outside (fun _ h => h) modeInside)
  refine ⟨⟨bitslice_branches_of_image image, loaded_bitslice_literals base ready.mem literals, transpose,
    direction, by rw [direction]; exact loaded_bitslice_direction base ready.mem literals false⟩,
    bitTarget, image _ (by decide), image _ (by decide), ?_⟩
  intro j k
  have member : slot.Contains (laneAddress (scheduleSlot current) j + BitVec.ofNat 64 k.val) := by
    rw [← slotBase]
    exact plane_region_byte _ valid j k
  rw [← linkBase]
  exact caller_outside_delta link validLink _ (fun h => r.stackOutput _ ⟨linkInside _ h, inside _ member⟩)

attribute [local irreducible] runScheduleRounds

set_option maxRecDepth 8192 in
private theorem schedule_access_of_regions (base : Val) (s start : Cpu) (r : ExpandLayout base s)
    (sp : start.regs.get .rsp = expandStack s) (out : start.regs.get .rbp = s.regs.get .rsi)
    (pc : start.rip = expandPC base 0x113) (live : start.ms = none) (count : start.regs.get .r12 = 0#64)
    (image : canonicalSpan base (literalsOffset + literals.size)) (loaded : CtrLiteralsLoaded base start.mem) :
    ScheduleDisjoint start ∧ ∀ i : Fin 11, ScheduleRoundAccess base (runScheduleRounds start i.val) := by
  have layout := expand_schedule_layout r sp out
  have separate (i : Fin literals.size) :
      OutsideSchedule start ((literalRegion base).base + BitVec.ofNat 64 i.val) := by
    have here := caller_region_contains_offset _ r.literalsValid i.val i.isLt
    have off := expand_slice_apart r _ (fun h => r.stackLiterals _ ⟨h, here⟩) 320 40 (by decide)
    rw [schedule_stack_slice] at off
    exact ⟨by rw [out]; exact caller_outside_delta _ r.outputValid _ (fun h => r.outputLiterals _ ⟨h, here⟩),
      by rw [sp]; exact off⟩
  have prefixes (n : Nat) : ∀ i : Fin 11, i.val < n → ScheduleRoundAccess base (runScheduleRounds start i.val) := by
    induction n with
    | zero => intro i h; omega
    | succ n ih =>
      intro i fit
      by_cases old : i.val < n
      · exact ih i old
      · let current := runScheduleRounds start i.val
        have progress := schedule_prefix_effect base start i.val i.isLt.le pc live count layout (fun j h => ih j (by omega))
        have cursor : current.rip = expandPC base 0x113 := by rw [show current.rip = _ from progress.pc, if_pos i.isLt]
        exact schedule_slot_access base s current i r (progress.stack.trans sp) (progress.baseKey.trans out)
          cursor progress.live progress.index image (fun j => (progress.outside _ (separate j)).trans (loaded j))
  exact ⟨layout, fun i => prefixes 11 i i.isLt⟩

set_option maxRecDepth 8192 in
private theorem expand_schedule_access_after_raw (base : Val) (s start raw : Cpu) (key : AES128Key) (r : ExpandLayout base s)
    (image : canonicalSpan base (literalsOffset + literals.size))
    (stack : start.regs.get .rsp = expandStack s) (schedule : start.regs.get .rbp = s.regs.get .rsi)
    (startLit : CtrLiteralsLoaded base start.mem) (rawEffect : RawExpansionProgress base start raw key 40) :
    let ready := step scheduleIndexReset raw
    ScheduleDisjoint ready ∧ ∀ i : Fin 11, ScheduleRoundAccess base (runScheduleRounds ready i.val) := by
  let ready := step scheduleIndexReset raw
  obtain ⟨reg, mem, next, active⟩ := schedule_reset_effect raw rawEffect.running
  have reset (g : GPR) (away : g ≠ .r12) : ready.regs.get g = raw.regs.get g := by
    rw [show ready.regs = _ from reg, Regs.get_set_ne _ _ _ _ away.symm]
  have count : ready.regs.get .r12 = 0#64 := by rw [show ready.regs = _ from reg, Regs.get_set_same]
  have readyPC : ready.rip = expandPC base 0x113 := by
    rw [show ready.rip = _ from next, show raw.rip = expandPC base 0x110 from rawEffect.pc, expandPC, expandPC, BitVec.add_assoc]
    rfl
  have readyLit : CtrLiteralsLoaded base ready.mem := by
    intro i
    have here := caller_region_contains_offset _ r.literalsValid i.val i.isLt
    have off := expand_off_raw r stack _ (fun h => r.stackLiterals _ ⟨h, here⟩)
    rw [show ready.mem = _ from mem, rawEffect.exterior _ off]
    exact startLit i
  exact schedule_access_of_regions base s ready r
    ((reset .rsp (by decide)).trans (rawEffect.stack.trans stack))
    ((reset .rbp (by decide)).trans (rawEffect.schedule.trans schedule)) readyPC active count image readyLit

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1300000 in
theorem expand_access_of_regions (base : Val) (s : Cpu) (key : AES128Key) (r : ExpandLayout base s)
    (live : s.ms = none) (pc : s.rip = expandPC base 0)
    (image : canonicalSpan base (literalsOffset + literals.size)) (loaded : CtrLiteralsLoaded base s.mem)
    (encoded : ∀ i : Fin 16, s.mem.read (s.regs.get .rdi + BitVec.ofNat 64 i.val) = key[i].toBitVec) :
    ExpandLeafAccess base s := by
  let start := expandPrepare s
  let raw := runRawExpansion start 40
  have keyInput := expand_key_access r
  obtain ⟨_, schedule, index, table, stack, _, startPC, running⟩ := expand_prepare_effect base s live pc
  have startLit := expand_literal_preserved r live pc loaded
  have initial := expand_prepared_words base s key live pc keyInput encoded
  obtain ⟨constants, access⟩ := expand_raw_access_of_regions base s start key r startPC running index table stack initial image startLit
  have rawEffect : RawExpansionProgress base start raw key 40 :=
    raw_expansion_effect base start key 40 (by decide) startPC running index initial constants access
  obtain ⟨packing, rounds⟩ := expand_schedule_access_after_raw base s start raw key r image stack schedule startLit rawEffect
  refine ⟨⟨keyInput, constants, access, rounds, packing⟩, ?_⟩
  intro i j
  let saved := regionSlice (expandStackRegion s) 608 56
  have valid : saved.Valid := regionSlice_valid _ _ _ r.stackValid (by change _ ≤ 664; decide)
  have inside := regionSlice_inside _ 608 56 r.stackValid (by change _ ≤ 664; decide)
  have off := region_byte_outside valid r.outputValid (disjoint_subsets r.stackOutput inside (fun _ h => h))
    (8 * i.val + j.val) (by change _ < 56; have := i.isLt; have := j.isLt; omega)
  change 704 ≤ ((regionSlice (expandStackRegion s) 608 56).base + BitVec.ofNat 64 (8 * i.val + j.val) - s.regs.get .rsi).toNat at off
  rw [expand_saved_slice, BitVec.ofNat_add, ← BitVec.add_assoc] at off
  exact off

end Crypto.AES128CTR.X86_64
