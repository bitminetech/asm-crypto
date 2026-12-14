import Proofs.AES128CTR.ARM64ExpandReplay
import Proofs.AES128CTR.ARM64EncryptRegions

namespace Crypto.AES128CTR.ARM64

open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets
  stackRegion stackRegion_valid stackRegion_slice stackRegion_aligned frame_base_end)
open Crypto.ARM64.Imported (InstructionObservation runDecoded caller_region_read caller_region_write
  caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameMem writeWords_outside)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.Poly1305.ARM64 (enter_caller)
open Crypto.ChaCha20 (atByte)
open Crypto.Reference (AES128Key)

def expandWorkRegion (s : Arm64.State) : Region := ⟨sboxStack s, 528⟩

structure ExpandWorkSpace (s : Arm64.State) : Prop where
  available : 288 ≤ s.sp.toNat
  aligned : s.sp.toNat % 16 = 0
  valid : (expandWorkRegion s).Valid
  read : ∀ p, (expandWorkRegion s).Contains p → s.mem.canRead p 1 = true
  write : ∀ p, (expandWorkRegion s).Contains p → s.mem.canWrite p 1 = true

private theorem expand_workspace_advance {base : BitVec 64} {s out : Arm64.State} {events : List InstructionObservation}
    (r : ExpandWorkSpace s) (run : CtrNativeRun base s events out) (sp : out.sp = s.sp) : ExpandWorkSpace out := by
  have same : expandWorkRegion out = expandWorkRegion s := by unfold expandWorkRegion sboxStack; rw [sp]
  refine ⟨sp ▸ r.available, sp ▸ r.aligned, ?_, ?_, ?_⟩
  · rw [same]; exact r.valid
  · rw [same]; exact fun p h => run.keeps_read p 1 (r.read p h)
  · rw [same]; exact fun p h => (run.keeps_write p 1).trans (r.write p h)

private theorem expand_work_byte_offset (s : Arm64.State) (n : Nat) :
    (expandWorkRegion s).base + BitVec.ofNat 64 (288 + n) = s.sp + BitVec.ofNat 64 n := by
  simp only [expandWorkRegion, sboxStack, BitVec.ofNat_add, ← BitVec.add_assoc,
    BitVec.sub_add_cancel]

private theorem expand_work_read (s : Arm64.State) (r : ExpandWorkSpace s) (offset width : Nat) (fits : offset + width ≤ 240) :
    s.mem.canRead (s.sp + BitVec.ofNat 64 offset) width = true := by
  rw [← expand_work_byte_offset s offset]
  exact caller_region_read _ _ r.valid r.read (288 + offset) width (by change _ ≤ 528; omega)

private theorem expand_work_write (s : Arm64.State) (r : ExpandWorkSpace s) (offset width : Nat) (fits : offset + width ≤ 240) :
    s.mem.canWrite (s.sp + BitVec.ofNat 64 offset) width = true := by
  rw [← expand_work_byte_offset s offset]
  exact caller_region_write _ _ r.valid r.write (288 + offset) width (by change _ ≤ 528; omega)

private theorem subword_buffer_read (s : Arm64.State) (r : ExpandWorkSpace s) (i : Fin 8) :
    s.mem.canRead (subWordBuffer s + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  unfold subWordBuffer
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact expand_work_read s r (176 + 8 * i.val) 8 (by have := i.isLt; omega)

private theorem subword_buffer_write (s : Arm64.State) (r : ExpandWorkSpace s) (i : Fin 8) :
    s.mem.canWrite (subWordBuffer s + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  unfold subWordBuffer
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact expand_work_write s r (176 + 8 * i.val) 8 (by have := i.isLt; omega)

private theorem subword_transpose_access_of_workspace (base : BitVec 64) (s : Arm64.State)
    (inverse : Bool) (r : ExpandWorkSpace s)
    (arrival : (subwordTransposeEntry s inverse).pc = CtrRoutine.bitslice.address base)
    (literals : CtrLiteralsLoaded base s.mem) :
    SubWordBitsliceAccess s (subWordTransposeMode inverse) (subWordTransposeDisp inverse) := by
  let called := subwordTransposeEntry s inverse
  obtain ⟨buffer, direction, memory, _, _, _, _⟩ := subword_bitslice_entry s (subWordTransposeMode inverse) (subWordTransposeDisp inverse)
  have constants : CtrLiteralsLoaded base called.mem := by unfold called subwordTransposeEntry; rw [memory]; exact literals
  have calledPC : called.pc = s.pc + 8#64 + subWordTransposeDisp inverse := by
    unfold called subwordTransposeEntry subWordBitsliceEntry
    rw [Crypto.Poly1305.ARM64.run_append, call_step]
    exact congrArg (· + subWordTransposeDisp inverse)
      (subword_arguments_effect s (subWordTransposeMode inverse)).2.2.2.2.2.1
  have placed : called.readReg64 .x1 = directionLiteralAddress base inverse := by
    change called.readReg64 .x1 = _ at direction
    rw [direction]
    change called.pc = CtrRoutine.bitslice.address base at arrival
    calc
      s.pc + 4#64 + subWordDirectionDisplacement (subWordTransposeMode inverse) =
          called.pc + (if inverse then 0xbe8#64 else 0xbe0#64) := by
        rw [calledPC, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
        cases inverse <;> rfl
      _ = directionLiteralAddress base inverse := by
        rw [arrival]
        cases inverse <;> simp only [CtrRoutine.address, directionLiteralAddress, literalAddress, BitVec.add_assoc] <;>
          exact congrArg (base + ·) (by decide +kernel)
  have access := loaded_bitslice_direction base called.mem constants inverse
  rw [← placed] at access
  have word : called.mem.read64 (called.readReg64 .x1) = (subWordTransposeMode inverse).zeroExtend 64 := by
    cases inverse <;> exact access.2
  refine ⟨⟨loaded_bitslice_reads base called constants arrival ?_ access.1, word⟩, subword_buffer_write s r⟩
  intro i
  unfold called subwordTransposeEntry
  rw [memory, buffer]
  exact subword_buffer_read s r i

private theorem subword_sbox_regions_of_workspace (s : Arm64.State) (r : ExpandWorkSpace s) : SboxRegions (subWordSboxEntry s) := by
  let called := subWordSboxEntry s
  obtain ⟨data, mem, sp, _, _, _⟩ := subword_sbox_entry_effect s
  have stack : sboxStackRegion called = regionSlice (expandWorkRegion s) 0 288 := by
    unfold sboxStackRegion stackRegion regionSlice expandWorkRegion sboxStack
    rw [sp, BitVec.add_zero]
  have scratch := stackRegion_valid (subWordSboxEntry s).sp 288 (sp ▸ r.available)
  have window : sboxDataRegion called = regionSlice (expandWorkRegion s) 464 64 := by
    unfold sboxDataRegion regionSlice
    rw [data]
    change (⟨s.sp + 176#64, 64⟩ : Region) = ⟨(expandWorkRegion s).base + BitVec.ofNat 64 (288 + 176), 64⟩
    rw [expand_work_byte_offset]
  have inStack (p : BitVec 64) (h : (sboxStackRegion called).Contains p) : (expandWorkRegion s).Contains p := by
    rw [stack] at h
    exact regionSlice_inside _ 0 288 r.valid (by change _ ≤ 528; decide) p h
  have inData (p : BitVec 64) (h : (sboxDataRegion called).Contains p) : (expandWorkRegion s).Contains p := by
    rw [window] at h
    exact regionSlice_inside _ 464 64 r.valid (by change _ ≤ 528; decide) p h
  refine ⟨sp ▸ r.available, sp ▸ r.aligned, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [window]; exact regionSlice_valid _ _ _ r.valid (by change _ ≤ 528; decide)
  · rw [stack, window]; exact regionSlices_disjoint _ 0 288 464 64 r.valid (by decide) (by change _ ≤ 528; decide)
  · rw [mem]; exact fun p h => r.read p (inStack p h)
  · rw [mem]; exact fun p h => r.write p (inStack p h)
  · rw [mem]; exact fun p h => r.read p (inData p h)
  · rw [mem]; exact fun p h => r.write p (inData p h)

set_option maxRecDepth 8192 in
theorem subword_access_of_workspace (base : BitVec 64) (s : Arm64.State) (workspace : ExpandWorkSpace s)
    (pc : s.pc = CtrRoutine.expand.address base + 0x60#64) (live : s.status = .Running)
    (code : CtrCodeLoaded base s.mem) (literals : CtrLiteralsLoaded base s.mem) : SubWordAccess s := by
  let first := subWordForward s
  let middle := subWordMiddle s
  obtain ⟨_, atForward⟩ := subword_transpose_call base s false pc live code
  have forward := subword_transpose_access_of_workspace base s false workspace atForward literals
  have ready := subword_bitslice_observed base s false forward pc live code
  obtain ⟨_, sp, _, addr, _⟩ := subword_bitslice_effect s 0#16 0x248#64 forward
  have firstPC : first.pc = CtrRoutine.expand.address base + 0x6c#64 := by
    change (subWordBitslice s 0#16 0x248#64).pc = _
    rw [addr, pc, BitVec.add_assoc]; rfl
  have firstWork := expand_workspace_advance workspace ready sp
  have sub := sbox_access_of_regions (subWordSboxEntry first) (subword_sbox_regions_of_workspace first firstWork)
  have more := subword_sbox_observed base first sub firstPC ready.done_running (ready.keeps_code code)
  obtain ⟨_, stack, _, cursor, _⟩ := subword_sbox_effect first sub
  have middlePC : middle.pc = CtrRoutine.expand.address base + 0x74#64 := by
    change (subWordSubstitute first).pc = _
    rw [cursor, firstPC, BitVec.add_assoc]; rfl
  have middleWork := expand_workspace_advance firstWork more stack
  have path := ready.append more
  obtain ⟨_, atInverse⟩ := subword_transpose_call base middle true middlePC path.done_running (path.keeps_code code)
  exact ⟨forward, sub, subword_transpose_access_of_workspace base middle true middleWork atInverse (path.keeps_literals literals)⟩

private theorem raw_previous_of_workspace (s : Arm64.State) (r : ExpandWorkSpace s) (i : Fin 44) (ahead : 4 ≤ i.val)
    (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val) : s.mem.canRead (expansionWordAddress s - 4#64) 4 = true := by
  rw [raw_address s i.val index, show 4#64 = BitVec.ofNat 64 (4 * 1) from rfl, raw_earlier s i.val 1 (by omega)]
  exact expand_work_read s r (4 * (i.val - 1)) 4 (by have := i.isLt; omega)

private theorem raw_older_of_workspace (s : Arm64.State) (r : ExpandWorkSpace s) (i : Fin 44) (ahead : 4 ≤ i.val)
    (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val) : s.mem.canRead (expansionWordAddress s - 16#64) 4 = true := by
  rw [raw_address s i.val index, show 16#64 = BitVec.ofNat 64 (4 * 4) from rfl, raw_earlier s i.val 4 ahead]
  exact expand_work_read s r (4 * (i.val - 4)) 4 (by have := i.isLt; omega)

private theorem raw_store_of_workspace (s : Arm64.State) (r : ExpandWorkSpace s) (i : Fin 44)
    (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val) : s.mem.canWrite (expansionWordAddress s) 4 = true := by
  rw [raw_address s i.val index]
  exact expand_work_write s r (4 * i.val) 4 (by have := i.isLt; omega)

private theorem rotate_access_of_workspace (s : Arm64.State) (r : ExpandWorkSpace s) : RotateWordAccess s :=
  ⟨beq_iff_eq.mpr (alignment_mask r.aligned), subword_buffer_write s r, expand_work_write s r 176 4 (by decide)⟩

set_option maxRecDepth 8192 in
private theorem rotating_word_access_of_workspace (base : BitVec 64) (s : Arm64.State) (r : ExpandWorkSpace s)
    (i : Fin 44) (ahead : 4 ≤ i.val) (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val) (rotate : i.val % 4 = 0)
    (constant : s.readReg64 .x22 = literalAddress base + BitVec.ofNat 64 (72 + (i.val / 4 - 1)))
    (pc : s.pc = CtrRoutine.expand.address base + 0x38#64) (live : s.status = .Running)
    (code : CtrCodeLoaded base s.mem) (literals : CtrLiteralsLoaded base s.mem) : RotatingExpansionAccess s i := by
  let selected := readExpansionWord s
  let entered := rotateSubWordEntry selected
  let rotated := rotateSubWord selected
  let injected := injectExpansionConstant s
  have previous := raw_previous_of_workspace s r i ahead index
  obtain ⟨choose, _, atChoice⟩ := raw_select_replay base s i pc live code index previous
  have start : selected.pc = CtrRoutine.expand.address base + 0x48#64 := by simpa only [if_pos rotate] using atChoice
  obtain ⟨_, _, ptr, _, _, selectedStack, _, _⟩ := read_expansion_word_effect s i index previous
  have chosen := expand_workspace_advance r choose selectedStack
  have staging := rotate_access_of_workspace selected chosen
  obtain ⟨_, sp, status, cursor, _⟩ := rotate_subword_entry_effect selected staging
  have running : (runDecoded subWordStageCode selected).status = .Running := by
    rw [subword_stage_decoded]; exact status.trans choose.done_running
  have pre := native_observed_fragment (routine := .expand) raw_replay_bound.2.1 start (choose.keeps_code code) running
  rw [subword_stage_decoded] at pre
  have path := choose.append pre
  have subPC : entered.pc = CtrRoutine.expand.address base + 0x60#64 := by rw [cursor, start, BitVec.add_assoc]; rfl
  have atSub := expand_workspace_advance chosen pre sp
  have calls := subword_access_of_workspace base entered atSub subPC path.done_running (path.keeps_code code) (path.keeps_literals literals)
  have substitute := subword_native_observed base entered calls subPC path.done_running (path.keeps_code code)
  have routed : CtrNativeRun base selected _ rotated := pre.append substitute
  have total := choose.append routed
  obtain ⟨_, savedSP, _, _, registers, _⟩ := rotate_subword_effect selected staging calls
  have loaded := expand_workspace_advance (expand_workspace_advance r choose selectedStack) routed savedSP
  have aligned : rotated.spAligned = true := beq_iff_eq.mpr (alignment_mask loaded.aligned)
  have bytes : rotated.mem.canRead (subWordBuffer rotated) 4 = true := expand_work_read rotated loaded 176 4 (by decide)
  have bound : i.val / 4 - 1 < 10 := by have := i.isLt; omega
  let round : Fin 10 := ⟨i.val / 4 - 1, bound⟩
  have atConstant : rotated.readReg64 .x22 = literalAddress base + BitVec.ofNat 64 (72 + round.val) :=
    (registers 22 (by decide)).trans (ptr.trans constant)
  have readable : rotated.mem.canRead (rotated.readReg64 .x22) 1 = true := by
    rw [atConstant]; exact (loaded_round_constant base rotated.mem (total.keeps_literals literals) round).1
  have value : rotated.mem.read8 (rotated.readReg64 .x22) = (expansionConstant i.val).toBitVec := by
    rw [atConstant]; exact (loaded_round_constant base rotated.mem (total.keeps_literals literals) round).2
  have memory : injected.mem = rotated.mem := (round_constant_effect rotated aligned bytes readable).2.2.2.2.1
  refine ⟨previous, staging, calls, aligned, bytes, readable, value, ?_, ?_, ?_⟩
  · rw [memory]; exact total.keeps_read _ _ (raw_older_of_workspace s r i ahead index)
  · rw [memory, total.keeps_write]; exact raw_store_of_workspace s r i index
  · intro byte
    rw [raw_address s i.val index, show 16#64 = BitVec.ofNat 64 (4 * 4) from rfl, raw_earlier s i.val 4 ahead]
    exact raw_byte_outside s ⟨i.val - 4, by have := i.isLt; omega⟩ byte

private theorem raw_word_access_of_workspace (base : BitVec 64) (s : Arm64.State) (r : ExpandWorkSpace s)
    (i : Fin 44) (ahead : 4 ≤ i.val) (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (pointer : i.val % 4 = 0 → s.readReg64 .x22 = literalAddress base + BitVec.ofNat 64 (72 + (i.val / 4 - 1)))
    (pc : s.pc = CtrRoutine.expand.address base + 0x38#64) (live : s.status = .Running)
    (code : CtrCodeLoaded base s.mem) (literals : CtrLiteralsLoaded base s.mem) : RawWordAccess s i :=
  ⟨fun _ => ⟨raw_previous_of_workspace s r i ahead index, raw_older_of_workspace s r i ahead index, raw_store_of_workspace s r i index⟩,
    fun rotate => rotating_word_access_of_workspace base s r i ahead index rotate (pointer rotate) pc live code literals⟩

set_option maxRecDepth 8192 in
theorem raw_expansion_access_of_workspace (base : BitVec 64) (s : Arm64.State) (key : AES128Key) (r : ExpandWorkSpace s)
    (n : Nat) (limit : n ≤ 40) (index : s.readReg64 .x21 = 4#64)
    (pointer : s.readReg64 .x22 = literalAddress base + 72#64)
    (initial : ∀ i : Fin 44, i.val < 4 → s.mem.read32 (rawWordAddress s i.val) = (initialWords key).getD i.val 0)
    (pc : s.pc = CtrRoutine.expand.address base + 0x38#64) (live : s.status = .Running)
    (code : CtrCodeLoaded base s.mem) (literals : CtrLiteralsLoaded base s.mem) : RawExpansionAccess s n := by
  induction n with
  | zero => exact fun _ atLeast smaller => (by omega : False).elim
  | succ n ih =>
    let prior := runRawExpansion s n
    let i : Fin 44 := ⟨4 + n, by omega⟩
    have previous := ih (by omega)
    have prefixRun := raw_expansion_observed base s key n (by omega) index initial previous pc live code
    obtain ⟨_, count, _, atPointer, sp, _, cursor⟩ := raw_expansion_effect s key n (by omega) index initial previous
    have start : prior.pc = CtrRoutine.expand.address base + 0x38#64 := by rw [cursor, if_neg (by omega : n ≠ 40)]; exact pc
    have workspace := expand_workspace_advance r prefixRun sp
    have rcon (rotating : i.val % 4 = 0) : prior.readReg64 .x22 = literalAddress base + BitVec.ofNat 64 (72 + (i.val / 4 - 1)) := by
      rw [atPointer, pointer, BitVec.add_assoc, ← BitVec.ofNat_add]
      have round : (n + 3) / 4 = i.val / 4 - 1 := by change (4 + n) % 4 = 0 at rotating; change _ = (4 + n) / 4 - 1; omega
      rw [round]
    have tail := raw_word_access_of_workspace base prior workspace i (by change 4 ≤ 4 + n; omega) count rcon start
      prefixRun.done_running (prefixRun.keeps_code code) (prefixRun.keeps_literals literals)
    intro j first smaller
    by_cases before : j.val < 4 + n
    · exact previous j first before
    · have same : j = i := Fin.ext (by change j.val = 4 + n; omega)
      subst j
      change RawWordAccess (runRawExpansion s (4 + n - 4)) i
      rw [show 4 + n - 4 = n by omega]
      exact tail

def expandRoundOutputRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x20, 704⟩

structure ExpandScheduleRegions (s : Arm64.State) extends ExpandWorkSpace s where
  outputValid : (expandRoundOutputRegion s).Valid
  outputApart : (expandWorkRegion s).Disjoint (expandRoundOutputRegion s)
  outputRead : ∀ p, (expandRoundOutputRegion s).Contains p → s.mem.canRead p 1 = true
  outputWrite : ∀ p, (expandRoundOutputRegion s).Contains p → s.mem.canWrite p 1 = true

private theorem schedule_regions_advance {base : BitVec 64} {s out : Arm64.State} {events : List InstructionObservation}
    (r : ExpandScheduleRegions s) (run : CtrNativeRun base s events out) (sp : out.sp = s.sp)
    (schedule : out.readReg64 .x20 = s.readReg64 .x20) : ExpandScheduleRegions out := by
  have stack : expandWorkRegion out = expandWorkRegion s := by unfold expandWorkRegion sboxStack; rw [sp]
  have output : expandRoundOutputRegion out = expandRoundOutputRegion s := by unfold expandRoundOutputRegion; rw [schedule]
  refine ⟨expand_workspace_advance r.toExpandWorkSpace run sp, ?_, ?_, ?_, ?_⟩
  · rw [output]; exact r.outputValid
  · rw [stack, output]; exact r.outputApart
  · rw [output]; exact fun p h => run.keeps_read p 1 (r.outputRead p h)
  · rw [output]; exact fun p h => (run.keeps_write p 1).trans (r.outputWrite p h)

theorem schedule_disjoint_of_regions (s : Arm64.State) (r : ExpandScheduleRegions s) : ScheduleDisjoint s := by
  let output := expandRoundOutputRegion s
  have slotAddress (j : Fin 11) : scheduleSlot s j.val = (regionSlice output (64 * j.val) 64).base := by
    unfold scheduleSlot
    rw [BitVec.shiftLeft_eq_mul_twoPow]
    change s.readReg64 .x20 + BitVec.ofNat 64 j.val * BitVec.ofNat 64 64 = s.readReg64 .x20 + BitVec.ofNat 64 (64 * j.val)
    rw [← BitVec.ofNat_mul, Nat.mul_comm j.val]
  have slotValid (j : Fin 11) : (regionSlice output (64 * j.val) 64).Valid :=
    regionSlice_valid _ _ _ r.outputValid (by have := j.isLt; change _ ≤ 704; omega)
  have sliceFits (j : Fin 11) : 64 * j.val + 64 ≤ output.bytes := by have := j.isLt; change _ ≤ 704; omega
  have slotByte (i : Fin 11) (word byte : Fin 8) : (regionSlice output (64 * i.val) 64).Contains
      (scheduleSlot s i.val + BitVec.ofNat 64 (8 * word.val) + BitVec.ofNat 64 byte.val) := by
    have fits : 8 * word.val + byte.val < (regionSlice output (64 * i.val) 64).bytes := by
      have := word.isLt
      have := byte.isLt
      change _ < 64
      omega
    simpa only [slotAddress, output, regionSlice, expandRoundOutputRegion, BitVec.ofNat_add, BitVec.add_assoc] using
      caller_region_contains_offset _ (slotValid i) _ fits
  constructor
  · intro i j word byte apart
    rw [slotAddress j]
    apply caller_outside_delta _ (slotValid j)
    intro hit
    have own := slotByte i word byte
    by_cases left : i.val < j.val
    · exact regionSlices_disjoint output (64 * i.val) 64 (64 * j.val) 64 r.outputValid (by omega) (sliceFits j) _ ⟨own, hit⟩
    · have right : j.val < i.val := by have unequal : i.val ≠ j.val := fun eq => apart (Fin.ext eq); omega
      exact regionSlices_disjoint output (64 * j.val) 64 (64 * i.val) 64 r.outputValid (by omega) (sliceFits i) _ ⟨hit, own⟩
  · intro i j word byte
    rw [slotAddress j]
    apply caller_outside_delta _ (slotValid j)
    intro hit
    let n := 16 * i.val + 8 * word.val + byte.val
    have region : (expandWorkRegion s).Contains ((expandWorkRegion s).base + BitVec.ofNat 64 (288 + n)) :=
      caller_region_contains_offset _ r.valid _ (by have := i.isLt; have := word.isLt; have := byte.isLt; change 288 + n < 528; dsimp [n]; omega)
    rw [expand_work_byte_offset] at region
    apply r.outputApart _ ⟨?_, regionSlice_inside output _ _ r.outputValid (sliceFits j) _ hit⟩
    have src : rawKeySlot s i.val = s.sp + BitVec.ofNat 64 (16 * i.val) := by
      rw [rawKeySlot, BitVec.shiftLeft_eq_mul_twoPow]
      change s.sp + BitVec.ofNat 64 i.val * BitVec.ofNat 64 16 = _
      rw [← BitVec.ofNat_mul, Nat.mul_comm i.val]
    simpa only [n, src, BitVec.ofNat_add, BitVec.add_assoc] using region

set_option maxRecDepth 8192 in
private theorem expand_round_access_of_regions (base : BitVec 64) (s : Arm64.State) (r : ExpandScheduleRegions s) (k : Fin 11)
    (index : s.readReg64 .x21 = BitVec.ofNat 64 k.val) (pc : s.pc = CtrRoutine.expand.address base + 0xac#64)
    (live : s.status = .Running) (code : CtrCodeLoaded base s.mem) (literals : CtrLiteralsLoaded base s.mem) : ExpandRoundAccess s := by
  have src : roundBlockAddress s = s.sp + BitVec.ofNat 64 (16 * k.val) := by
    rw [roundBlockAddress, index, BitVec.shiftLeft_eq_mul_twoPow]
    change s.sp + BitVec.ofNat 64 k.val * BitVec.ofNat 64 16 = _
    rw [← BitVec.ofNat_mul, Nat.mul_comm k.val]
  have dst : roundOutputAddress s = (expandRoundOutputRegion s).base + BitVec.ofNat 64 (64 * k.val) := by
    rw [roundOutputAddress, index, BitVec.shiftLeft_eq_mul_twoPow]
    change s.readReg64 .x20 + BitVec.ofNat 64 k.val * BitVec.ofNat 64 64 = s.readReg64 .x20 + BitVec.ofNat 64 (64 * k.val)
    rw [← BitVec.ofNat_mul, Nat.mul_comm k.val]
  have low : s.mem.canRead (roundBlockAddress s) 8 = true := by
    rw [src]; exact expand_work_read s r.toExpandWorkSpace (16 * k.val) 8 (by have := k.isLt; omega)
  have high : s.mem.canRead (roundBlockAddress s + 8#64) 8 = true := by
    rw [src, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact expand_work_read s r.toExpandWorkSpace (16 * k.val + 8) 8 (by have := k.isLt; omega)
  have fits (i : Fin 8) : 64 * k.val + 8 * i.val + 8 ≤ (expandRoundOutputRegion s).bytes := by
    have := k.isLt
    have := i.isLt
    change _ ≤ 704
    omega
  have output (i : Fin 8) : s.mem.canWrite (roundOutputAddress s + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [dst, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_write _ _ r.outputValid r.outputWrite _ 8 (fits i)
  obtain ⟨call, atBits, _, buffer⟩ := schedule_call_observed base s low high output pc live code
  have read (i : Fin 8) : (expandRoundEntry s).mem.canRead (bitsliceBuffer (expandRoundEntry s) + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [buffer, dst, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact call.keeps_read _ _ (caller_region_read _ _ r.outputValid r.outputRead _ 8 (fits i))
  have direction := (round_call_effect (expandRoundStaged s)).2.1
  have placed : (expandRoundEntry s).readReg64 .x1 = directionLiteralAddress base false := by
    change (expandRoundEntry s).readReg64 .x1 = _ at direction
    have entryPC : (expandRoundEntry s).pc = (expandRoundStaged s).pc + 4#64 + 0x1e4#64 := rfl
    rw [direction]
    calc
      (expandRoundStaged s).pc + 0xdc8#64 = (expandRoundEntry s).pc + 0xbe0#64 := by
        rw [entryPC, BitVec.add_assoc, BitVec.add_assoc]
        rfl
      _ = directionLiteralAddress base false := by
        rw [atBits]
        simp only [CtrRoutine.address, directionLiteralAddress, literalAddress, BitVec.add_assoc]
        exact congrArg (base + ·) (by decide +kernel)
  have constants := call.keeps_literals literals
  have access := loaded_bitslice_direction base (expandRoundEntry s).mem constants false
  rw [← placed] at access
  exact ⟨low, high, output, ⟨loaded_bitslice_reads base _ constants atBits read access.1, access.2⟩⟩

set_option maxRecDepth 8192 in
theorem schedule_access_of_regions (base : BitVec 64) (s : Arm64.State) (r : ExpandScheduleRegions s)
    (count : Nat) (limit : count ≤ 11) (index : s.readReg64 .x21 = 0#64)
    (pc : s.pc = CtrRoutine.expand.address base + 0xac#64) (live : s.status = .Running)
    (code : CtrCodeLoaded base s.mem) (literals : CtrLiteralsLoaded base s.mem) : ∀ i < count, ExpandRoundAccess (runScheduleRounds s i) := by
  have apart := schedule_disjoint_of_regions s r
  induction count with
  | zero => exact fun i h => (Nat.not_lt_zero i h).elim
  | succ n ih =>
    let prior := runScheduleRounds s n
    let i : Fin 11 := ⟨n, by omega⟩
    have earlier := ih (by omega)
    have path := schedule_loop_observed base s n (by omega) index earlier apart pc live code
    obtain ⟨_, _, output, idx, sp, _, cursor⟩ := schedule_rounds_effect s n (by omega) index earlier apart
    have placed : prior.pc = CtrRoutine.expand.address base + 0xac#64 := by rw [cursor, if_neg (by omega : n ≠ 11)]; exact pc
    have access := expand_round_access_of_regions base prior (schedule_regions_advance r path sp output) i idx placed path.done_running
      (path.keeps_code code) (path.keeps_literals literals)
    intro j h
    by_cases done : j < n
    · exact earlier j done
    · have equal : j = n := by omega
      subst j
      exact access

def expandDestinationRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x1, 704⟩

private structure ExpandKeyRegions (s : Arm64.State) extends ExpandWorkSpace s where
  sourceLow : s.mem.canRead (s.readReg64 .x0) 8 = true
  sourceHigh : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true
  outputValid : (expandDestinationRegion s).Valid
  outputApart : (expandWorkRegion s).Disjoint (expandDestinationRegion s)
  outputRead : ∀ p, (expandDestinationRegion s).Contains p → s.mem.canRead p 1 = true
  outputWrite : ∀ p, (expandDestinationRegion s).Contains p → s.mem.canWrite p 1 = true

attribute [local irreducible] runRawExpansion runScheduleRounds

set_option maxRecDepth 8192 in
private theorem expand_key_access_of_regions (base : BitVec 64) (s : Arm64.State) (r : ExpandKeyRegions s) (key : AES128Key)
    (bytes : ∀ i : Fin 16, s.mem.read8 (s.readReg64 .x0 + BitVec.ofNat 64 i.val) = key[i].toBitVec)
    (pc : s.pc = CtrRoutine.expand.address base + 0x20#64) (live : s.status = .Running)
    (code : CtrCodeLoaded base s.mem) (literals : CtrLiteralsLoaded base s.mem) : ExpandKeyAccess s := by
  let start := expandInitialState s
  let raw := runRawExpansion start 40
  let ready := expandScheduleEntry s
  have a : s.spAligned = true := beq_iff_eq.mpr (alignment_mask r.aligned)
  have storeLow : s.mem.canWrite s.sp 8 = true := by simpa using expand_work_write s r.toExpandWorkSpace 0 8 (by decide)
  have storeHigh : s.mem.canWrite (s.sp + 8#64) 8 = true := expand_work_write s r.toExpandWorkSpace 8 8 (by decide)
  obtain ⟨_, _, output, index, table, sp, status, cursor⟩ := expand_key_entry_effect s a r.sourceLow r.sourceHigh storeLow storeHigh
  have first := native_observed_fragment (routine := .expand) expand_replay_bound.2.1 pc code (status.trans live)
  have atRaw : start.pc = CtrRoutine.expand.address base + 0x38#64 := by rw [show start.pc = _ from cursor, pc, BitVec.add_assoc]; rfl
  have atTable : start.readReg64 .x22 = literalAddress base + 72#64 := by
    rw [show start.readReg64 .x22 = _ from table, pc]
    simp only [CtrRoutine.address, literalAddress, BitVec.add_assoc]
    congr 1
  have initial := expansion_initial_words s key a r.sourceLow r.sourceHigh storeLow storeHigh bytes
  have rawWork := expand_workspace_advance r.toExpandWorkSpace first sp
  have startCode := first.keeps_code code
  have rawGrants := raw_expansion_access_of_workspace base start key rawWork 40 (by decide) index atTable initial atRaw
    first.done_running startCode (first.keeps_literals literals)
  have rawRun := raw_expansion_observed base start key 40 (by decide) index initial rawGrants atRaw first.done_running startCode
  obtain ⟨_, _, dest, _, rawSP, _, rawPC⟩ := raw_expansion_effect start key 40 (by decide) index initial rawGrants
  have atReset : raw.pc = CtrRoutine.expand.address base + 0xa8#64 := by rw [rawPC, if_pos rfl, atRaw, BitVec.add_assoc]; rfl
  obtain ⟨zero, target, _, readySP, running, next⟩ := begin_schedule_effect raw
  have input := first.append rawRun
  have reset := native_observed_fragment (routine := .expand) expand_replay_bound.2.2.1 atReset (input.keeps_code code) (running.trans rawRun.done_running)
  have entire : CtrNativeRun base s _ ready := input.append reset
  have finalSp : ready.sp = s.sp := readySP.trans (rawSP.trans sp)
  have finalWork := expand_workspace_advance r.toExpandWorkSpace entire finalSp
  have atSchedule : ready.pc = CtrRoutine.expand.address base + 0xac#64 := by
    rw [show ready.pc = _ from next, atReset, BitVec.add_assoc]; rfl
  have outputRegion : expandRoundOutputRegion ready = expandDestinationRegion s := by
    unfold expandRoundOutputRegion expandDestinationRegion
    rw [show ready.readReg64 .x20 = _ from target.trans (dest.trans output)]
  have sameWork : expandWorkRegion ready = expandWorkRegion s := by unfold expandWorkRegion sboxStack; rw [finalSp]
  have finalRegions : ExpandScheduleRegions ready := by
    refine ⟨finalWork, ?_, ?_, ?_, ?_⟩
    · rw [outputRegion]; exact r.outputValid
    · rw [sameWork, outputRegion]; exact r.outputApart
    · rw [outputRegion]; exact fun p h => entire.keeps_read p 1 (r.outputRead p h)
    · rw [outputRegion]; exact fun p h => (entire.keeps_write p 1).trans (r.outputWrite p h)
  exact ⟨a, r.sourceLow, r.sourceHigh, storeLow, storeHigh, rawGrants,
    schedule_access_of_regions base ready finalRegions 11 (by decide) zero atSchedule entire.done_running
      (entire.keeps_code code) (entire.keeps_literals literals), schedule_disjoint_of_regions ready finalRegions⟩

theorem outside_raw_expansion_of_workspace (s : Arm64.State) (p : BitVec 64) (valid : (expandWorkRegion s).Valid)
    (outside : ¬(expandWorkRegion s).Contains p) : OutsideRawExpansion s p := by
  have span (n width : Nat) (fits : n + width ≤ 528) : width ≤ (p - ((expandWorkRegion s).base + BitVec.ofNat 64 n)).toNat :=
    caller_outside_delta (regionSlice (expandWorkRegion s) n width) (regionSlice_valid _ _ _ valid fits) p
      (fun hit => outside (regionSlice_inside _ _ _ valid fits p hit))
  have words := span 288 176 (by decide)
  have wordsBase := expand_work_byte_offset s 0
  simp only [Nat.add_zero, BitVec.add_zero] at wordsBase
  rw [wordsBase] at words
  have window := span 464 64 (by decide)
  have windowBase : (expandWorkRegion s).base + BitVec.ofNat 64 464 = subWordBuffer s := expand_work_byte_offset s 176
  rw [windowBase] at window
  refine ⟨words, ⟨window, ?_, ?_⟩⟩
  · intro slot
    exact span (64 * slot.val) 64 (by have := slot.isLt; omega)
  · exact span 256 32 (by decide)

def expandCallStackRegion (s : Arm64.State) : Region := stackRegion s.sp 624
def expandCallKeyRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x0, 16⟩

structure ExpandCallRegions (s : Arm64.State) : Prop where
  available : 624 ≤ s.sp.toNat
  aligned : s.sp.toNat % 16 = 0
  keyValid : (expandCallKeyRegion s).Valid
  outputValid : (expandDestinationRegion s).Valid
  stackApartFromKey : (expandCallStackRegion s).Disjoint (expandCallKeyRegion s)
  stackApartFromOutput : (expandCallStackRegion s).Disjoint (expandDestinationRegion s)
  stackRead : ∀ p, (expandCallStackRegion s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (expandCallStackRegion s).Contains p → s.mem.canWrite p 1 = true
  keyRead : ∀ p, (expandCallKeyRegion s).Contains p → s.mem.canRead p 1 = true
  outputRead : ∀ p, (expandDestinationRegion s).Contains p → s.mem.canRead p 1 = true
  outputWrite : ∀ p, (expandDestinationRegion s).Contains p → s.mem.canWrite p 1 = true

private def expandSaveRegion (s : Arm64.State) : Region := stackRegion s.sp 96

set_option maxRecDepth 8192 in
theorem expand_call_access_of_regions (base : BitVec 64) (s : Arm64.State) (r : ExpandCallRegions s) (key : AES128Key)
    (encoded : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x0) i.val) = key[i].toBitVec)
    (pc : s.pc = CtrRoutine.expand.address base) (live : s.status = .Running)
    (code : CtrCodeLoaded base s.mem) (literals : CtrLiteralsLoaded base s.mem) : ExpandCallAccess s := by
  let start := expandCallEntry s
  have valid : (expandCallStackRegion s).Valid := stackRegion_valid _ _ r.available
  have saveValid : (expandSaveRegion s).Valid := stackRegion_valid _ _ (by have := r.available; omega)
  have saveSlice : regionSlice (expandCallStackRegion s) 528 96 = expandSaveRegion s := stackRegion_slice _ 624 528 96 (by decide)
  have saveInside : ∀ p, (expandSaveRegion s).Contains p → (expandCallStackRegion s).Contains p := by
    rw [← saveSlice]
    exact regionSlice_inside _ 528 96 valid (by change 528 + 96 ≤ 624; decide)
  have aligned : s.spAligned = true := beq_iff_eq.mpr (alignment_mask r.aligned)
  have saveAligned : savedFrame s &&& 15#64 = 0#64 :=
    alignment_mask (stackRegion_aligned _ 96 r.aligned (by decide) (by have := r.available; omega))
  have frameWrite (i : Fin 12) : s.mem.canWrite (atByte (savedFrame s) (8 * i.val)) 8 = true :=
    caller_region_write s.mem _ saveValid (fun p h => r.stackWrite p (saveInside p h)) (8 * i.val) 8
      (by have := i.isLt; change _ ≤ 96; omega)
  have frameRead (i : Fin 12) : s.mem.canRead (atByte (savedFrame s) (8 * i.val)) 8 = true :=
    caller_region_read s.mem _ saveValid (fun p h => r.stackRead p (saveInside p h)) (8 * i.val) 8
      (by have := i.isLt; change _ ≤ 96; omega)
  have keyOutside (i : Fin 16) : 96 ≤ (atByte (s.readReg64 .x0) i.val - savedFrame s).toNat :=
    caller_outside_delta _ saveValid _ (fun h => r.stackApartFromKey _
      ⟨saveInside _ h, caller_region_contains_offset _ r.keyValid _ i.isLt⟩)
  have entered := enter_caller s expandCallLocals aligned saveAligned frameWrite
  have sp : start.sp = s.sp - 336#64 := by
    change (runDecoded _ s).sp = _
    rw [entered]
    change s.sp - 96#64 - 240#64 = _
    rw [BitVec.sub_sub]
    rfl
  have mem : start.mem = frameMem s 96#64 := congrArg Arm64.State.mem entered
  have src : start.readReg64 .x0 = s.readReg64 .x0 := congrArg (·.readReg64 .x0) entered
  have dst : start.readReg64 .x1 = s.readReg64 .x1 := congrArg (·.readReg64 .x1) entered
  have status : start.status = s.status := by
    change (runDecoded _ s).status = _
    rw [entered]
    rfl
  have cursor : start.pc = CtrRoutine.expand.address base + 0x20#64 := by
    change (runDecoded _ s).pc = _
    rw [entered]
    change s.pc + 28#64 + 4#64 = _
    rw [BitVec.add_assoc, pc]
    rfl
  have path : CtrNativeRun base s _ start := native_observed_fragment (routine := .expand) expand_replay_bound.1
    (pc.trans (BitVec.add_zero _).symm) code (status.trans live)
  have workSlice : expandWorkRegion start = regionSlice (expandCallStackRegion s) 0 528 := by
    unfold expandWorkRegion sboxStack expandCallStackRegion
    rw [sp, BitVec.sub_sub, stackRegion_slice _ 624 0 528 (by decide)]
    rfl
  have workValid : (expandWorkRegion start).Valid := by
    rw [workSlice]; exact regionSlice_valid _ _ _ valid (by change 0 + 528 ≤ 624; decide)
  have workInside : ∀ p, (expandWorkRegion start).Contains p → (expandCallStackRegion s).Contains p := by
    rw [workSlice]; exact regionSlice_inside _ _ _ valid (by change 0 + 528 ≤ 624; decide)
  have spEnd := frame_base_end s.sp 336 (by have := r.available; omega)
  have workspace : ExpandWorkSpace start := by
    refine ⟨?_, ?_, workValid, ?_, ?_⟩
    · rw [sp]; have := r.available; omega
    · rw [sp]; exact stackRegion_aligned _ 336 r.aligned (by decide) (by have := r.available; omega)
    · exact fun p h => path.keeps_read p 1 (r.stackRead p (workInside p h))
    · exact fun p h => (path.keeps_write p 1).trans (r.stackWrite p (workInside p h))
  have output : expandDestinationRegion start = expandDestinationRegion s := by unfold expandDestinationRegion; rw [dst]
  have body : ExpandKeyRegions start := by
    refine ⟨workspace, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [src]
      apply path.keeps_read
      simpa only [expandCallKeyRegion, BitVec.add_zero] using
        caller_region_read _ _ r.keyValid r.keyRead 0 8 (by change 0 + 8 ≤ 16; decide)
    · rw [src]; exact path.keeps_read _ 8 (caller_region_read _ _ r.keyValid r.keyRead 8 8 (by change 8 + 8 ≤ 16; decide))
    · rw [output]; exact r.outputValid
    · rw [output]; exact disjoint_subsets r.stackApartFromOutput workInside (fun _ h => h)
    · rw [output]; exact fun p h => path.keeps_read p 1 (r.outputRead p h)
    · rw [output]; exact fun p h => (path.keeps_write p 1).trans (r.outputWrite p h)
  have bytes (i : Fin 16) : start.mem.read8 (start.readReg64 .x0 + BitVec.ofNat 64 i.val) = key[i].toBitVec := by
    rw [mem, src, ← encoded i]
    exact read8_of_cell _ (writeWords_outside _ _ _ _ _ (keyOutside i))
  have savedByte (i : Fin 12) (j : Fin 8) : (expandSaveRegion s).Contains (atByte (atByte (savedFrame s) (8 * i.val)) j.val) := by
    have hit := caller_region_contains_offset _ saveValid (8 * i.val + j.val) (by
      have := i.isLt; have := j.isLt; change _ < 96; omega)
    simpa only [expandSaveRegion, stackRegion, savedFrame, atByte, BitVec.ofNat_add, BitVec.add_assoc] using hit
  refine ⟨aligned, saveAligned, frameWrite, frameRead, keyOutside, ?_, ?_,
    expand_key_access_of_regions base start body key bytes cursor path.done_running (path.keeps_code code) (path.keeps_literals literals)⟩
  · intro i j
    apply outside_raw_expansion_of_workspace _ _ workValid
    rw [workSlice]
    exact fun hit => regionSlices_disjoint _ 0 528 528 96 valid (by decide) (by change 528 + 96 ≤ 624; decide) _
      ⟨hit, saveSlice ▸ savedByte i j⟩
  · intro i j slot
    have fits : 64 * slot.val + 64 ≤ (expandDestinationRegion s).bytes := by have := slot.isLt; change _ ≤ 704; omega
    have addr : expandCallSlot s slot = (regionSlice (expandDestinationRegion s) (64 * slot.val) 64).base := by
      unfold expandCallSlot regionSlice expandDestinationRegion
      rw [BitVec.shiftLeft_eq_mul_twoPow]
      change _ + BitVec.ofNat 64 slot.val * BitVec.ofNat 64 64 = _
      rw [← BitVec.ofNat_mul, Nat.mul_comm slot.val]
    rw [addr]
    exact caller_outside_delta _ (regionSlice_valid _ _ _ r.outputValid fits) _
      (fun hit => r.stackApartFromOutput _ ⟨saveInside _ (savedByte i j), regionSlice_inside _ _ _ r.outputValid fits _ hit⟩)

end Crypto.AES128CTR.ARM64
