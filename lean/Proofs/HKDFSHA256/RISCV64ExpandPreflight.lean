import Proofs.HKDFSHA256.RISCV64ExpandGuard
import Proofs.HKDFSHA256.MemoryFrame
import Proofs.HMACSHA256.RISCV64FrameTrace
import Proofs.HMACSHA256.RISCV64KeyPointers

namespace Crypto.HKDFSHA256.RISCV64

open Crypto.RISCV64 Crypto.Baseline Crypto.Reference
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (stackRegion stackRegion_aligned stackRegion_slice stackRegion_valid
  regionSlice regionSlice_valid regionSlice_inside EncodedByteList)
open Crypto.HMACSHA256.RISCV64 (routineAddress RoutineGrant ProgramExecution ShaCode shaAddress
  key finish HmacRoutine enteredFrame enteredFrame_reg enteredFrame_pc enteredFrame_memory
  enteredFrame_sp PreservesPointers reserveFrame frameSlot frameSlots runOpsEvents enterCode read_of_grant)
open Crypto.HMACSHA256.ARM64 (writeWords_outside read64_eq_of_cells)

set_option maxRecDepth 8192
set_option maxHeartbeats 7200000

def expandBuffers (s : CPU) (prkExtent infoExtent scratchCapacity outputCapacity : Nat) : ExpandBuffers :=
  ⟨⟨s.reg 10, prkExtent⟩, ⟨s.reg 11, infoExtent⟩, s.reg 12, ⟨s.reg 13, scratchCapacity⟩,
    ⟨s.reg 14, outputCapacity⟩, stackRegion (s.reg 2) 928⟩

def expandImage (base : Addr) : Region := ⟨routineAddress base expand, expand.image.size⟩

def expandCode (base p : Addr) : Prop :=
  (expandImage base).Contains p ∨
    (⟨routineAddress base key, key.image.size⟩ : Region).Contains p ∨
    (⟨routineAddress base finish, finish.image.size⟩ : Region).Contains p ∨
    (⟨shaAddress base, Crypto.RISCV64.image.size⟩ : Region).Contains p

def localStack (s : CPU) : Addr := s.reg 2 - 208#64

def savedFrame (s : CPU) : Region := ⟨localStack s + 96#64, 104⟩

structure ExpandCall (base : Addr) (s : CPU) (b : ExpandBuffers) (prk info : ByteList) (length : Nat) : Prop where
  buffers : b = expandBuffers s b.prk.bytes b.info.bytes b.scratch.bytes b.output.bytes
  data : ExpandData b s.mem prk info length
  valid : b.Valid (expandCode base)
  stackAvailable : 928 ≤ (s.reg 2).toNat
  stackAligned : (s.reg 2).toNat % 16 = 0
  linkAligned : (s.reg 1).toNat % 2 = 0
  prkAligned : b.prk.base.toNat % 8 = 0
  infoAligned : b.info.base.toNat % 8 = 0
  lengthAligned : b.length.toNat % 8 = 0
  scratchAligned : b.scratch.base.toNat % 8 = 0
  outputAligned : b.output.base.toNat % 8 = 0
  pc : s.pc = routineAddress base expand
  code : RoutineGrant base expand s.mem
  keyCode : RoutineGrant base key s.mem
  finishCode : RoutineGrant base finish s.mem
  shaCode : ShaCode (shaAddress base) s.mem
  prkRead : s.mem.canRead b.prk.base b.prk.bytes = true
  infoRead : s.mem.canRead b.info.base b.info.bytes = true
  lengthRead : s.mem.canRead b.length 8 = true
  scratchRead : s.mem.canRead b.scratch.base b.scratch.bytes = true
  scratchWrite : s.mem.canWrite b.scratch.base b.scratch.bytes = true
  outputHeaderRead : s.mem.canRead b.output.base 8 = true
  outputWrite : s.mem.canWrite b.output.base b.output.bytes = true
  stackRead : ∀ p, b.stack.Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, b.stack.Contains p → s.mem.canWrite p 1 = true

def expandStatus (b : ExpandBuffers) (prk info : ByteList) (length : Nat) : Nat :=
  (hkdfExpand prk info length b.scratch.bytes b.output.bytes).status

theorem ExpandCall.stack_eq {base s b prk info length} (c : ExpandCall base s b prk info length) :
    b.stack = stackRegion (s.reg 2) 928 := congrArg ExpandBuffers.stack c.buffers

theorem ExpandCall.local_alignment {base s b prk info length} (c : ExpandCall base s b prk info length) :
    (localStack s).toNat % 8 = 0 := by
  have align := stackRegion_aligned (s.reg 2) 208 c.stackAligned (by decide)
    (Nat.le_trans (by decide : 208 ≤ 928) c.stackAvailable)
  change (localStack s).toNat % 16 = 0 at align
  omega

theorem ExpandCall.local_region {base s b prk info length} (c : ExpandCall base s b prk info length) (off n : Nat) :
    regionSlice b.stack (720 + off) n = ⟨localStack s + BitVec.ofNat 64 off, n⟩ := by
  have origin : b.stack.base + 720#64 = localStack s := by
    rw [c.stack_eq]
    change (s.reg 2 - 928#64) + 720#64 = s.reg 2 - 208#64
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  simp only [regionSlice, BitVec.ofNat_add, ← BitVec.add_assoc]
  rw [origin]

theorem ExpandCall.local_grants {base s b prk info length} (c : ExpandCall base s b prk info length)
    (off n : Nat) (fits : off + n ≤ 208) :
    s.mem.canRead (localStack s + BitVec.ofNat 64 off) n = true ∧
      s.mem.canWrite (localStack s + BitVec.ofNat 64 off) n = true := by
  have addr := congrArg Region.base (c.local_region off n)
  change b.stack.base + BitVec.ofNat 64 (720 + off) = localStack s + BitVec.ofNat 64 off at addr
  rw [← addr]
  have size : b.stack.bytes = 928 := congrArg Region.bytes c.stack_eq
  have range : 720 + off + n ≤ b.stack.bytes := by omega
  exact ⟨caller_region_read _ b.stack c.valid.stack c.stackRead _ _ range,
    caller_region_write _ b.stack c.valid.stack c.stackWrite _ _ range⟩

theorem ExpandCall.saved_valid {base s b prk info length} (c : ExpandCall base s b prk info length) :
    (savedFrame s).Valid := by
  have size : b.stack.bytes = 928 := congrArg Region.bytes c.stack_eq
  rw [show savedFrame s = regionSlice b.stack (720 + 96) 104 from (c.local_region 96 104).symm]
  exact regionSlice_valid _ _ _ c.valid.stack (by omega)

theorem ExpandCall.spill_frame {base s b prk info length} (c : ExpandCall base s b prk info length) :
    MemoryFrame (savedFrame s).Contains s.mem (enteredFrame .hkdfExpand s).mem := by
  intro p outside
  rw [enteredFrame_memory]
  apply writeWords_outside
  exact caller_outside_delta _ c.saved_valid p outside

structure Parameters (b : ExpandBuffers) (s : CPU) (length : Nat) : Prop where
  prk : s.reg 9 = b.prk.base
  info : s.reg 18 = b.info.base
  scratch : s.reg 19 = b.scratch.base
  output : s.reg 20 = b.output.base
  length : s.reg 21 = BitVec.ofNat 64 length

structure Preflight (base : Addr) (b : ExpandBuffers) (s out : CPU) (prk info : ByteList) (length : Nat) : Prop where
  sp : out.reg 2 = localStack s
  memory : out.mem = (enteredFrame .hkdfExpand s).mem
  next : match expandStatus b prk info length with
    | 0 => out.pc = routineAddress base expand + 0x5e#64 ∧ Parameters b out length ∧
        out.reg 23 = BitVec.ofNat 64 info.bytes.size
    | result + 1 => out.pc = routineAddress base expand + 0x1cc#64 ∧
        out.reg 10 = BitVec.ofNat 64 (result + 1)
  platform : PreservesPointers s out

private theorem sub_room (a : Addr) (capacity : Nat) (lo : capacity ≤ a.toNat) :
    (a - BitVec.ofNat 64 capacity).toNat = a.toNat - capacity := by
  have hi := a.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : capacity < 2 ^ 64)]
  omega

private theorem ExpandCall.spill_keeps_word {base s b prk info length} (c : ExpandCall base s b prk info length)
    (r : Region) (valid : r.Valid) (off : Nat) (fit : off + 8 ≤ r.bytes) (disjoint : b.stack.Disjoint r) :
    (enteredFrame .hkdfExpand s).mem.read64 (r.base + BitVec.ofNat 64 off) =
      s.mem.read64 (r.base + BitVec.ofNat 64 off) := by
  have savedRegion : savedFrame s = regionSlice b.stack 816 104 := (c.local_region 96 104).symm
  have size := congrArg Region.bytes c.stack_eq
  apply c.spill_frame.read64
  intro i on
  specialize disjoint (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i.val)
  apply disjoint
  constructor
  · exact regionSlice_inside _ _ _ c.valid.stack (by change b.stack.bytes = 928 at size; omega) _
      (savedRegion ▸ on)
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by have := i.isLt; omega)

open Crypto.HMACSHA256.RISCV64 (prologueEvents enter_events runOps)

def fetchEvents (pc : Addr) (layout : List (Nat × Nat)) : List (List Access) :=
  layout.map (fun (offset, width) => [.fetch (pc + BitVec.ofNat 64 offset) width])

def lengthEvents (pc lengthPtr : Addr) : List (List Access) :=
  fetchEvents pc [(0,2), (2,2), (4,2), (6,2)] ++
    [[.fetch (pc + 8#64) 4, .read lengthPtr .double]] ++
    fetchEvents pc [(12,2), (14,2), (16,2), (18,4)]

def scratchEvents (pc infoPtr scratchPtr : Addr) : List (List Access) :=
  [[.fetch pc 2], [.fetch (pc + 2#64) 4, .read (infoPtr + 16#64) .double],
    [.fetch (pc + 6#64) 4, .read scratchPtr .double], [.fetch (pc + 10#64) 4], [.fetch (pc + 14#64) 4]]

def outputEvents (pc outputPtr : Addr) : List (List Access) :=
  [[.fetch pc 4, .read outputPtr .double], [.fetch (pc + 4#64) 2], [.fetch (pc + 6#64) 4]]

private theorem length_events (s : CPU) : runOpsEvents lengthCode s = lengthEvents s.pc (s.reg 12) := by
  simp (config := {decide := true}) [lengthCode, lengthEvents, fetchEvents, runOpsEvents,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.width, Crypto.RISCV64.Op.accesses, Instruction.step, Width.load,
    reg_put, BitVec.add_assoc]

private theorem scratch_events (s : CPU) : runOpsEvents scratchCode s = scratchEvents s.pc (s.reg 18) (s.reg 19) := by
  simp (config := {decide := true}) [scratchCode, scratchEvents, runOpsEvents,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.width, Crypto.RISCV64.Op.accesses, Instruction.step, Width.load,
    reg_put, BitVec.add_assoc]

private theorem scratch_check_events (s : CPU) :
    runOpsEvents scratchCheck s = fetchEvents s.pc [(0,4), (4,4)] := by
  simp [scratchCheck, fetchEvents, runOpsEvents, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.width, Crypto.RISCV64.Op.accesses]

private theorem output_events (s : CPU) : runOpsEvents outputCode s = outputEvents s.pc (s.reg 20) := by
  simp (config := {decide := true}) [outputCode, outputEvents, runOpsEvents,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.width, Crypto.RISCV64.Op.accesses, Instruction.step, Width.load, BitVec.add_assoc]

private theorem output_check_events (s : CPU) :
    runOpsEvents outputCheck s = fetchEvents s.pc [(0,4), (4,4)] := by
  simp [outputCheck, fetchEvents, runOpsEvents, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.width, Crypto.RISCV64.Op.accesses]

def preflightEvents (base : Addr) (b : ExpandBuffers) (s : CPU) (info : ByteList) (length : Nat) :
    List (List Access) :=
  let start := routineAddress base expand
  let lengthTrace := prologueEvents .hkdfExpand start (s.reg 2#5) ++ lengthEvents (start + 0x1c#64) b.length
  let scratchTrace := lengthTrace ++ scratchEvents (start + 0x32#64) b.info.base b.scratch.base
  let capacityTrace := scratchTrace ++ fetchEvents (start + 0x44#64) [(0,4),(4,4)]
  let outputTrace := capacityTrace ++ outputEvents (start + 0x4c#64) b.output.base
  if hkdfMaxLength < length then lengthTrace
  else if b.scratch.bytes < 129 then scratchTrace
  else if b.scratch.bytes < hkdfExpandScratchRequired info then capacityTrace
  else if b.output.bytes < 24 then outputTrace
  else outputTrace ++ fetchEvents (start + 0x56#64) [(0,4),(4,4)]

theorem ExpandCall.preflight_with_events {base s b prk info length} (c : ExpandCall base s b prk info length) :
    ∃ out events, ProgramExecution base s events out ∧ events.length ≤ 35 ∧
      Preflight base b s out prk info length ∧ events = preflightEvents base b s info length := by
  let frame := enteredFrame .hkdfExpand s
  let checked := lengthState frame
  let scratch := scratchState checked
  let space := checkedState scratch 23 392
  let output := outputState space
  let out := checkedState output 21 374
  have pointerFrame : PreservesPointers s frame := by
    intro r p
    rcases p with rfl | rfl <;> exact enteredFrame_reg _ _ _ (by decide)
  have pointerLength : PreservesPointers s checked := by
    intro r p
    rcases p with rfl | rfl <;>
      simpa (config := {decide := true}) only [checked, lengthState, reg_advance, reg_put, if_false]
        using pointerFrame _ (by simp)
  have pointerScratch : PreservesPointers s scratch := by
    intro r p
    rcases p with rfl | rfl <;>
      simpa (config := {decide := true}) only [scratch, scratchState, reg_advance, reg_put, if_false]
        using pointerLength _ (by simp)
  have pointerSpace : PreservesPointers s space := by
    intro r p
    rcases p with rfl | rfl <;>
      simpa (config := {decide := true}) only [space, checkedState, reg_advance, reg_put, if_false]
        using pointerScratch _ (by simp)
  have pointerOutput : PreservesPointers s output := by
    intro r p
    rcases p with rfl | rfl <;>
      simpa (config := {decide := true}) only [output, outputState, reg_advance, reg_put, if_false]
        using pointerSpace _ (by simp)
  have pointerEnd : PreservesPointers s out := by
    intro r p
    rcases p with rfl | rfl <;>
      simpa (config := {decide := true}) only [out, checkedState, reg_advance, reg_put, if_false]
        using pointerOutput _ (by simp)
  have localWrite := (c.local_grants 0 208 (by decide)).2
  have prologue := expand_prologue_fetched base s c.pc c.code c.local_alignment
    (by simpa only [BitVec.add_zero] using localWrite)
  have framePC : frame.pc = routineAddress base expand + 0x1c#64 := by rw [enteredFrame_pc, c.pc]
  have prologueCount : (runOpsEvents (enterCode .hkdfExpand) s).length = 14 := rfl
  have addr12 : frame.reg 12 = b.length := by
    rw [enteredFrame_reg _ _ _ (by decide)]
    exact (congrArg ExpandBuffers.length c.buffers).symm
  have lenRead : (Access.read (frame.reg 12) .double).permitted frame.mem = true := by
    rw [addr12]
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    exact ⟨c.lengthAligned, (prologue.permissions _ _).2 c.lengthRead⟩
  have lenWord : frame.mem.read64 (frame.reg 12) = BitVec.ofNat 64 length := by
    rw [addr12]
    have preserve := c.spill_keeps_word b.lengthRegion c.valid.length 0 (by change 8 ≤ 8; decide)
      c.valid.stackInput.2.2
    change frame.mem.read64 (b.length + 0#64) = s.mem.read64 (b.length + 0#64) at preserve
    simpa only [BitVec.add_zero, c.data.lengthBytes] using preserve
  have lenNat : (frame.mem.read64 (frame.reg 12)).toNat = length := by
    rw [lenWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt c.data.lengthSize]
  have lenRun := prologue.append (expand_length_fetched base frame framePC (c.code.preserved prologue) lenRead)
  have lenCount : (runOpsEvents lengthCode frame).length = 9 := rfl
  have lenPC : checked.pc = routineAddress base expand +
      (if hkdfMaxLength < length then 0x1cc#64 else 0x32#64) := by
    change frame.pc + BitVec.ofNat 64 (if 8160 < (frame.mem.read64 (frame.reg 12)).toNat then 432 else 22) = _
    rw [framePC, lenNat, BitVec.add_assoc]
    change _ = routineAddress base expand + (if 8160 < length then _ else _)
    split <;> rfl
  have spAt : checked.reg 2 = localStack s := by
    simp (config := {decide := true}) only [checked, lengthState, reg_advance, reg_put, if_false,
      localStack, enteredFrame_sp]
    exact enteredFrame_sp .hkdfExpand s
  have firstInfo : checked.reg 18 = b.info.base := by
    simp (config := {decide := true}) only [checked, lengthState, reg_advance, reg_put, if_false, if_true]
    rw [enteredFrame_reg _ _ _ (by decide)]
    exact (congrArg (·.info.base) c.buffers).symm
  have firstScratch : checked.reg 19 = b.scratch.base := by
    simp (config := {decide := true}) only [checked, lengthState, reg_advance, reg_put, if_false, if_true]
    rw [enteredFrame_reg _ _ _ (by decide)]
    exact (congrArg (·.scratch.base) c.buffers).symm
  have firstOutput : checked.reg 20 = b.output.base := by
    simp (config := {decide := true}) only [checked, lengthState, reg_advance, reg_put, if_false, if_true]
    rw [enteredFrame_reg _ _ _ (by decide)]
    exact (congrArg (·.output.base) c.buffers).symm
  have firstKey : checked.reg 9 = b.prk.base := by
    simp (config := {decide := true}) only [checked, lengthState, reg_advance, reg_put, if_false, if_true]
    rw [enteredFrame_reg _ _ _ (by decide)]
    exact (congrArg (·.prk.base) c.buffers).symm
  have firstLength : checked.reg 21 = BitVec.ofNat 64 length := by
    simpa (config := {decide := true}) only [checked, lengthState, reg_advance, reg_put, if_false, if_true]
      using lenWord
  have lengthShape :
      runOpsEvents (enterCode .hkdfExpand) s ++ runOpsEvents lengthCode frame =
        prologueEvents .hkdfExpand (routineAddress base expand) (s.reg 2#5) ++
        lengthEvents (routineAddress base expand + 0x1c#64) b.length := by
    rw [enter_events, c.pc, length_events, framePC, addr12]
  by_cases large : hkdfMaxLength < length
  · refine ⟨checked, _, lenRun, ?_, ⟨spAt, rfl, ?_, pointerLength⟩, ?_⟩
    · simp only [List.length_append, prologueCount, lenCount]
      decide
    · simp only [expandStatus, hkdfExpand, if_pos large, HkdfExpandResult.status, lenPC]
      exact ⟨trivial, by simp (config := {decide := true}) only [checked, lengthState, reg_advance, reg_put,
        if_false, if_true]⟩
    · simpa only [preflightEvents, if_pos large] using lengthShape
  have infoFits : 16 + 8 ≤ b.info.bytes := by
    have first := c.data.infoLayout.1
    have whole := c.data.infoLayout.2.2.1
    have independent := c.data.infoFits
    omega
  have scratchRead : (Access.read (checked.reg 19) .double).permitted checked.mem = true := by
    have allowed := read_of_grant c.scratchAligned (by simpa using c.data.scratchMin : 0 + 8 ≤ b.scratch.bytes)
      (by decide : 0 % 8 = 0) ((lenRun.permissions _ _).2 c.scratchRead)
    simpa only [BitVec.add_zero, firstScratch] using allowed
  have infoRead : (Access.read (checked.reg 18 + 16#64) .double).permitted checked.mem = true := by
    rw [firstInfo]
    exact read_of_grant c.infoAligned infoFits (by decide) ((lenRun.permissions _ _).2 c.infoRead)
  have scratchRun := lenRun.append (expand_scratch_fetched base checked (by rw [lenPC, if_neg large])
    (c.code.preserved lenRun) scratchRead infoRead)
  have scratchCount : (runOpsEvents scratchCode checked).length = 5 := rfl
  have capWord : checked.mem.read64 (checked.reg 19) = BitVec.ofNat 64 b.scratch.bytes := by
    rw [firstScratch]
    have preserve := c.spill_keeps_word b.scratch c.valid.scratch 0 c.data.scratchMin c.valid.stackScratch
    simpa only [BitVec.add_zero, c.data.scratchBytes] using preserve
  have infoWord : checked.mem.read64 (checked.reg 18 + 16#64) = BitVec.ofNat 64 info.bytes.size := by
    rw [firstInfo]
    exact (c.spill_keeps_word b.info c.valid.info 16 infoFits c.valid.stackInput.2.1).trans c.data.infoBytes.count
  have capNat : (checked.mem.read64 (checked.reg 19)).toNat = b.scratch.bytes := by
    rw [capWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt c.data.scratchSize]
  have infoSize : info.bytes.size < 2 ^ 64 := by have := c.data.infoLength; omega
  have infoNat : (scratch.reg 23).toNat = info.bytes.size := by
    simp (config := {decide := true}) only [scratch, scratchState, reg_advance, reg_put, if_false, if_true]
    change (checked.mem.read64 (checked.reg 18 + 16#64)).toNat = _
    rw [infoWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt infoSize]
  have scratchPC : scratch.pc = routineAddress base expand + (if b.scratch.bytes < 129 then 0x1cc#64 else 0x44#64) := by
    change checked.pc + BitVec.ofNat 64 (if (checked.mem.read64 (checked.reg 19)).toNat < 129 then 410 else 18) = _
    rw [capNat, lenPC, if_neg large, BitVec.add_assoc]
    split <;> rfl
  have scratchSP : scratch.reg 2 = localStack s := by
    simpa (config := {decide := true}) only [scratch, scratchState, reg_advance, reg_put, if_false] using spAt
  have scratchStatus : scratch.reg 10 = 1#64 := by
    simp (config := {decide := true}) only [scratch, scratchState, reg_advance, reg_put, if_false, if_true]
  by_cases verySmall : b.scratch.bytes < 129
  · have short : b.scratch.bytes < hkdfExpandScratchRequired info := by
      unfold hkdfExpandScratchRequired
      omega
    refine ⟨scratch, _, scratchRun, ?_, ⟨scratchSP, rfl, ?_, pointerScratch⟩, ?_⟩
    · simp only [List.length_append, prologueCount, lenCount, scratchCount]
      decide
    · simp only [expandStatus, hkdfExpand, if_neg large, if_pos (Or.inl short), HkdfExpandResult.status,
        scratchPC, if_pos verySmall]
      exact ⟨trivial, scratchStatus⟩
    · rw [lengthShape, scratch_events, lenPC, if_neg large, firstInfo, firstScratch]
      simp only [preflightEvents, if_neg large, if_pos verySmall]
  have spaceRun := scratchRun.append (expand_scratch_count_fetched base scratch
    (by rw [scratchPC, if_neg verySmall]) (c.code.preserved scratchRun))
  have spaceCount : (runOpsEvents scratchCheck scratch).length = 2 := rfl
  have compareScratch : (scratch.reg 5 - scratch.reg 6).toNat < (scratch.reg 23).toNat ↔
      b.scratch.bytes < hkdfExpandScratchRequired info := by
    have cap : (scratch.reg 5).toNat = b.scratch.bytes := by
      simpa (config := {decide := true}) only [scratch, scratchState, reg_advance, reg_put, if_false, if_true] using capNat
    have limit : scratch.reg 6 = 129#64 := by
      simp (config := {decide := true}) only [scratch, scratchState, reg_advance, reg_put, if_false, if_true]
    rw [limit, sub_room _ 129 (by rw [cap]; omega), cap, infoNat]
    unfold hkdfExpandScratchRequired
    omega
  have spacePC : space.pc = routineAddress base expand +
      (if b.scratch.bytes < hkdfExpandScratchRequired info then 0x1cc#64 else 0x4c#64) := by
    change scratch.pc + BitVec.ofNat 64 (if (scratch.reg 5 - scratch.reg 6).toNat < (scratch.reg 23).toNat then 392 else 8) = _
    simp only [compareScratch, scratchPC, if_neg verySmall, BitVec.add_assoc]
    split <;> rfl
  have spaceSP : space.reg 2 = localStack s := by
    simpa (config := {decide := true}) only [space, checkedState, reg_advance, reg_put, if_false] using scratchSP
  have spaceStatus : space.reg 10 = 1#64 := by
    simpa (config := {decide := true}) only [space, checkedState, reg_advance, reg_put, if_false] using scratchStatus
  by_cases shortScratch : b.scratch.bytes < hkdfExpandScratchRequired info
  · refine ⟨space, _, spaceRun, ?_, ⟨spaceSP, rfl, ?_, pointerSpace⟩, ?_⟩
    · simp only [List.length_append, prologueCount, lenCount, scratchCount, spaceCount]
      decide
    · simp only [expandStatus, hkdfExpand, if_neg large, if_pos (Or.inl shortScratch), HkdfExpandResult.status,
        spacePC, if_pos shortScratch]
      exact ⟨trivial, spaceStatus⟩
    · rw [lengthShape, scratch_events, lenPC, if_neg large, firstInfo, firstScratch, scratch_check_events,
        scratchPC, if_neg verySmall]
      simp only [preflightEvents, if_neg large, if_neg verySmall, if_pos shortScratch]
  have outAddr : space.reg 20 = b.output.base := by
    simpa (config := {decide := true}) only [space, checkedState, scratch, scratchState, reg_advance, reg_put, if_false]
      using firstOutput
  have outRead : (Access.read (space.reg 20) .double).permitted space.mem = true := by
    rw [outAddr]
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    exact ⟨c.outputAligned, (spaceRun.permissions _ _).2 c.outputHeaderRead⟩
  have outNat : (space.mem.read64 (space.reg 20)).toNat = b.output.bytes := by
    rw [outAddr]
    have preserve := c.spill_keeps_word b.output c.valid.output 0 c.data.outputMin c.valid.stackOutput
    change (frame.mem.read64 b.output.base).toNat = _
    simp only [BitVec.add_zero] at preserve
    rw [preserve, c.data.outputBytes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt c.data.outputSize]
  have outputRun := spaceRun.append (expand_output_fetched base space (by rw [spacePC, if_neg shortScratch])
    (c.code.preserved spaceRun) outRead)
  have outputCount : (runOpsEvents outputCode space).length = 3 := rfl
  have outputPC : output.pc = routineAddress base expand + (if b.output.bytes < 24 then 0x1cc#64 else 0x56#64) := by
    change space.pc + BitVec.ofNat 64 (if (space.mem.read64 (space.reg 20)).toNat < 24 then 384 else 10) = _
    rw [outNat, spacePC, if_neg shortScratch, BitVec.add_assoc]
    split <;> rfl
  have outputSP : output.reg 2 = localStack s := by
    simpa (config := {decide := true}) only [output, outputState, reg_advance, reg_put, if_false] using spaceSP
  have outputStatus : output.reg 10 = 1#64 := by
    simpa (config := {decide := true}) only [output, outputState, reg_advance, reg_put, if_false] using spaceStatus
  by_cases tiny : b.output.bytes < 24
  · have short : b.output.bytes < hkdfExpandOutputRequired length := by
      unfold hkdfExpandOutputRequired
      omega
    refine ⟨output, _, outputRun, ?_, ⟨outputSP, rfl, ?_, pointerOutput⟩, ?_⟩
    · simp only [List.length_append, prologueCount, lenCount, scratchCount, spaceCount, outputCount]
      decide
    · simp only [expandStatus, hkdfExpand, if_neg large, if_pos (Or.inr short), HkdfExpandResult.status,
        outputPC, if_pos tiny]
      exact ⟨trivial, outputStatus⟩
    · rw [lengthShape, scratch_events, lenPC, if_neg large, firstInfo, firstScratch, scratch_check_events,
        scratchPC, if_neg verySmall, output_events, spacePC, if_neg shortScratch, outAddr]
      simp only [preflightEvents, if_neg large, if_neg verySmall, if_neg shortScratch, if_pos tiny]
  have all := outputRun.append (expand_output_count_fetched base output (by rw [outputPC, if_neg tiny])
    (c.code.preserved outputRun))
  have count : (runOpsEvents outputCheck output).length = 2 := rfl
  have compareOutput : (output.reg 5 - output.reg 6).toNat < (output.reg 21).toNat ↔
      b.output.bytes < hkdfExpandOutputRequired length := by
    have cap : (output.reg 5).toNat = b.output.bytes := by
      simpa (config := {decide := true}) only [output, outputState, reg_advance, reg_put, if_false, if_true] using outNat
    have limit : output.reg 6 = 24#64 := by
      simp (config := {decide := true}) only [output, outputState, reg_advance, reg_put, if_false, if_true]
    have lenReg : output.reg 21 = BitVec.ofNat 64 length := by
      simpa (config := {decide := true}) only [output, outputState, space, checkedState,
        scratch, scratchState, reg_advance, reg_put, if_false] using firstLength
    rw [limit, sub_room _ 24 (by rw [cap]; omega), cap, lenReg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt c.data.lengthSize]
    unfold hkdfExpandOutputRequired
    omega
  have outPC : out.pc = routineAddress base expand +
      (if b.output.bytes < hkdfExpandOutputRequired length then 0x1cc#64 else 0x5e#64) := by
    change output.pc + BitVec.ofNat 64 (if (output.reg 5 - output.reg 6).toNat < (output.reg 21).toNat then 374 else 8) = _
    simp only [compareOutput, outputPC, if_neg tiny, BitVec.add_assoc]
    split <;> rfl
  have outSP : out.reg 2 = localStack s := by
    simpa (config := {decide := true}) only [out, checkedState, reg_advance, reg_put, if_false] using outputSP
  refine ⟨out, _, all, ?_, ⟨outSP, rfl, ?_, pointerEnd⟩, ?_⟩
  · simp only [List.length_append, prologueCount, lenCount, scratchCount, spaceCount, outputCount, count]
    decide
  · by_cases short : b.output.bytes < hkdfExpandOutputRequired length
    · simp only [expandStatus, hkdfExpand, if_neg large, if_pos (Or.inr short), HkdfExpandResult.status,
        outPC, if_pos short]
      refine ⟨trivial, ?_⟩
      simpa (config := {decide := true}) only [out, checkedState, reg_advance, reg_put, if_false] using outputStatus
    · have pass : ¬ (b.scratch.bytes < hkdfExpandScratchRequired info ∨ b.output.bytes < hkdfExpandOutputRequired length) :=
        fun h => h.elim shortScratch short
      have reg (r : Reg) (nonzero : r ≠ 0) (no5 : r ≠ 5) (no6 : r ≠ 6)
          (no10 : r ≠ 10) (no23 : r ≠ 23) : out.reg r = checked.reg r := by
        simp only [out, checkedState, output, outputState, space, scratch, scratchState, reg_advance,
          reg_put, if_neg nonzero, if_neg no5, if_neg no6, if_neg no10, if_neg no23]
      have args : Parameters b out length :=
        ⟨(reg 9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans firstKey,
          (reg 18 (by decide) (by decide) (by decide) (by decide) (by decide)).trans firstInfo,
          (reg 19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans firstScratch,
          (reg 20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans firstOutput,
          (reg 21 (by decide) (by decide) (by decide) (by decide) (by decide)).trans firstLength⟩
      have n : out.reg 23 = BitVec.ofNat 64 info.bytes.size := by
        simpa (config := {decide := true}) only [out, checkedState, output, outputState, space,
          scratch, scratchState, reg_advance, reg_put, if_false, if_true] using infoWord
      simp only [expandStatus, hkdfExpand, if_neg large, if_neg pass, HkdfExpandResult.status, outPC, if_neg short]
      exact ⟨trivial, args, n⟩
  · rw [lengthShape, scratch_events, lenPC, if_neg large, firstInfo, firstScratch, scratch_check_events,
      scratchPC, if_neg verySmall, output_events, spacePC, if_neg shortScratch, outAddr, output_check_events,
      outputPC, if_neg tiny]
    simp only [preflightEvents, if_neg large, if_neg verySmall, if_neg shortScratch, if_neg tiny]

theorem ExpandCall.preflight {base s b prk info length} (c : ExpandCall base s b prk info length) :
    ∃ out events, ProgramExecution base s events out ∧ events.length ≤ 35 ∧
      Preflight base b s out prk info length := by
  obtain ⟨t, events, ran, bound, checked, _⟩ := c.preflight_with_events
  exact ⟨t, events, ran, bound, checked⟩

end Crypto.HKDFSHA256.RISCV64
