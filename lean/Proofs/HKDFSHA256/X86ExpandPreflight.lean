import Proofs.HMACSHA256.X86FrameTrace
import Proofs.HKDFSHA256.X86ExpandGuard
import Proofs.HKDFSHA256.ExpandContract

namespace Crypto.HKDFSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion stackRegion_slice)
open Crypto.HMACSHA256.X86_64 (routineAddress LinkedExecution ReadWord WriteWord savedBase enteredFrame
  HmacRoutine frame_saved_outside entered_frame_register
  shaAddress key finish rangeEvents saveCode entered_frame_live entered_frame_direction entered_frame_stack
  entered_frame_pc staticEvents frameEnterEvents frame_prologue_events)

set_option maxRecDepth 8192
set_option maxHeartbeats 8200000

def expandBuffersWith (extra : Nat) (s : Cpu) (prkExtent infoExtent scratchCapacity outputCapacity : Nat) : ExpandBuffers :=
  ⟨⟨s.regs.get .rdi, prkExtent⟩, ⟨s.regs.get .rsi, infoExtent⟩, s.regs.get .rdx,
    ⟨s.regs.get .rcx, scratchCapacity⟩, ⟨s.regs.get .r8, outputCapacity⟩,
    ⟨s.regs.get .rsp - BitVec.ofNat 64 (extra + 160), extra + 168⟩⟩

abbrev expandBuffers := expandBuffersWith 696

def expandImage (base : Val) : Region := ⟨routineAddress base expand, expand.image.size⟩

def expandCode (base p : Val) : Prop :=
  (expandImage base).Contains p ∨ (⟨routineAddress base key, key.image.size⟩ : Region).Contains p ∨
    (⟨routineAddress base finish, finish.image.size⟩ : Region).Contains p ∨
    (imageRegion (shaAddress base)).Contains p

def localStack (s : Cpu) : Val := s.regs.get .rsp - 152#64

def savedFrame (s : Cpu) : Region := ⟨savedBase s, 48⟩

def returnSlot (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩

structure ExpandLocalCall (base : Val) (au : Authority) (s : Cpu) (b : ExpandBuffers) (prk info : ByteList)
    (length extra : Nat) (textRegion : Val → Prop) : Prop where
  buffers : b = expandBuffersWith extra s b.prk.bytes b.info.bytes b.scratch.bytes b.output.bytes
  data : ExpandData b (byteView s.mem) prk info length
  valid : b.Valid textRegion
  stackAvailable : extra + 160 ≤ (s.regs.get .rsp).toNat
  stackAligned : (s.regs.get .rsp).toNat % 16 = 8
  prkAligned : b.prk.base.toNat % 8 = 0
  infoAligned : b.info.base.toNat % 8 = 0
  lengthAligned : b.length.toNat % 8 = 0
  scratchAligned : b.scratch.base.toNat % 8 = 0
  outputAligned : b.output.base.toNat % 8 = 0
  pc : s.rip = routineAddress base expand
  live : s.ms = none
  direction : s.flags.df = false
  returnTarget : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  loaded : expand.Loaded (routineAddress base expand) s.mem.read
  text : ExpandTextRights base au
  canonicalBuffers : ∀ p, (b.scope textRegion).protected p → canonical p = true
  readablePrk : ∀ p, b.prk.Contains p → au.readable p
  readableInfo : ∀ p, b.info.Contains p → au.readable p
  readableLength : ReadWord au b.length
  readableScratch : ∀ p, b.scratch.Contains p → au.readable p
  writableScratch : ∀ p, b.scratch.Contains p → au.writable p
  readableOutputSize : ReadWord au b.output.base
  writableOutput : ∀ p, b.output.Contains p → au.writable p
  readableStack : ∀ p, b.stack.Contains p → au.readable p
  writableStack : ∀ p, b.stack.Contains p → ¬ (returnSlot s).Contains p → au.writable p
  noWriteReturn : ∀ p, (returnSlot s).Contains p → ¬ au.writable p

structure ExpandCall (base : Val) (au : Authority) (s : Cpu) (b : ExpandBuffers) (prk info : ByteList)
    (length : Nat) extends ExpandLocalCall base au s b prk info length 696 (expandCode base) : Prop where
  keyLoaded : key.Loaded (routineAddress base key) s.mem.read
  finishLoaded : finish.Loaded (routineAddress base finish) s.mem.read
  shaLoaded : ImageLoaded (shaAddress base) s.mem
  keyValid : (⟨routineAddress base key, key.image.size⟩ : Region).Valid
  finishValid : (⟨routineAddress base finish, finish.image.size⟩ : Region).Valid
  shaValid : (imageRegion (shaAddress base)).Valid
  keyText : ∀ i < key.image.size, au.executable (routineAddress base key + BitVec.ofNat 64 i) ∧
    ¬ au.writable (routineAddress base key + BitVec.ofNat 64 i)
  finishText : ∀ i < finish.image.size, au.executable (routineAddress base finish + BitVec.ofNat 64 i) ∧
    ¬ au.writable (routineAddress base finish + BitVec.ofNat 64 i)
  shaText : ∀ i < codeEnd, au.executable (shaAddress base + BitVec.ofNat 64 i)
  shaRead : ∀ p, (imageRegion (shaAddress base)).Contains p → au.readable p
  shaReadOnly : ∀ p, (imageRegion (shaAddress base)).Contains p → ¬ au.writable p

def expandStatus (b : ExpandBuffers) (prk info : ByteList) (length : Nat) : Nat :=
  (hkdfExpand prk info length b.scratch.bytes b.output.bytes).status

theorem ExpandLocalCall.stack_eq {base au s b prk info length} (c : ExpandLocalCall base au s b prk info length extra textRegion) :
    b.stack = ⟨s.regs.get .rsp - BitVec.ofNat 64 (extra + 160), (extra + 168)⟩ := congrArg ExpandBuffers.stack c.buffers

theorem ExpandLocalCall.stack_bytes {base au s b prk info length} (c : ExpandLocalCall base au s b prk info length extra textRegion) :
    b.stack.bytes = (extra + 168) := congrArg Region.bytes c.stack_eq

theorem ExpandLocalCall.stack_slice {base au s b prk info length} (c : ExpandLocalCall base au s b prk info length extra textRegion)
    (off size : Nat) (fits : off ≤ (extra + 160)) :
    regionSlice b.stack off size = ⟨s.regs.get .rsp - BitVec.ofNat 64 ((extra + 160) - off), size⟩ := by
  have exactSize := stackRegion_slice (s.regs.get .rsp) (extra + 160) off size fits
  rw [c.stack_eq]
  change (⟨s.regs.get .rsp - BitVec.ofNat 64 (extra + 160) + BitVec.ofNat 64 off, size⟩ : Region) = _
  exact exactSize

theorem ExpandLocalCall.top_slice {base au s b prk info length extra textRegion}
    (c : ExpandLocalCall base au s b prk info length extra textRegion)
    (off size : Nat) (within : off ≤ 160) :
    regionSlice b.stack (extra + off) size = ⟨s.regs.get .rsp - BitVec.ofNat 64 (160 - off), size⟩ := by
  rw [c.stack_slice _ _ (by first | decide | omega), show extra + 160 - (extra + off) = 160 - off by omega]

theorem ExpandLocalCall.saved_slice {base au s b prk info length} (c : ExpandLocalCall base au s b prk info length extra textRegion) :
    savedFrame s = regionSlice b.stack (extra + 112) 48 :=
  ((c.top_slice 112 48 (by decide))).symm

theorem ExpandLocalCall.return_slice {base au s b prk info length} (c : ExpandLocalCall base au s b prk info length extra textRegion) :
    returnSlot s = regionSlice b.stack (extra + 160) 8 := by
  rw [c.stack_slice (extra + 160) 8 (by first | decide | omega)]
  simp [returnSlot]

theorem ExpandLocalCall.saved_valid {base au s b prk info length} (c : ExpandLocalCall base au s b prk info length extra textRegion) :
    (savedFrame s).Valid := by
  rw [c.saved_slice]
  exact regionSlice_valid _ _ _ c.valid.stack (c.stack_bytes.symm ▸ (by omega : (extra + 112) + 48 ≤ (extra + 168)))

theorem ExpandLocalCall.saved_inside {base au s b prk info length} (c : ExpandLocalCall base au s b prk info length extra textRegion)
    (p : Val) (on : (savedFrame s).Contains p) : b.stack.Contains p := by
  rw [c.saved_slice] at on
  exact regionSlice_inside _ _ _ c.valid.stack (c.stack_bytes.symm ▸ (by omega : (extra + 112) + 48 ≤ (extra + 168))) p on

theorem ExpandLocalCall.prologue {base au s b prk info length} (c : ExpandLocalCall base au s b prk info length extra textRegion) :
    LinkedExecution base au s (rangeEvents (saveCode .hkdfExpand) s) (enteredFrame .hkdfExpand s) := by
  refine expand_prologue_fetched base au s c.pc c.live c.direction c.loaded c.text ?_
  intro i hi
  let p := savedBase s + BitVec.ofNat 64 i
  have on : (savedFrame s).Contains p := caller_region_contains_offset _ c.saved_valid i hi
  have stack := c.saved_inside p on
  have away : ¬ (returnSlot s).Contains p := by
    rw [c.return_slice]
    intro r
    exact Crypto.HMACSHA256.regionSlices_disjoint _ (extra + 112) 48 (extra + 160) 8 c.valid.stack (by first | decide | omega)
      (c.stack_bytes.symm ▸ le_refl (extra + 168)) p ⟨c.saved_slice ▸ on, r⟩
  exact ⟨c.canonicalBuffers p (.inr (.inr (.inr stack))), c.writableStack p stack away⟩

theorem ExpandLocalCall.frame_word {base au s b prk info length} (c : ExpandLocalCall base au s b prk info length extra textRegion)
    (r : Region) (valid : r.Valid) (offset : Nat) (fits : offset + 8 ≤ r.bytes)
    (apart : b.stack.Disjoint r) :
    (enteredFrame .hkdfExpand s).mem.readSize .q (r.base + BitVec.ofNat 64 offset) =
      s.mem.readSize .q (r.base + BitVec.ofNat 64 offset) := by
  apply X86.Mem.readN_congr
  intro i hi
  change i < 8 at hi
  apply frame_saved_outside
  apply caller_outside_delta (savedFrame s) c.saved_valid
  intro on
  apply apart _ ⟨c.saved_inside _ on, ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by first | decide | omega)

structure Parameters (b : ExpandBuffers) (s : Cpu) (length : Nat) : Prop where
  prk : s.regs.get .rdi = b.prk.base
  info : s.regs.get .rbp = b.info.base
  scratch : s.regs.get .r12 = b.scratch.base
  output : s.regs.get .r13 = b.output.base
  length : s.regs.get .r14 = BitVec.ofNat 64 length

structure Preflight (base : Val) (b : ExpandBuffers) (s out : Cpu) (prk info : ByteList) (length : Nat) : Prop where
  sp : out.regs.get .rsp = localStack s
  memory : out.mem = (enteredFrame .hkdfExpand s).mem
  live : out.ms = none
  direction : out.flags.df = false
  next : match expandStatus b prk info length with
    | 0 => out.rip = routineAddress base expand + 0x66#64 ∧ Parameters b out length ∧
        out.regs.get .rbx = BitVec.ofNat 64 info.bytes.size
    | result + 1 => out.rip = routineAddress base expand + 0x1d0#64 ∧
        out.regs.get .rax = BitVec.ofNat 64 (result + 1)

private theorem toNat_sub_of_room (cap : Nat) (v : Val) (enough : cap ≤ v.toNat) :
    (v - BitVec.ofNat 64 cap).toNat = v.toNat - cap := by
  have limit := v.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)]
  omega

private theorem ExpandLocalCall.length_header {base au s b prk info length} (c : ExpandLocalCall base au s b prk info length extra textRegion) :
    (enteredFrame .hkdfExpand s).mem.readSize .q b.length = BitVec.ofNat 64 length := by
  have eq := c.frame_word b.lengthRegion c.valid.length 0 (by change 8 ≤ 8; decide) c.valid.stackInput.2.2
  change (enteredFrame .hkdfExpand s).mem.readSize .q (b.length + 0#64) =
    s.mem.readSize .q (b.length + 0#64) at eq
  rw [BitVec.add_zero] at eq
  exact eq.trans ((byteView_read64 s.mem b.length).trans c.data.lengthBytes)

private theorem ExpandLocalCall.scratch_header {base au s b prk info length} (c : ExpandLocalCall base au s b prk info length extra textRegion) :
    (enteredFrame .hkdfExpand s).mem.readSize .q b.scratch.base = BitVec.ofNat 64 b.scratch.bytes := by
  have eq := c.frame_word b.scratch c.valid.scratch 0 c.data.scratchMin c.valid.stackScratch
  rw [show BitVec.ofNat 64 0 = (0#64 : Val) from rfl, BitVec.add_zero] at eq
  exact eq.trans ((byteView_read64 s.mem _).trans c.data.scratchBytes)

private theorem ExpandLocalCall.output_header {base au s b prk info length} (c : ExpandLocalCall base au s b prk info length extra textRegion) :
    (enteredFrame .hkdfExpand s).mem.readSize .q b.output.base = BitVec.ofNat 64 b.output.bytes := by
  have eq := c.frame_word b.output c.valid.output 0 c.data.outputMin c.valid.stackOutput
  rw [show BitVec.ofNat 64 0 = (0#64 : Val) from rfl, BitVec.add_zero] at eq
  exact eq.trans ((byteView_read64 s.mem _).trans c.data.outputBytes)

private theorem ExpandLocalCall.info_header {base au s b prk info length} (c : ExpandLocalCall base au s b prk info length extra textRegion) :
    (enteredFrame .hkdfExpand s).mem.readSize .q (b.info.base + 16#64) =
      BitVec.ofNat 64 info.bytes.size := by
  have fits : 16 + 8 ≤ b.info.bytes := by
    have header := c.data.infoLayout.1
    have size := c.data.infoLayout.2.2.1
    have extent := c.data.infoFits
    omega
  exact (c.frame_word b.info c.valid.info 16 fits c.valid.stackInput.2.1).trans
    ((byteView_read64 s.mem _).trans c.data.infoBytes.count)

private theorem ExpandLocalCall.info_header_rights {base au s b prk info length} (c : ExpandLocalCall base au s b prk info length extra textRegion) :
    ReadWord au (b.info.base + 16#64) := by
  intro i hi
  have fits : 16 + 8 ≤ b.info.bytes := by
    have header := c.data.infoLayout.1
    have size := c.data.infoLayout.2.2.1
    have extent := c.data.infoFits
    omega
  have on : b.info.Contains (b.info.base + 16#64 + BitVec.ofNat 64 i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.valid.info _ (by first | decide | omega)
  exact ⟨c.canonicalBuffers _ (.inl (.inr (.inr (.inl on)))), c.readableInfo _ on⟩

private theorem ExpandLocalCall.scratch_header_rights {base au s b prk info length} (c : ExpandLocalCall base au s b prk info length extra textRegion) :
    ReadWord au b.scratch.base := by
  intro i hi
  have on := caller_region_contains_offset _ c.valid.scratch i (hi.trans_le c.data.scratchMin)
  exact ⟨c.canonicalBuffers _ (.inr (.inl on)), c.readableScratch _ on⟩

private theorem range_length (code : List Instr) (s : Cpu) :
    (rangeEvents code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [rangeEvents, List.length_cons, ih]

def lengthTrace (base : Val) (b : ExpandBuffers) (sp : Val) : List Event :=
  frameEnterEvents .hkdfExpand (routineAddress base expand) sp ++
    staticEvents (routineAddress base expand + 0xe#64) lengthCode [[⟨false, b.length, 8⟩], [], [], []]

def scratchTrace (base : Val) (b : ExpandBuffers) (sp : Val) : List Event :=
  lengthTrace base b sp ++ staticEvents (routineAddress base expand + 0x23#64) scratchCode
    [[], [], [], [], [⟨false, b.info.base + 16#64, 8⟩], [⟨false, b.scratch.base, 8⟩], [], []]

def spaceTrace (base : Val) (b : ExpandBuffers) (sp : Val) : List Event :=
  scratchTrace base b sp ++ staticEvents (routineAddress base expand + 0x46#64) scratchCheck [[], []]

def capacityTrace (base : Val) (b : ExpandBuffers) (sp : Val) : List Event :=
  spaceTrace base b sp ++ staticEvents (routineAddress base expand + 0x4f#64) outputCode
    [[⟨false, b.output.base, 8⟩], [], []]

def preflightEvents (base : Val) (b : ExpandBuffers) (sp : Val) (infoBytes length : Nat) : List Event :=
  if hkdfMaxLength < length then lengthTrace base b sp
  else if b.scratch.bytes < 129 then scratchTrace base b sp
  else if b.scratch.bytes < 129 + infoBytes then spaceTrace base b sp
  else if b.output.bytes < 24 then capacityTrace base b sp
  else capacityTrace base b sp ++ staticEvents (routineAddress base expand + 0x5d#64) outputCheck [[], []]

private theorem rejected {base au s b prk info len t events}
    (run : LinkedExecution base au s events t) (count : events.length ≤ 26)
    (stack : t.regs.get .rsp = localStack s) (memory : t.mem = (enteredFrame .hkdfExpand s).mem)
    (live : t.ms = none) (df : t.flags.df = false)
    (pc : t.rip = routineAddress base expand + 0x1d0#64)
    {status : Nat} (result : expandStatus b prk info len = status + 1)
    (code : t.regs.get .rax = BitVec.ofNat 64 (status + 1))
    (shape : events = preflightEvents base b (s.regs.get .rsp) info.bytes.size len) :
    ∃ out trace, LinkedExecution base au s trace out ∧ trace.length ≤ 26 ∧
      Preflight base b s out prk info len ∧ trace = preflightEvents base b (s.regs.get .rsp) info.bytes.size len := by
  refine ⟨t, events, run, count, ⟨stack, memory, live, df, ?_⟩, shape⟩
  rw [result]
  exact ⟨pc, code⟩

private structure ScratchPassed (base : Val) (b : ExpandBuffers) (s next : Cpu) (info : ByteList)
    (length : Nat) : Prop where
  pc : next.rip = routineAddress base expand + 0x4f#64
  sp : next.regs.get .rsp = localStack s
  memory : next.mem = (enteredFrame .hkdfExpand s).mem
  live : next.ms = none
  df : next.flags.df = false
  status : next.regs.get .rax = 1#64
  params : Parameters b next length
  infoCount : next.regs.get .rbx = BitVec.ofNat 64 info.bytes.size
  lengthRoom : ¬ hkdfMaxLength < length
  scratchRoom : ¬ b.scratch.bytes < hkdfExpandScratchRequired info

private structure LengthPassed (base : Val) (s next : Cpu) (length : Nat) : Prop where
  pc : next.rip = routineAddress base expand + 0x23#64
  sp : next.regs.get .rsp = localStack s
  memory : next.mem = (enteredFrame .hkdfExpand s).mem
  live : next.ms = none
  df : next.flags.df = false
  lengthValue : next.regs.get .r14 = BitVec.ofNat 64 length
  regs : ∀ r : GPR, r ≠ .r14 → r ≠ .rax → r ≠ .rsp → next.regs.get r = s.regs.get r
  lengthRoom : ¬ hkdfMaxLength < length

private structure ScratchMinimumPassed (base : Val) (s next : Cpu) (b : ExpandBuffers)
    (info : ByteList) (length : Nat) : Prop where
  pc : next.rip = routineAddress base expand + 0x46#64
  sp : next.regs.get .rsp = localStack s
  memory : next.mem = (enteredFrame .hkdfExpand s).mem
  live : next.ms = none
  df : next.flags.df = false
  status : next.regs.get .rax = 1#64
  params : Parameters b next length
  infoCount : next.regs.get .rbx = BitVec.ofNat 64 info.bytes.size
  roomValue : (next.regs.get .rcx).toNat = b.scratch.bytes - 129
  lengthRoom : ¬ hkdfMaxLength < length
  scratchMin : 129 ≤ b.scratch.bytes

private theorem ExpandLocalCall.length_guard {base au s b prk info length} (c : ExpandLocalCall base au s b prk info length extra textRegion) :
    (∃ out events, LinkedExecution base au s events out ∧ events.length ≤ 26 ∧ Preflight base b s out prk info length ∧ events = preflightEvents base b (s.regs.get .rsp) info.bytes.size length) ∨
      ∃ next events, LinkedExecution base au s events next ∧ events.length ≤ 11 ∧
        LengthPassed base s next length ∧ events = lengthTrace base b (s.regs.get .rsp) := by
  let frame := enteredFrame .hkdfExpand s
  let checked := lengthState frame
  have frameLive : frame.ms = none := (entered_frame_live .hkdfExpand s).trans c.live
  have frameDF : frame.flags.df = false := (entered_frame_direction .hkdfExpand s).trans c.direction
  have framePC : frame.rip = routineAddress base expand + 0xe#64 := by rw [entered_frame_pc, c.pc]; rfl
  have frameSP : frame.regs.get .rsp = localStack s := by
    rw [entered_frame_stack, BitVec.sub_sub]
    rfl
  have arg (r : GPR) (away : r ≠ .rsp) : frame.regs.get r = s.regs.get r :=
    entered_frame_register .hkdfExpand s r away
  have lengthPtr : frame.regs.get .rdx = b.length :=
    (arg .rdx (by first | decide | omega)).trans (congrArg ExpandBuffers.length c.buffers).symm
  have lengthAt : checked.regs.get .r14 = BitVec.ofNat 64 length := by
    simp (config := {decide := true}) only [checked, lengthState, Regs.get_set_ne, Regs.get_set_same]
    rw [lengthPtr]
    exact c.length_header
  have lengthNat : (frame.mem.readSize .q (frame.regs.get .rdx)).toNat = length := by
    rw [lengthPtr, c.length_header, BitVec.toNat_ofNat, Nat.mod_eq_of_lt c.data.lengthSize]
  have front := c.prologue.append (expand_length_fetched frame framePC frameLive frameDF c.text
    (c.prologue.keeps_routine expand c.loaded (fun i hi => (c.text i hi).2.2)) (lengthPtr.symm ▸ c.readableLength))
  have lenPC : checked.rip = routineAddress base expand +
      (if hkdfMaxLength < length then 0x1d0#64 else 0x23#64) := by
    change frame.rip + (if 8160 < (frame.mem.readSize .q (frame.regs.get .rdx)).toNat then 450#64 else 21#64) = _
    rw [framePC, lengthNat, BitVec.add_assoc]
    change _ = routineAddress base expand + (if 8160 < length then _ else _)
    split <;> rfl
  have savedSP : checked.regs.get .rsp = localStack s := by
    simpa (config := {decide := true}) only [checked, lengthState, Regs.get_set_ne] using frameSP
  have trace :
      rangeEvents (saveCode .hkdfExpand) s ++ rangeEvents lengthCode frame = lengthTrace base b (s.regs.get .rsp) := by
    rw [frame_prologue_events .hkdfExpand s c.live, length_events frame frameLive, c.pc, framePC, lengthPtr]
    rfl
  by_cases large : hkdfMaxLength < length
  · apply Or.inl
    refine rejected (status := 1) (t := checked) front (by simp only [List.length_append, range_length]; decide) savedSP rfl frameLive frameDF (by rw [lenPC, if_pos large]) ?_ ?_ ?_
    · simp [expandStatus, hkdfExpand, large, HkdfExpandResult.status]
    · simp (config := {decide := true}) [checked, lengthState, Regs.get_set_same]
    · simpa only [preflightEvents, if_pos large] using trace
  have regFirst (r : GPR) (not14 : r ≠ .r14) (notA : r ≠ .rax) (notSP : r ≠ .rsp) :
      checked.regs.get r = s.regs.get r := by
    simpa only [checked, lengthState, Regs.get_set_ne _ _ _ _ (Ne.symm notA),
      Regs.get_set_ne _ _ _ _ (Ne.symm not14)] using arg r notSP
  exact .inr ⟨checked, _, front, by simp only [List.length_append, range_length]; decide,
    ⟨by rw [lenPC, if_neg large], savedSP, rfl, frameLive, frameDF, lengthAt, regFirst, large⟩, trace⟩

private theorem ExpandLocalCall.scratch_minimum {base au s b prk info length}
    (c : ExpandLocalCall base au s b prk info length extra textRegion) :
    (∃ out events, LinkedExecution base au s events out ∧ events.length ≤ 26 ∧ Preflight base b s out prk info length ∧ events = preflightEvents base b (s.regs.get .rsp) info.bytes.size length) ∨
      ∃ next events, LinkedExecution base au s events next ∧ events.length ≤ 19 ∧
        ScratchMinimumPassed base s next b info length ∧ events = scratchTrace base b (s.regs.get .rsp) := by
  rcases c.length_guard with bad | ⟨checked, events, front, count, passed, shape⟩
  · exact .inl bad
  let scratch := scratchState checked
  have large := passed.lengthRoom
  have keyPtr : checked.regs.get .rdi = b.prk.base :=
    (passed.regs .rdi (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)).trans (congrArg (·.prk.base) c.buffers).symm
  have infoPtr : checked.regs.get .rsi = b.info.base :=
    (passed.regs .rsi (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)).trans (congrArg (·.info.base) c.buffers).symm
  have scratchPtr : checked.regs.get .rcx = b.scratch.base :=
    (passed.regs .rcx (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)).trans (congrArg (·.scratch.base) c.buffers).symm
  have outputPtr : checked.regs.get .r8 = b.output.base :=
    (passed.regs .r8 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)).trans (congrArg (·.output.base) c.buffers).symm
  have scratchRun := front.append (expand_scratch_fetched checked passed.pc
    passed.live passed.df c.text (front.keeps_routine expand c.loaded (fun i hi => (c.text i hi).2.2))
    (scratchPtr.symm ▸ c.scratch_header_rights)
    ((congrArg (· + 16#64) infoPtr).symm ▸ c.info_header_rights))
  have scratchWord : checked.mem.readSize .q (checked.regs.get .rcx) = BitVec.ofNat 64 b.scratch.bytes := by
    rw [scratchPtr]
    rw [passed.memory]
    exact c.scratch_header
  have scratchNat : (checked.mem.readSize .q (checked.regs.get .rcx)).toNat = b.scratch.bytes := by
    rw [scratchWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt c.data.scratchSize]
  have scratchPC : scratch.rip = routineAddress base expand +
      (if b.scratch.bytes < 129 then 0x1d0#64 else 0x46#64) := by
    change checked.rip + (if (checked.mem.readSize .q (checked.regs.get .rcx)).toNat < 129 then 429#64 else 35#64) = _
    rw [scratchNat, passed.pc, BitVec.add_assoc]
    split <;> rfl
  have scratchSP : scratch.regs.get .rsp = localStack s := by
    simpa (config := {decide := true}) only [scratch, scratchState, Regs.get_set_ne] using passed.sp
  have scratchStatus : scratch.regs.get .rax = 1#64 := by
    simp (config := {decide := true}) only [scratch, scratchState, Regs.get_set_ne, Regs.get_set_same]
  have scratchLive : scratch.ms = none := passed.live
  have scratchDF : scratch.flags.df = false := passed.df
  have trace : events ++ rangeEvents scratchCode checked = scratchTrace base b (s.regs.get .rsp) := by
    rw [shape, scratch_events checked passed.live, passed.pc, infoPtr, scratchPtr]
    rfl
  by_cases tinyScratch : b.scratch.bytes < 129
  · have short : b.scratch.bytes < hkdfExpandScratchRequired info := by unfold hkdfExpandScratchRequired; omega
    apply Or.inl
    refine rejected (status := 0) (t := scratch) scratchRun (by simp only [List.length_append, range_length, scratchCode, List.length_cons, List.length_nil]; omega) scratchSP passed.memory scratchLive scratchDF
      (by rw [scratchPC, if_pos tinyScratch]) ?_ scratchStatus ?_
    · have fail : b.scratch.bytes < hkdfExpandScratchRequired info ∨ b.output.bytes < hkdfExpandOutputRequired length := .inl short
      simp only [expandStatus, hkdfExpand, if_neg large, if_pos fail, HkdfExpandResult.status]
    · simpa only [preflightEvents, if_neg large, if_pos tinyScratch] using trace
  have scratchLength : scratch.regs.get .rbx = BitVec.ofNat 64 info.bytes.size := by
    simp (config := {decide := true}) only [scratch, scratchState, Regs.get_set_ne, Regs.get_set_same]
    rw [infoPtr]
    rw [passed.memory]
    exact c.info_header
  have roomValue : (scratch.regs.get .rcx).toNat = b.scratch.bytes - 129 := by
    change ((checked.mem.readSize .q (checked.regs.get .rcx)) - 129#64).toNat = _
    rw [toNat_sub_of_room 129 _ (by rw [scratchNat]; omega), scratchNat]
  have valid : Parameters b scratch length := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (config := {decide := true}) only [scratch, scratchState, Regs.get_set_ne, Regs.get_set_same]
    · exact keyPtr
    · exact infoPtr
    · exact scratchPtr
    · exact outputPtr
    · exact passed.lengthValue
  have observed : (events ++ rangeEvents scratchCode checked).length ≤ 19 := by
    simp only [List.length_append, range_length, scratchCode, List.length_cons, List.length_nil]
    omega
  exact .inr ⟨scratch, _, scratchRun, observed,
    ⟨by rw [scratchPC, if_neg tinyScratch], scratchSP, passed.memory, scratchLive, scratchDF, scratchStatus,
      valid, scratchLength, roomValue, large, Nat.le_of_not_gt tinyScratch⟩, trace⟩

private theorem ExpandLocalCall.scratch_guard {base au s b prk info length} (c : ExpandLocalCall base au s b prk info length extra textRegion) :
    (∃ out events, LinkedExecution base au s events out ∧ events.length ≤ 26 ∧ Preflight base b s out prk info length ∧ events = preflightEvents base b (s.regs.get .rsp) info.bytes.size length) ∨
      ∃ space events, LinkedExecution base au s events space ∧ events.length ≤ 21 ∧
        ScratchPassed base b s space info length ∧ events = spaceTrace base b (s.regs.get .rsp) := by
  rcases c.scratch_minimum with bad | ⟨scratch, events, scratchRun, count, passed, shape⟩
  · exact .inl bad
  let space := countState scratch .rbx 394
  have large := passed.lengthRoom
  have inputSize : info.bytes.size < 2 ^ 64 := by have := c.data.infoLength; omega
  have spacePassed : (scratch.regs.get .rcx).toNat < (scratch.regs.get .rbx).toNat ↔
      b.scratch.bytes < hkdfExpandScratchRequired info := by
    rw [passed.roomValue, passed.infoCount, BitVec.toNat_ofNat, Nat.mod_eq_of_lt inputSize]
    have minimum := passed.scratchMin
    unfold hkdfExpandScratchRequired
    omega
  have spaceRun := scratchRun.append (expand_scratch_count_fetched scratch passed.pc
    passed.live passed.df c.text (scratchRun.keeps_routine expand c.loaded (fun i hi => (c.text i hi).2.2)))
  have spacePC : space.rip = routineAddress base expand +
      (if b.scratch.bytes < hkdfExpandScratchRequired info then 0x1d0#64 else 0x4f#64) := by
    simp only [space, countState, spacePassed, passed.pc, BitVec.add_assoc]
    split <;> rfl
  have spaceSP : space.regs.get .rsp = localStack s := passed.sp
  have spaceLive : space.ms = none := passed.live
  have spaceDF : space.flags.df = false := passed.df
  have spaceStatus : space.regs.get .rax = 1#64 := passed.status
  have trace : events ++ rangeEvents scratchCheck scratch = spaceTrace base b (s.regs.get .rsp) := by
    rw [shape]
    have h := count_check_events scratch .rbx 385#64 passed.live
    change rangeEvents scratchCheck scratch = staticEvents scratch.rip scratchCheck [[], []] at h
    rw [h, passed.pc]
    rfl
  by_cases shortScratch : b.scratch.bytes < hkdfExpandScratchRequired info
  · apply Or.inl
    refine rejected (status := 0) (t := space) spaceRun (by simp only [List.length_append, range_length, scratchCheck, List.length_cons, List.length_nil]; omega) spaceSP passed.memory spaceLive spaceDF
      (by rw [spacePC, if_pos shortScratch]) ?_ spaceStatus ?_
    · have fail : b.scratch.bytes < hkdfExpandScratchRequired info ∨ b.output.bytes < hkdfExpandOutputRequired length := .inl shortScratch
      simp only [expandStatus, hkdfExpand, if_neg large, if_pos fail, HkdfExpandResult.status]
    · simpa only [preflightEvents, if_neg large, if_neg (Nat.not_lt.mpr passed.scratchMin),
        if_pos (show b.scratch.bytes < 129 + info.bytes.size from shortScratch)] using trace
  have params : Parameters b space length := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (config := {decide := true}) only [space, countState, Regs.get_set_ne, Regs.get_set_same]
    · exact passed.params.prk
    · exact passed.params.info
    · exact passed.params.scratch
    · exact passed.params.output
    · exact passed.params.length
  refine Or.inr ⟨space, _, spaceRun, by simp only [List.length_append, range_length, scratchCheck, List.length_cons, List.length_nil]; omega,
    ⟨by rw [spacePC, if_neg shortScratch], spaceSP, passed.memory, spaceLive, spaceDF, spaceStatus, params, ?_, large, shortScratch⟩, trace⟩
  exact passed.infoCount

theorem ExpandLocalCall.preflight_with_events {base au s b prk info length} (c : ExpandLocalCall base au s b prk info length extra textRegion) :
    ∃ out events, LinkedExecution base au s events out ∧ events.length ≤ 26 ∧
      Preflight base b s out prk info length ∧ events = preflightEvents base b (s.regs.get .rsp) info.bytes.size length := by
  rcases c.scratch_guard with fail | ⟨space, events, spaceRun, steps, passed, shape⟩
  · exact fail
  let output := outputState space
  let out := countState output .r14 371
  have atOutput := passed.params.output
  have large := passed.lengthRoom
  have shortScratch := passed.scratchRoom
  have scratchFits : ¬ b.scratch.bytes < 129 + info.bytes.size := shortScratch
  have outCap : (space.mem.readSize .q (space.regs.get .r13)).toNat = b.output.bytes := by
    rw [atOutput]
    rw [passed.memory, c.output_header, BitVec.toNat_ofNat, Nat.mod_eq_of_lt c.data.outputSize]
  have outputPC : output.rip = routineAddress base expand +
      (if b.output.bytes < 24 then 0x1d0#64 else 0x5d#64) := by
    change space.rip + (if (space.mem.readSize .q (space.regs.get .r13)).toNat < 24 then 385#64 else 14#64) = _
    rw [outCap, passed.pc, BitVec.add_assoc]
    split <;> rfl
  have outputRun := spaceRun.append (expand_output_fetched space (by rw [passed.pc])
    passed.live passed.df c.text
    (spaceRun.keeps_routine expand c.loaded (fun i hi => (c.text i hi).2.2)) (atOutput.symm ▸ c.readableOutputSize))
  have outputSP : output.regs.get .rsp = localStack s := by
    simpa (config := {decide := true}) only [output, outputState, Regs.get_set_ne] using passed.sp
  have outputStatus : output.regs.get .rax = 1#64 := by
    simpa (config := {decide := true}) only [output, outputState, Regs.get_set_ne] using passed.status
  have notTiny : ¬ b.scratch.bytes < 129 := by
    unfold hkdfExpandScratchRequired at shortScratch
    omega
  have trace : events ++ rangeEvents outputCode space = capacityTrace base b (s.regs.get .rsp) := by
    rw [shape, capacity_events space passed.live, passed.pc, atOutput]
    rfl
  by_cases tooSmall : b.output.bytes < 24
  · have short : b.output.bytes < hkdfExpandOutputRequired length := by unfold hkdfExpandOutputRequired; omega
    refine rejected (status := 0) (t := output) outputRun (by simp only [List.length_append, range_length, outputCode, outputCheck, List.length_cons, List.length_nil]; omega) outputSP passed.memory passed.live passed.df (by rw [outputPC, if_pos tooSmall])
      ?_ outputStatus ?_
    · have rejected : b.scratch.bytes < hkdfExpandScratchRequired info ∨ b.output.bytes < hkdfExpandOutputRequired length :=
        .inr short
      simp [expandStatus, hkdfExpand, large, rejected, HkdfExpandResult.status]
    · simpa only [preflightEvents, if_neg large, if_neg notTiny, hkdfExpandScratchRequired,
        if_neg scratchFits, if_pos tooSmall] using trace
  have outLength : out.regs.get .r14 = BitVec.ofNat 64 length := by
    simpa (config := {decide := true}) only [out, countState, output, outputState,
      Regs.get_set_ne] using passed.params.length
  have outComparison : (output.regs.get .rcx).toNat < (output.regs.get .r14).toNat ↔
      b.output.bytes < hkdfExpandOutputRequired length := by
    change ((space.mem.readSize .q (space.regs.get .r13)) - 24#64).toNat < (out.regs.get .r14).toNat ↔ _
    rw [outLength, toNat_sub_of_room 24 _ (by rw [outCap]; omega), outCap,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt c.data.lengthSize]
    unfold hkdfExpandOutputRequired
    omega
  have outPC : out.rip = routineAddress base expand +
      (if b.output.bytes < hkdfExpandOutputRequired length then 0x1d0#64 else 0x66#64) := by
    simp only [out, countState, outComparison, outputPC, if_neg tooSmall, BitVec.add_assoc]
    split <;> rfl
  have last := outputRun.append (expand_output_count_fetched output (by rw [outputPC, if_neg tooSmall])
    passed.live passed.df c.text (outputRun.keeps_routine expand c.loaded (fun i hi => (c.text i hi).2.2)))
  have finalTrace :
      (events ++ rangeEvents outputCode space) ++ rangeEvents outputCheck output =
        preflightEvents base b (s.regs.get .rsp) info.bytes.size length := by
    have h := count_check_events output .r14 362#64 passed.live
    change rangeEvents outputCheck output = staticEvents output.rip outputCheck [[], []] at h
    rw [trace, h, outputPC, if_neg tooSmall]
    simp only [preflightEvents, if_neg large, if_neg notTiny, hkdfExpandScratchRequired,
      if_neg scratchFits, if_neg tooSmall]
  by_cases shortOutput : b.output.bytes < hkdfExpandOutputRequired length
  · refine rejected (status := 0) (t := out) last (by simp only [List.length_append, range_length, outputCode, outputCheck, List.length_cons, List.length_nil]; omega) outputSP passed.memory passed.live passed.df (by rw [outPC, if_pos shortOutput]) ?_ outputStatus finalTrace
    have short : b.scratch.bytes < hkdfExpandScratchRequired info ∨ b.output.bytes < hkdfExpandOutputRequired length :=
      .inr shortOutput
    simp [expandStatus, hkdfExpand, large, short, HkdfExpandResult.status]
  have pass : ¬ (b.scratch.bytes < hkdfExpandScratchRequired info ∨ b.output.bytes < hkdfExpandOutputRequired length) :=
    fun h => h.elim shortScratch shortOutput
  have params : Parameters b out length := by
    refine ⟨?_, ?_, ?_, ?_, outLength⟩ <;>
      simp (config := {decide := true}) only [out, countState, output, outputState,
        Regs.get_set_ne, Regs.get_set_same]
    · exact passed.params.prk
    · exact passed.params.info
    · exact passed.params.scratch
    · exact passed.params.output
  have outInfo : out.regs.get .rbx = BitVec.ofNat 64 info.bytes.size := by
    simpa (config := {decide := true}) only [out, countState, output, outputState, Regs.get_set_ne] using passed.infoCount
  refine ⟨out, _, last, by simp only [List.length_append, range_length, outputCode, outputCheck, List.length_cons, List.length_nil]; omega, ⟨outputSP, passed.memory, passed.live, passed.df, ?_⟩, finalTrace⟩
  have ok : expandStatus b prk info length = 0 := by
    simp only [expandStatus, hkdfExpand, if_neg large, if_neg pass, HkdfExpandResult.status]
  rw [ok]
  exact ⟨by rw [outPC, if_neg shortOutput], params, outInfo⟩

theorem ExpandLocalCall.preflight {base au s b prk info length} (c : ExpandLocalCall base au s b prk info length extra textRegion) :
    ∃ out events, LinkedExecution base au s events out ∧ events.length ≤ 26 ∧
      Preflight base b s out prk info length := by
  obtain ⟨out, events, run, count, state, _⟩ := c.preflight_with_events
  exact ⟨out, events, run, count, state⟩

end Crypto.HKDFSHA256.X86_64
