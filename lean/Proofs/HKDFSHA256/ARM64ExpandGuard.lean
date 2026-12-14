import Proofs.HKDFSHA256.ARM64ExpandResources
import Proofs.HKDFSHA256.ARM64ExpandProfileFrame
import Proofs.HKDFSHA256.ExpandLoop

namespace Crypto.HKDFSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Baseline Crypto.Reference
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (Addr LinkedExecution decodeRange rangeEvents rangeSupported runRange
  routineAddress enteredState frameMem stack_mask savedRegister writeWords_outside localBodies enter_code)

set_option maxRecDepth 8192
set_option maxHeartbeats 3100000

def infoChecked (s : Arm64.State) : Arm64.State :=
  let t := s.writeReg64 .x0 1#64
  (t.writeReg64 .x25 (s.mem.read64 (s.readReg64 .x20 + 16#64))).setPC (s.pc + 8#64)

theorem expand_read_info_count (s : Arm64.State)
    (read : s.mem.canRead (s.readReg64 .x20 + 16#64) 8 = true) :
    runRange expand 0x40 2 s = some (infoChecked s) := by
  have decoded : decodeRange expand 0x40 2 = some [
    .moveWide .W64 .MOVZ .x0 1#16 0,
    .ldr .W64 .X64 false .x25 (.Offset .x20 16#64)] := by decide +kernel
  rw [runRange, decoded, Option.map_some, Option.some.injEq]
  change s.mem.canRead (s.regs.regs 20#5 + 16#64) 8 = true at read
  simp (config := {decide := true}) [infoChecked, runDecoded, Arm64.execInstWithSvc,
    Arm64.execMoveWide, Arm64.execLdr, Arm64.State.writeReg, Arm64.State.readReg, Arm64.evalAddrMode,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.MemWidth.bytes,
    Arm64.Memory.readSized, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.setPC,
    Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x20,
    Arm64.Reg.x25, BitVec.add_assoc, read]

structure CapacityResult (check : CapacityCheck) (before out : Arm64.State) (capacity count : Nat) : Prop where
  pc : out.pc = before.pc + BitVec.ofNat 64
    (if capacity < check.overhead.toNat + count then 0x1e4 - check.offset else 20)
  sp : out.sp = before.sp
  live : out.status = before.status
  mem : out.mem = before.mem
  regs : ∀ r : BitVec 5, r ≠ 9#5 → out.readReg64 (.gpr r) = before.readReg64 (.gpr r)

private theorem capacity_avail_reg (check : CapacityCheck) (s : Arm64.State) (r : BitVec 5) (h : r ≠ 9#5) :
    (capacityAvailable check s).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  by_cases zero : r = 31#5
  · subst r
    rfl
  · simp [capacityAvailable, Arm64.Reg.x9, Arm64.State.setPC, Arm64.State.setPState,
      Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.read, Arm64.RegFile.write, h, zero]

def capacityEvents (check : CapacityCheck) (s : Arm64.State) : List InstructionObservation :=
  rangeEvents expand check.offset 3 s ++
    if (s.mem.read64 (s.readReg64 check.pointer)).toNat < check.overhead.toNat then []
    else rangeEvents expand (check.offset + 12) 2 (capacityAvailable check s)

theorem expand_capacity_local (base : Addr) (check : CapacityCheck) (s : Arm64.State)
    (pc : s.pc = routineAddress base expand + BitVec.ofNat 64 check.offset)
    (loaded : (expandProgram base).CodeLoaded s.mem) (live : s.status = .Running)
    (read : s.mem.canRead (s.readReg64 check.pointer) 8 = true) :
    ∃ out events, ProfileExpandLocal base s events out ∧
      CapacityResult check s out (s.mem.read64 (s.readReg64 check.pointer)).toNat (s.readReg64 check.count).toNat ∧
      events.length ≤ 5 ∧ events = capacityEvents check s ∧
      out = (if (s.mem.read64 (s.readReg64 check.pointer)).toNat < check.overhead.toNat
        then capacityAvailable check s else capacityCounted check (capacityAvailable check s)) := by
  let capacity := s.mem.read64 (s.readReg64 check.pointer)
  let overhead := check.overhead.zeroExtend 64
  let count := (s.readReg64 check.count).toNat
  let mid := capacityAvailable check s
  have first := expand_capacity_available check s read
  have available := profile_expand_range pc (by cases check <;> decide) loaded (by cases check <;> decide +kernel) first live
  have width : overhead.toNat = check.overhead.toNat := by
    exact BitVec.toNat_setWidth_of_le (by decide)
  by_cases small : capacity.toNat < overhead.toNat
  · refine ⟨mid, _, available.1, ⟨?_, rfl, rfl, rfl, capacity_avail_reg _ _⟩,
      by rw [available.2]; decide, ?_, ?_⟩
    · have short : capacity.toNat < check.overhead.toNat + count := by omega
      change mid.pc = s.pc + BitVec.ofNat 64 (if capacity.toNat < check.overhead.toNat + count then _ else _)
      rw [if_pos short]
      unfold mid capacityAvailable
      exact congrArg (fun delta : Nat => s.pc + BitVec.ofNat 64 delta) (if_pos small)
    · have under : (s.mem.read64 (s.readReg64 check.pointer)).toNat < check.overhead.toNat := width ▸ small
      simp only [capacityEvents, if_pos under, List.append_nil]
    · have under : (s.mem.read64 (s.readReg64 check.pointer)).toNat < check.overhead.toNat := width ▸ small
      rw [if_pos under]
  · let out := capacityCounted check mid
    have next : mid.pc = s.pc + 12#64 := by
      unfold mid capacityAvailable
      exact congrArg (fun delta : Nat => s.pc + BitVec.ofNat 64 delta) (if_neg small)
    have nextPC : mid.pc = routineAddress base expand + BitVec.ofNat 64 (check.offset + 12) := by
      rw [next, pc, BitVec.ofNat_add, BitVec.add_assoc]
    have latter := profile_expand_range nextPC (by cases check <;> decide) (available.1.keeps_code loaded)
      (by cases check <;> decide +kernel) (expand_capacity_counted check mid) live
    have remaining : (mid.readReg64 .x9).toNat = capacity.toNat - overhead.toNat := by
      have value : mid.readReg64 .x9 = capacity - overhead := by
        simp [mid, capacityAvailable, capacity, overhead, Arm64.Reg.x9]
      rw [value, BitVec.toNat_sub]
      have a := capacity.isLt
      have b := overhead.isLt
      omega
    have countAt : (mid.readReg64 check.count).toNat = count := by
      cases check
      · exact congrArg BitVec.toNat (capacity_avail_reg .scratch s 25#5 (by decide))
      · exact congrArg BitVec.toNat (capacity_avail_reg .output s 23#5 (by decide))
    have bound : (mid.readReg64 .x9).toNat < (mid.readReg64 check.count).toNat ↔
        capacity.toNat < check.overhead.toNat + count := by
      rw [remaining, countAt]
      omega
    refine ⟨out, _, available.1.append latter.1, ⟨?_, rfl, rfl, rfl, capacity_avail_reg _ _⟩, ?_, ?_, ?_⟩
    · change mid.pc + BitVec.ofNat 64 (if _ then _ else _) =
        s.pc + BitVec.ofNat 64 (if capacity.toNat < check.overhead.toNat + count then _ else _)
      rw [next]
      simp only [bound, BitVec.add_assoc]
      split <;> cases check <;> rfl
    · rw [List.length_append, available.2, latter.2]
    · have enough : ¬ (s.mem.read64 (s.readReg64 check.pointer)).toNat < check.overhead.toNat := width ▸ small
      simp only [capacityEvents, if_neg enough, mid]
    · have enough : ¬ (s.mem.read64 (s.readReg64 check.pointer)).toNat < check.overhead.toNat := width ▸ small
      rw [if_neg enough]

theorem expand_capacity_checked (base : Addr) (check : CapacityCheck) (s : Arm64.State)
    (pc : s.pc = routineAddress base expand + BitVec.ofNat 64 check.offset)
    (loaded : (expandProgram base).CodeLoaded s.mem) (live : s.status = .Running)
    (read : s.mem.canRead (s.readReg64 check.pointer) 8 = true) :
    ∃ out events, LinkedExecution base s events out ∧
      CapacityResult check s out (s.mem.read64 (s.readReg64 check.pointer)).toNat (s.readReg64 check.count).toNat ∧
      events.length ≤ 5 ∧ events = capacityEvents check s ∧
      out = (if (s.mem.read64 (s.readReg64 check.pointer)).toNat < check.overhead.toNat
        then capacityAvailable check s else capacityCounted check (capacityAvailable check s)) := by
  obtain ⟨out, events, path, details⟩ := expand_capacity_local base check s pc loaded live read
  exact ⟨out, events, path.to_linked (by simp [localBodies]), details⟩

theorem ExpandCall.saved_slice {base s b prk info length} (c : ExpandCall base s b prk info length) :
    savedFrame s = regionSlice b.stack 640 96 := by
  have exactSlice := c.local_region 0 96
  simpa only [savedFrame, Nat.add_zero, BitVec.add_zero] using exactSlice.symm

theorem ExpandCall.saved_inside {base s b prk info length} (c : ExpandCall base s b prk info length)
    (p : Addr) (inside : (savedFrame s).Contains p) : b.stack.Contains p := by
  rw [c.saved_slice] at inside
  exact c.stack_slice_inside 640 96 (by decide) p inside

theorem ExpandCall.saved_valid {base s b prk info length} (c : ExpandCall base s b prk info length) :
    (savedFrame s).Valid := by
  rw [c.saved_slice]
  exact regionSlice_valid _ _ _ c.valid.stack (c.stack_bytes.symm ▸ (by decide : 640 + 96 ≤ 832))

theorem ExpandCall.spill_frame {base s b prk info length} (c : ExpandCall base s b prk info length)
    (p : Addr) (outside : ¬ (savedFrame s).Contains p) :
    (frameMem s 192#64).cells p = s.mem.cells p := by
  change (Crypto.HMACSHA256.ARM64.writeWords s.mem (localStack s) (fun i => s.readReg64 (savedRegister i)) 12).cells p =
    s.mem.cells p
  exact writeWords_outside _ _ _ 12 _ (caller_outside_delta (savedFrame s) c.saved_valid p outside)

structure ExpandFront (base : Addr) (s : Arm64.State) (b : ExpandBuffers)
    (prk info : ByteList) (length : Nat) (code : Addr → Prop) : Prop where
  valid : b.Valid code
  data : ExpandData b s.mem prk info length
  pc : s.pc = routineAddress base expand
  live : s.status = .Running
  executable : (expandProgram base).CodeLoaded s.mem
  stackAligned : s.sp.toNat % 16 = 0
  local_alignment : (localStack s).toNat % 16 = 0
  local_write : ∀ off n, off + n ≤ 192 →
    s.mem.canWrite (localStack s + BitVec.ofNat 64 off) n = true
  lengthAddress : b.length = s.readReg64 .x2
  prkAddress : b.prk.base = s.readReg64 .x0
  infoAddress : b.info.base = s.readReg64 .x1
  scratchAddress : b.scratch.base = s.readReg64 .x3
  outputAddress : b.output.base = s.readReg64 .x4
  lengthRead : ∀ p, b.lengthRegion.Contains p → s.mem.canRead p 1 = true
  infoRead : ∀ p, b.info.Contains p → s.mem.canRead p 1 = true
  scratchRead : ∀ p, b.scratch.Contains p → s.mem.canRead p 1 = true
  outputHeaderRead : s.mem.canRead b.output.base 8 = true
  saved_inside : ∀ p, (savedFrame s).Contains p → b.stack.Contains p
  spill_frame : ∀ p, ¬ (savedFrame s).Contains p →
    (frameMem s 192#64).cells p = s.mem.cells p

def ExpandCall.front {base s b prk info length} (c : ExpandCall base s b prk info length) :
    ExpandFront base s b prk info length (expandCode base) where
  valid := c.valid
  data := c.data
  pc := c.pc
  live := c.live
  executable := c.executable
  stackAligned := c.stackAligned
  local_alignment := c.local_alignment
  local_write := c.local_write
  lengthAddress := congrArg ExpandBuffers.length c.buffers
  prkAddress := congrArg (fun b : ExpandBuffers => b.prk.base) c.buffers
  infoAddress := congrArg (fun b : ExpandBuffers => b.info.base) c.buffers
  scratchAddress := congrArg (fun b : ExpandBuffers => b.scratch.base) c.buffers
  outputAddress := congrArg (fun b : ExpandBuffers => b.output.base) c.buffers
  lengthRead := c.lengthRead
  infoRead := c.infoRead
  scratchRead := c.scratchRead
  outputHeaderRead := c.outputHeaderRead
  saved_inside := c.saved_inside
  spill_frame := c.spill_frame

structure ExpandLocalMemory (base : Addr) (s : Arm64.State) (b : ExpandBuffers)
    (prk info : ByteList) (length : Nat) (code : Addr → Prop) : Prop
    extends ExpandFront base s b prk info length code where
  scratchWrite : ∀ p, b.scratch.Contains p → s.mem.canWrite p 1 = true
  outputWrite : ∀ p, b.output.Contains p → s.mem.canWrite p 1 = true
  local_contains : ∀ off, off < 192 → b.stack.Contains (localStack s + BitVec.ofNat 64 off)
  local_read : ∀ off n, off + n ≤ 192 →
    s.mem.canRead (localStack s + BitVec.ofNat 64 off) n = true
  saved_valid : (savedFrame s).Valid

theorem ExpandCall.local_contains {base s b prk info length} (c : ExpandCall base s b prk info length)
    (offset : Nat) (fits : offset < 192) : b.stack.Contains (localStack s + BitVec.ofNat 64 offset) := by
  rw [← c.local_address offset]
  exact caller_region_contains_offset _ c.valid.stack _ (by rw [c.stack_bytes]; omega)

def ExpandCall.localMemory {base s b prk info length} (c : ExpandCall base s b prk info length) :
    ExpandLocalMemory base s b prk info length (expandCode base) where
  toExpandFront := c.front
  scratchWrite := c.scratchWrite
  outputWrite := c.outputWrite
  local_contains := c.local_contains
  local_read := c.local_read
  saved_valid := c.saved_valid

theorem ExpandFront.code_entry {base s b prk info length} (c : ExpandFront base s b prk info length code) :
    ProfileExpandLocal base s (rangeEvents expand 0 7 s) (enteredState s 192#64) := by
  have ran : runRange expand 0 7 s = some (enteredState s 192#64) := by
    rw [runRange, expand_save_decoded, Option.map_some, enter_code]
    · simp [Arm64.State.spAligned, stack_mask _ c.stackAligned]
    · exact stack_mask _ c.local_alignment
    · intro i
      exact c.local_write (8 * i.val) 8 (by have := i.isLt; omega)
  exact (profile_expand_range (by simpa using c.pc) (by decide) c.executable (by decide +kernel)
    ran c.live).1

theorem ExpandCall.code_entry {base s b prk info length} (c : ExpandCall base s b prk info length) :
    LinkedExecution base s (rangeEvents expand 0 7 s) (enteredState s 192#64) := by
  refine expand_save base s c.pc c.live c.executable ?_ (stack_mask _ c.local_alignment) ?_
  · simp [Arm64.State.spAligned, stack_mask _ c.stackAligned]
  · intro i
    exact c.local_write (8 * i.val) 8 (by have := i.isLt; omega)

private theorem prologue_register (s : Arm64.State) (i : BitVec 5) (other : i ≠ 29#5) :
    (enteredState s 192#64).readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  by_cases zero : i = 31#5
  · subst i
    rfl
  · simp [enteredState, Arm64.State.setPC, Arm64.State.setMem, Arm64.State.readReg64,
      Arm64.State.writeReg64, Arm64.Reg.x29, Arm64.RegFile.read, Arm64.RegFile.write, zero, other]

structure ExpandParameters (b : ExpandBuffers) (s : Arm64.State) (length : Nat) : Prop where
  prk : s.readReg64 .x19 = b.prk.base
  info : s.readReg64 .x20 = b.info.base
  scratch : s.readReg64 .x21 = b.scratch.base
  output : s.readReg64 .x22 = b.output.base
  length : s.readReg64 .x23 = BitVec.ofNat 64 length

theorem ExpandFront.arguments {base s b prk info length} (c : ExpandFront base s b prk info length code) :
    let saved := enteredState s 192#64
    let args := argumentState saved
    ProfileExpandLocal base s (rangeEvents expand 0 7 s ++ rangeEvents expand 0x1c 5 saved) args ∧
      ExpandParameters b args length ∧ args.pc = routineAddress base expand + 0x30#64 ∧
      args.mem = frameMem s 192#64 ∧ args.sp = localStack s ∧ args.status = .Running := by
  let saved := enteredState s 192#64
  let args := argumentState saved
  have addr : saved.readReg64 .x2 = b.length := by
    rw [show saved.readReg64 .x2 = s.readReg64 .x2 from prologue_register s 2 (by decide)]
    exact c.lengthAddress.symm
  have sizeLength : b.lengthRegion.bytes = 8 := rfl
  have read : saved.mem.canRead (saved.readReg64 .x2) 8 = true := by
    rw [addr]
    exact c.code_entry.entry_grants.read _ _
      (caller_region_read _ b.lengthRegion c.valid.length c.lengthRead 0 8 (by rw [sizeLength]) |>
        fun h => by simpa [ExpandBuffers.lengthRegion] using h)
  have mem : saved.mem = frameMem s 192#64 := rfl
  have lengthWord : saved.mem.read64 (saved.readReg64 .x2) = BitVec.ofNat 64 length := by
    rw [addr, mem, ← c.data.lengthBytes]
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro i
    apply c.spill_frame
    intro h
    exact c.valid.stackInput.2.2 _ ⟨c.saved_inside _ h,
      caller_region_contains_offset b.lengthRegion c.valid.length i.val i.isLt⟩
  have pc : saved.pc = routineAddress base expand + 0x1c#64 := by
    change s.pc + 28#64 = _
    rw [c.pc]
  have next : (argumentState saved).pc = routineAddress base expand + 0x30#64 := by
    change saved.pc + 20#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have loaded := c.code_entry.keeps_code c.executable
  have ran := (profile_expand_range pc (by decide) loaded (by decide +kernel) (expand_arguments saved read) c.live).1
  have params : ExpandParameters b args length := by
    refine ⟨?_, ?_, ?_, ?_, lengthWord⟩
    · change saved.readReg64 .x0 = _
      rw [show saved.readReg64 .x0 = s.readReg64 .x0 from prologue_register s 0 (by decide)]
      exact c.prkAddress.symm
    · change saved.readReg64 .x1 = _
      rw [show saved.readReg64 .x1 = s.readReg64 .x1 from prologue_register s 1 (by decide)]
      exact c.infoAddress.symm
    · change saved.readReg64 .x3 = _
      rw [show saved.readReg64 .x3 = s.readReg64 .x3 from prologue_register s 3 (by decide)]
      exact c.scratchAddress.symm
    · change saved.readReg64 .x4 = _
      rw [show saved.readReg64 .x4 = s.readReg64 .x4 from prologue_register s 4 (by decide)]
      exact c.outputAddress.symm
  exact ⟨c.code_entry.append ran, params, next, rfl, rfl, c.live⟩

theorem ExpandCall.arguments {base s b prk info length} (c : ExpandCall base s b prk info length) :
    let saved := enteredState s 192#64
    let args := argumentState saved
    LinkedExecution base s (rangeEvents expand 0 7 s ++ rangeEvents expand 0x1c 5 saved) args ∧
      ExpandParameters b args length ∧ args.pc = routineAddress base expand + 0x30#64 ∧
      args.mem = frameMem s 192#64 ∧ args.sp = localStack s ∧ args.status = .Running := by
  obtain ⟨path, fields⟩ := c.front.arguments
  exact ⟨path.to_linked (by simp [localBodies]), fields⟩

theorem ExpandParameters.preserved {b before out length check capacity count}
    (params : ExpandParameters b before length) (result : CapacityResult check before out capacity count) :
    ExpandParameters b out length :=
  ⟨(result.regs 19#5 (by decide)).trans params.prk,
    (result.regs 20#5 (by decide)).trans params.info,
    (result.regs 21#5 (by decide)).trans params.scratch,
    (result.regs 22#5 (by decide)).trans params.output,
    (result.regs 23#5 (by decide)).trans params.length⟩

def expandStatus (b : ExpandBuffers) (prk info : ByteList) (length : Nat) : Nat :=
  (hkdfExpand prk info length b.scratch.bytes b.output.bytes).status

structure PreflightResult (base : Addr) (b : ExpandBuffers) (s out : Arm64.State)
    (prk info : ByteList) (length : Nat) : Prop where
  params : ExpandParameters b out length
  live : out.status = .Running
  sp : out.sp = localStack s
  memory : out.mem = frameMem s 192#64
  destination : match expandStatus b prk info length with
    | 0 => out.pc = routineAddress base expand + 0x70#64 ∧
        out.readReg64 .x25 = BitVec.ofNat 64 info.bytes.size
    | status + 1 => out.pc = routineAddress base expand + 0x1e4#64 ∧
        out.readReg64 .x0 = BitVec.ofNat 64 (status + 1)

theorem ExpandFront.word_preserved {base s b prk info length} (c : ExpandFront base s b prk info length code)
    (r : Region) (valid : r.Valid) (away : b.stack.Disjoint r) (off : Nat) (fits : off + 8 ≤ r.bytes) :
    (frameMem s 192#64).read64 (r.base + BitVec.ofNat 64 off) = s.mem.read64 (r.base + BitVec.ofNat 64 off) := by
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply c.spill_frame
  intro inside
  exact away _ ⟨c.saved_inside _ inside, caller_region_contains_offset r valid _ (by have := i.isLt; omega)⟩

theorem word_preserved_outside_frame {base s b prk info length} (c : ExpandCall base s b prk info length)
    (r : Region) (valid : r.Valid) (away : b.stack.Disjoint r) (off : Nat) (fits : off + 8 ≤ r.bytes) :
    (frameMem s 192#64).read64 (r.base + BitVec.ofNat 64 off) = s.mem.read64 (r.base + BitVec.ofNat 64 off) :=
  c.front.word_preserved r valid away off fits

def preflightEvents (b : ExpandBuffers) (s : Arm64.State) (info : ByteList) (length : Nat) :
    List InstructionObservation :=
  let saved := enteredState s 192#64
  let args := argumentState saved
  let checked := lengthChecked args
  let metadata := infoChecked checked
  let scratchChecked := capacityCounted .scratch (capacityAvailable .scratch metadata)
  ((rangeEvents expand 0 7 s ++ rangeEvents expand 0x1c 5 saved) ++ rangeEvents expand 0x30 4 args) ++
    if hkdfMaxLength < length then []
    else (rangeEvents expand 0x40 2 checked ++ capacityEvents .scratch metadata) ++
      if b.scratch.bytes < hkdfExpandScratchRequired info then [] else capacityEvents .output scratchChecked

set_option maxHeartbeats 4800000 in
theorem ExpandFront.preflight {base s b prk info length} (c : ExpandFront base s b prk info length code) :
    ∃ out events, ProfileExpandLocal base s events out ∧ events.length ≤ 28 ∧
      PreflightResult base b s out prk info length ∧ events = preflightEvents b s info length := by
  let args := argumentState (enteredState s 192#64)
  obtain ⟨start, params, pc, mem, stack, live⟩ := c.arguments
  have spAt : args.sp = localStack s := stack
  have memAt : args.mem = frameMem s 192#64 := mem
  have first := profile_expand_range pc (by decide) (start.keeps_code c.executable)
    (by decide +kernel) (expand_length_guard args) live
  let checked := lengthChecked args
  have lengthCmp : (args.readReg64 .x23).toNat = length := by
    rw [params.length, BitVec.toNat_ofNat, Nat.mod_eq_of_lt c.data.lengthSize]
  have before : ProfileExpandLocal base s _ checked := start.append first.1
  have startCount : (rangeEvents expand 0 7 s ++ rangeEvents expand 0x1c 5 (enteredState s 192#64)).length = 12 := by
    simp [rangeEvents, expand_save_decoded, Crypto.HMACSHA256.ARM64.saveCode]
    rfl
  have checkedParams : ExpandParameters b checked length := by
    exact ⟨params.prk, params.info, params.scratch, params.output, params.length⟩
  have checkedPC : checked.pc = routineAddress base expand +
      (if hkdfMaxLength < length then 0x1e4#64 else 0x40#64) := by
    change args.pc + (if 8160 < (args.readReg64 .x23).toNat then 436#64 else 16#64) = _
    rw [show args.pc = _ from pc, lengthCmp]
    change _ = routineAddress base expand + (if 8160 < length then _ else _)
    split <;> simp [*, BitVec.add_assoc] <;> rfl
  by_cases large : hkdfMaxLength < length
  · refine ⟨checked, _, before, ?_, ⟨checkedParams, live, spAt, memAt, ?_⟩, ?_⟩
    · rw [List.length_append, startCount, first.2]
      decide
    · simp only [expandStatus, hkdfExpand, if_pos large, HkdfExpandResult.status, checkedPC]
      exact ⟨trivial, rfl⟩
    · simp only [preflightEvents, if_pos large, List.append_nil]
  have infoFits : 16 + 8 ≤ b.info.bytes := by
    have fits := c.data.infoFits
    have size := c.data.infoLayout.1
    have off := c.data.infoLayout.2.2.1
    omega
  have infoRead : checked.mem.canRead (checked.readReg64 .x20 + 16#64) 8 = true := by
    rw [checkedParams.info]
    exact before.entry_grants.read _ _ (caller_region_read _ b.info c.valid.info c.infoRead 16 8 infoFits)
  let metadata := infoChecked checked
  have metadataPC : metadata.pc = routineAddress base expand + 0x48#64 := by
    change checked.pc + 8#64 = _
    rw [checkedPC, if_neg large, BitVec.add_assoc]
    rfl
  have infoRan := profile_expand_range (by rw [checkedPC, if_neg large]) (by decide)
    (before.keeps_code c.executable) (by decide +kernel) (expand_read_info_count checked infoRead) live
  have beforeScratch : ProfileExpandLocal base s _ metadata := before.append infoRan.1
  have metaParams : ExpandParameters b metadata length :=
    ⟨checkedParams.prk, checkedParams.info, checkedParams.scratch, checkedParams.output, checkedParams.length⟩
  have infoWord : metadata.readReg64 .x25 = BitVec.ofNat 64 info.bytes.size := by
    change checked.mem.read64 (checked.readReg64 .x20 + 16#64) = _
    rw [checkedParams.info, show checked.mem = frameMem s 192#64 from memAt,
      c.word_preserved b.info c.valid.info c.valid.stackInput.2.1 16 infoFits]
    exact c.data.infoBytes.count
  have infoLen : info.bytes.size < 2 ^ 64 := by have := c.data.infoLength; omega
  have scratchRead : metadata.mem.canRead (metadata.readReg64 .x21) 8 = true := by
    rw [metaParams.scratch]
    exact beforeScratch.entry_grants.read _ _ (by
      simpa only [BitVec.add_zero] using caller_region_read _ b.scratch c.valid.scratch c.scratchRead 0 8
        c.data.scratchMin)
  obtain ⟨scratchChecked, scratchEvents, scratchRan, scratchResult, scratchBound, scratchObs, scratchStateEq⟩ :=
    expand_capacity_local base .scratch metadata metadataPC (beforeScratch.keeps_code c.executable) live scratchRead
  have scratchAt : metadata.mem.read64 b.scratch.base = BitVec.ofNat 64 b.scratch.bytes := by
    change (frameMem s 192#64).read64 b.scratch.base = _
    have kept := c.word_preserved b.scratch c.valid.scratch c.valid.stackScratch 0 c.data.scratchMin
    rw [show (frameMem s 192#64).read64 b.scratch.base = _ from by simpa only [BitVec.add_zero] using kept]
    exact c.data.scratchBytes
  have scratchCheck : CapacityResult .scratch metadata scratchChecked b.scratch.bytes info.bytes.size := by
    simpa only [CapacityCheck.pointer, CapacityCheck.count, metaParams.scratch, infoWord, scratchAt,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt c.data.scratchSize, Nat.mod_eq_of_lt infoLen] using scratchResult
  have throughScratch := beforeScratch.append scratchRan
  have paramsScratch := metaParams.preserved scratchCheck
  have liveScratch : scratchChecked.status = .Running := scratchCheck.live.trans live
  have memScratch : scratchChecked.mem = frameMem s 192#64 := scratchCheck.mem.trans memAt
  have spScratch : scratchChecked.sp = localStack s := scratchCheck.sp.trans spAt
  have scratchPC : scratchChecked.pc = routineAddress base expand +
      (if b.scratch.bytes < hkdfExpandScratchRequired info then 0x1e4#64 else 0x5c#64) := by
    rw [scratchCheck.pc, metadataPC]
    change _ + _ + BitVec.ofNat 64 (if b.scratch.bytes < hkdfExpandScratchRequired info then 412 else 20) = _
    split <;> simp [*, BitVec.add_assoc] <;> rfl
  by_cases shortScratch : b.scratch.bytes < hkdfExpandScratchRequired info
  · refine ⟨scratchChecked, _, throughScratch, ?_, ⟨paramsScratch, liveScratch, spScratch, memScratch, ?_⟩, ?_⟩
    · simp only [List.length_append, startCount, first.2, infoRan.2]
      omega
    · simp only [expandStatus, hkdfExpand, if_neg large, if_pos (Or.inl shortScratch), HkdfExpandResult.status,
        scratchPC, if_pos shortScratch]
      exact ⟨trivial, scratchCheck.regs 0#5 (by decide)⟩
    · simp only [preflightEvents, if_neg large, if_pos shortScratch, List.append_nil, scratchObs, List.append_assoc, checked, metadata, args]
  have outputRead : scratchChecked.mem.canRead (scratchChecked.readReg64 .x22) 8 = true := by
    rw [paramsScratch.output]
    exact throughScratch.entry_grants.read _ _ c.outputHeaderRead
  obtain ⟨out, outputEvents, outputRan, outputResult, outputBound, outputObs, _⟩ :=
    expand_capacity_local base .output scratchChecked (by rw [scratchPC, if_neg shortScratch]; rfl)
      (throughScratch.keeps_code c.executable) liveScratch outputRead
  have outputAt : scratchChecked.mem.read64 b.output.base = BitVec.ofNat 64 b.output.bytes := by
    rw [memScratch]
    have kept := c.word_preserved b.output c.valid.output c.valid.stackOutput 0 c.data.outputMin
    rw [show (frameMem s 192#64).read64 b.output.base = _ from by simpa only [BitVec.add_zero] using kept]
    exact c.data.outputBytes
  have outputCheck : CapacityResult .output scratchChecked out b.output.bytes length := by
    simpa only [CapacityCheck.pointer, CapacityCheck.count, paramsScratch.output, paramsScratch.length, outputAt,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt c.data.outputSize, Nat.mod_eq_of_lt c.data.lengthSize] using outputResult
  have outPC : out.pc = routineAddress base expand +
      (if b.output.bytes < hkdfExpandOutputRequired length then 0x1e4#64 else 0x70#64) := by
    rw [outputCheck.pc, scratchPC, if_neg shortScratch]
    change _ + _ + BitVec.ofNat 64 (if b.output.bytes < hkdfExpandOutputRequired length then 392 else 20) = _
    split <;> simp [*, BitVec.add_assoc] <;> rfl
  refine ⟨out, _, throughScratch.append outputRan, ?_, ⟨paramsScratch.preserved outputCheck,
    outputCheck.live.trans liveScratch, outputCheck.sp.trans spScratch, outputCheck.mem.trans memScratch, ?_⟩, ?_⟩
  · simp only [List.length_append, startCount, first.2, infoRan.2]
    omega
  · by_cases shortOutput : b.output.bytes < hkdfExpandOutputRequired length
    · simp only [expandStatus, hkdfExpand, if_neg large, if_pos (Or.inr shortOutput), HkdfExpandResult.status,
        outPC, if_pos shortOutput]
      exact ⟨trivial, (outputCheck.regs 0#5 (by decide)).trans (scratchCheck.regs 0#5 (by decide))⟩
    · have pass : ¬ (b.scratch.bytes < hkdfExpandScratchRequired info ∨ b.output.bytes < hkdfExpandOutputRequired length) :=
        fun fail => fail.elim shortScratch shortOutput
      simp only [expandStatus, hkdfExpand, if_neg large, if_neg pass, HkdfExpandResult.status, outPC, if_neg shortOutput]
      exact ⟨trivial, (outputCheck.regs 25#5 (by decide)).trans ((scratchCheck.regs 25#5 (by decide)).trans infoWord)⟩
  · have enough : ¬ (metadata.mem.read64 (metadata.readReg64 .x21)).toNat < 129 := by
      rw [metaParams.scratch, scratchAt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt c.data.scratchSize]
      unfold hkdfExpandScratchRequired at shortScratch
      omega
    -- The capacity fragment returns through its second comparison when room is sufficient.
    simp only [preflightEvents, if_neg large, if_neg shortScratch, scratchObs, outputObs, List.append_assoc]
    have observedState : scratchChecked = capacityCounted .scratch (capacityAvailable .scratch metadata) :=
      scratchStateEq.trans (if_neg enough)
    rw [observedState]

theorem ExpandCall.preflight {base s b prk info length} (c : ExpandCall base s b prk info length) :
    ∃ out events, LinkedExecution base s events out ∧ events.length ≤ 28 ∧
      PreflightResult base b s out prk info length ∧ events = preflightEvents b s info length := by
  obtain ⟨out, events, path, data⟩ := c.front.preflight
  exact ⟨out, events, path.to_linked (by simp [localBodies]), data⟩

end Crypto.HKDFSHA256.ARM64
