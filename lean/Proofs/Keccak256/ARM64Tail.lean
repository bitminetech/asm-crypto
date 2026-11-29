import Proofs.Keccak256.ARM64Entry
import Proofs.Keccak256.RISCV64Padding
import Proofs.Keccak256.LaneBytes
import Proofs.Keccak256.ARM64Path

namespace Crypto.Keccak256.ARM64

open Crypto.ARM64.Imported
open Crypto.Keccak256.RISCV64 (paddingBytes paddingBytes_read)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells writeWords_byte
  writeWords_canRead writeWords_canWrite)
open EthLib.Cryptography.Hash.Keccak
open EthLib.Base (byteAtOrZero)

def tailSetup : List Arm64.Instr :=
  [.addSubImm .W64 .ADD .x8 .sp 200#12 false, .moveWide .W64 .MOVZ .x9 0#16 0]

def copyGuard : List Arm64.Instr :=
  [.addSubShift .W64 .SUBS .xzr .x9 .x3 .LSL 0, .bCond .CS 20#64]

def copyBody : List Arm64.Instr :=
  [.ldr .W32 .B8 false .x10 (.RegOffset .x2 .x9 .UXTX 0),
   .str .B8 .x10 (.RegOffset .x8 .x9 .UXTX 0),
   .addSubImm .W64 .ADD .x9 .x9 1#12 false,
   .b 0xffffffffffffffec#64]

def suffixCode : List Arm64.Instr :=
  [.ldr .W32 .B8 false .x10 (.RegOffset .x8 .x3 .UXTX 0),
   .logicalImm .W32 .EOR .x10 .x10 0x0000000100000001#64,
   .str .B8 .x10 (.RegOffset .x8 .x3 .UXTX 0),
   .ldr .W32 .B8 false .x10 (.Offset .x8 135#64),
   .logicalImm .W32 .EOR .x10 .x10 0x0000008000000080#64,
   .str .B8 .x10 (.Offset .x8 135#64),
   .logicalShift .W64 .ORR .x2 .xzr .x8 .LSL 0,
   .moveWide .W64 .MOVZ .x3 136#16 0,
   .moveWide .W64 .MOVZ .x4 1#16 0]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 19000000 in
theorem tail_decoded :
    ((List.range 17).map fun i => decodeAt (0x74 + 4 * i)) =
      (tailSetup ++ copyGuard ++ copyBody ++ suffixCode).map some := by decide +kernel

private theorem run_append (a b : List Arm64.Instr) (s : Arm64.State) :
    runRoundCode (a ++ b) s = runRoundCode b (runRoundCode a s) := by
  simp [runRoundCode, List.foldl_append]

private theorem copy_guard_effect (cpu : Arm64.State) :
    let count := cpu.readReg64 .x3
    let index := cpu.readReg64 .x9
    let flags := (Arm64.AddWithCarry64 index (~~~count) true).2
    runRoundCode copyGuard cpu = (cpu.setPState flags).setPC
      (cpu.pc + (if count.toNat ≤ index.toNat then 24#64 else 8#64)) := by
  by_cases enough : (cpu.readReg64 .x3).toNat ≤ (cpu.readReg64 .x9).toNat
  all_goals
    simp (config := { decide := true }) [copyGuard, runRoundCode, Arm64.execInstWithSvc,
      Arm64.execAddSubShift, Arm64.evalAddSub, Arm64.ConditionHolds, Arm64.State.readReg,
      Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64, carry64_sub_ge, enough, BitVec.add_assoc]
  all_goals cases cpu; simp [Arm64.State.advancePC, Arm64.State.setPC, BitVec.add_assoc]

def sourceByte (s : Arm64.State) : Address := s.readReg64 .x2 + s.readReg64 .x9
def destinationByte (s : Arm64.State) : Address := s.readReg64 .x8 + s.readReg64 .x9

private theorem copy_body_effect (cpu : Arm64.State)
    (read : cpu.mem.canRead (sourceByte cpu) 1 = true)
    (write : cpu.mem.canWrite (destinationByte cpu) 1 = true) :
    let byte := cpu.mem.read8 (sourceByte cpu)
    let copy := cpu.mem.write8 (destinationByte cpu) byte
    let next := cpu.readReg64 .x9 + 1#64
    runRoundCode copyBody cpu = (((cpu.writeReg64 .x10 (byte.setWidth 64)).writeReg64 .x9 next).setMem copy).setPC
      (cpu.pc + 0xfffffffffffffff8#64) := by
  simp only [sourceByte, destinationByte, Arm64.Reg.x2, Arm64.Reg.x8, Arm64.Reg.x9] at read write
  simp (config := { decide := true }) [copyBody, runRoundCode, sourceByte, destinationByte,
    Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execStr, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.evalAddrMode, Arm64.extendVal, Arm64.Memory.readSized, Arm64.Memory.writeSized,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg32, Arm64.State.writeReg32,
    Arm64.Reg.x2, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, addWithCarry64_add,
    read, write, BitVec.add_assoc, BitVec.setWidth_setWidth_of_le, BitVec.truncate_eq_setWidth]
  cases cpu
  simp (config := { decide := true }) [Arm64.State.setPC, Arm64.State.advancePC, Arm64.State.setMem,
    Arm64.State.writeReg64, Arm64.RegFile.write, BitVec.add_assoc]

private theorem tail_setup_effect (cpu : Arm64.State) :
    runRoundCode tailSetup cpu =
      ((cpu.writeReg64 .x8 (cpu.sp + 200#64)).writeReg64 .x9 0#64).setPC (cpu.pc + 8#64) := by
  simp [tailSetup, runRoundCode, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execMoveWide, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, addWithCarry64_add]
  cases cpu
  simp [Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC, BitVec.add_assoc]

def copyCycle : List Arm64.Instr := copyGuard ++ copyBody

def copyPrefix : Nat → List Arm64.Instr
  | 0 => []
  | n + 1 => copyPrefix n ++ copyCycle

structure CopyEntry (base : Address) (cpu : Arm64.State) (length : Nat) : Prop where
  pc : cpu.pc = base + 0x7c#64
  countAt : cpu.readReg64 .x3 = BitVec.ofNat 64 length
  short : length < 136
  index : cpu.readReg64 .x9 = 0#64
  read : ∀ j < length, cpu.mem.canRead (cpu.readReg64 .x2 + BitVec.ofNat 64 j) 1 = true
  write : ∀ j < length, cpu.mem.canWrite (cpu.readReg64 .x8 + BitVec.ofNat 64 j) 1 = true
  separated : ∀ j < length,
    136 ≤ (cpu.readReg64 .x2 + BitVec.ofNat 64 j - cpu.readReg64 .x8).toNat

private theorem unsigned_index {i : Nat} (small : i < 136) :
    (BitVec.ofNat 64 i).toNat = i := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

@[simp] private theorem reg_set_pc (s : Arm64.State) (a : Address) (r : Arm64.Reg) :
    (s.setPC a).readReg64 r = s.readReg64 r := by cases s; cases r <;> rfl
@[simp] private theorem reg_set_flags (s : Arm64.State) (f : Arm64.PState) (r : Arm64.Reg) :
    (s.setPState f).readReg64 r = s.readReg64 r := by cases s; cases r <;> rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 19000000 in
theorem tail_setup_fragment : checkFragment 0x50 (zeroTailCode ++ tailSetup) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem copy_fragments :
    checkFragment 0x7c copyGuard = true ∧ checkFragment 0x84 copyBody = true ∧
      checkFragment 0x94 suffixCode = true := by decide +kernel

structure CopyState (base : Address) (before after : Arm64.State) (n : Nat) : Prop where
  pc : after.pc = base + 0x7c#64
  index : after.readReg64 .x9 = BitVec.ofNat 64 n
  source : after.readReg64 .x2 = before.readReg64 .x2
  destination : after.readReg64 .x8 = before.readReg64 .x8
  count : after.readReg64 .x3 = before.readReg64 .x3
  stack : after.sp = before.sp
  status : after.status = before.status
  bytes : ∀ j < n, after.mem.read8 (before.readReg64 .x8 + BitVec.ofNat 64 j) =
    before.mem.read8 (before.readReg64 .x2 + BitVec.ofNat 64 j)
  outside : ∀ p, n ≤ (p - before.readReg64 .x8).toNat → after.mem.cells p = before.mem.cells p
  readable : ∀ p width, before.mem.canRead p width = true → after.mem.canRead p width = true
  writable : ∀ p width, after.mem.canWrite p width = before.mem.canWrite p width
  kept : ∀ r, r = Arm64.Reg.x1 ∨ r = Arm64.Reg.lr → after.readReg64 r = before.readReg64 r
  path : AddressPath base before (copyPrefix n)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2800000 in
theorem copy_prefix {base : Address} (cpu : Arm64.State) (length n : Nat) (entry : CopyEntry base cpu length)
    (within : n ≤ length) (running : cpu.status = .Running) : CopyState base cpu (runRoundCode (copyPrefix n) cpu) n := by
  have short := entry.short
  induction n with
  | zero =>
    exact ⟨entry.pc, entry.index, rfl, rfl, rfl, rfl, rfl, fun _ denied => (Nat.not_lt_zero _ denied).elim,
      fun _ _ => rfl, fun _ _ h => h, fun _ _ => rfl, fun _ _ => rfl, .nil cpu⟩
  | succ n ih =>
    let mid := runRoundCode (copyPrefix n) cpu
    have cursor : CopyState base cpu mid n := ih (by omega)
    let checked := runRoundCode copyGuard mid
    have notDone : ¬ (mid.readReg64 .x3).toNat ≤ (mid.readReg64 .x9).toNat := by
      rw [cursor.count, entry.countAt, cursor.index, unsigned_index entry.short, unsigned_index (by have := entry.short; omega : n < 136)]
      omega
    have stepGuard : checked = (mid.setPState
        (Arm64.AddWithCarry64 (mid.readReg64 .x9) (~~~(mid.readReg64 .x3)) true).2).setPC (mid.pc + 8#64) := by
      simpa only [if_neg notDone] using copy_guard_effect mid
    have source : sourceByte checked = cpu.readReg64 .x2 + BitVec.ofNat 64 n := by
      rw [sourceByte, stepGuard, reg_set_pc, reg_set_flags, cursor.source, reg_set_pc, reg_set_flags, cursor.index]
    have dest : destinationByte checked = cpu.readReg64 .x8 + BitVec.ofNat 64 n := by
      rw [destinationByte, stepGuard, reg_set_pc, reg_set_flags, cursor.destination, reg_set_pc, reg_set_flags, cursor.index]
    have mem : checked.mem = mid.mem := by rw [stepGuard]; rfl
    have read : checked.mem.canRead (sourceByte checked) 1 = true := by
      rw [mem, source]
      exact cursor.readable _ _ (entry.read n (by omega))
    have write : checked.mem.canWrite (destinationByte checked) 1 = true := by
      rw [mem, dest, cursor.writable]
      exact entry.write n (by omega)
    have body := copy_body_effect checked read write
    let out := runRoundCode copyBody checked
    have nowByte : checked.mem.read8 (sourceByte checked) = cpu.mem.read8 (cpu.readReg64 .x2 + BitVec.ofNat 64 n) := by
      rw [mem, source]
      unfold Arm64.Memory.read8
      rw [cursor.outside _ (Nat.le_trans (by omega : n ≤ 136) (entry.separated n (by omega)))]
    have effect : out.mem = mid.mem.write8 (cpu.readReg64 .x8 + BitVec.ofNat 64 n)
        (cpu.mem.read8 (cpu.readReg64 .x2 + BitVec.ofNat 64 n)) := by
      change (runRoundCode copyBody checked).mem = _
      rw [body]
      change checked.mem.write8 (destinationByte checked) (checked.mem.read8 (sourceByte checked)) = _
      rw [dest, nowByte, mem]
    have guardLive : checked.status = .Running := by
      rw [stepGuard]
      exact cursor.status.trans running
    have bodyLive : out.status = .Running := by
      rw [show out = _ from body]
      exact guardLive
    have bodyPC : checked.pc = base + 0x84#64 := by
      rw [stepGuard]
      change mid.pc + 8#64 = _
      rw [cursor.pc, BitVec.add_assoc]
      rfl
    have guardPath := fragment_path (checked_fragment copy_fragments.1) cursor.pc guardLive
    have bodyPath := fragment_path (checked_fragment copy_fragments.2.1) bodyPC bodyLive
    have path : AddressPath base cpu (copyPrefix (n + 1)) :=
      cursor.path.append (guardPath.append bodyPath)
    simp only [copyPrefix, copyCycle, run_append]
    change CopyState base cpu out (n + 1)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, path⟩
    · change (runRoundCode copyBody checked).pc = _
      rw [body]
      change checked.pc + 0xfffffffffffffff8#64 = _
      rw [stepGuard]
      change mid.pc + 8#64 + 0xfffffffffffffff8#64 = _
      rw [BitVec.add_assoc]
      simpa using cursor.pc
    · change (runRoundCode copyBody checked).readReg64 .x9 = _
      rw [body, stepGuard]
      simp (config := { decide := true }) [Arm64.Reg.x9, cursor.index, BitVec.ofNat_add]
    · change (runRoundCode copyBody checked).readReg64 .x2 = _
      rw [body, stepGuard]
      simp (config := { decide := true }) [Arm64.Reg.x2, Arm64.Reg.x9, Arm64.Reg.x10, cursor.source]
    · change (runRoundCode copyBody checked).readReg64 .x8 = _
      rw [body, stepGuard]
      simp (config := { decide := true }) [Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, cursor.destination]
    · change (runRoundCode copyBody checked).readReg64 .x3 = _
      rw [body, stepGuard]
      simp (config := { decide := true }) [Arm64.Reg.x3, Arm64.Reg.x9, Arm64.Reg.x10, cursor.count]
    · change (runRoundCode copyBody checked).sp = _
      rw [body, stepGuard]
      exact cursor.stack
    · change (runRoundCode copyBody checked).status = _
      rw [body, stepGuard]
      exact cursor.status
    · intro j inside
      rw [effect, read8_write8]
      by_cases same : j = n
      · subst j; rw [if_pos rfl]
      · have distinct : cpu.readReg64 .x8 + BitVec.ofNat 64 j ≠ cpu.readReg64 .x8 + BitVec.ofNat 64 n := by
          intro hit
          have detected := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp hit)
          rw [unsigned_index (by omega : j < 136), unsigned_index (by omega : n < 136)] at detected
          exact same detected
        rw [if_neg distinct, cursor.bytes j (by omega)]
    · intro p outside
      rw [effect]
      have separate : p ≠ cpu.readReg64 .x8 + BitVec.ofNat 64 n := by
        intro hit
        rw [hit, address_delta, unsigned_index (by omega : n < 136)] at outside
        omega
      rw [cells_write8_outside _ _ _ _ separate]
      exact cursor.outside p (by omega)
    · intro p width allowed
      rw [effect]
      exact canRead_write8 _ _ _ _ _ (cursor.readable p width allowed)
    · intro p width
      rw [effect, canWrite_write8, cursor.writable]
    · intro r preserve
      change (runRoundCode copyBody checked).readReg64 r = _
      rw [body, stepGuard, ← cursor.kept r preserve]
      rcases preserve with rfl | rfl <;>
        simp (config := { decide := true }) [Arm64.Reg.x1, Arm64.Reg.lr, Arm64.Reg.x9, Arm64.Reg.x10]

def suffixMemory (cpu : Arm64.State) : Arm64.Memory :=
  paddingBytes cpu.mem (cpu.readReg64 .x8) (cpu.readReg64 .x3).toNat

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem suffix_effect (cpu : Arm64.State) (remaining : Nat) (short : remaining < 136)
    (count : cpu.readReg64 .x3 = BitVec.ofNat 64 remaining)
    (readFirst : cpu.mem.canRead (cpu.readReg64 .x8 + BitVec.ofNat 64 remaining) 1 = true)
    (readLast : cpu.mem.canRead (cpu.readReg64 .x8 + 135#64) 1 = true)
    (writeFirst : cpu.mem.canWrite (cpu.readReg64 .x8 + BitVec.ofNat 64 remaining) 1 = true)
    (writeLast : cpu.mem.canWrite (cpu.readReg64 .x8 + 135#64) 1 = true) :
    let out := runRoundCode suffixCode cpu
    out.pc = cpu.pc + 36#64 ∧ out.sp = cpu.sp ∧ out.status = cpu.status ∧
    out.readReg64 .x2 = cpu.readReg64 .x8 ∧ out.readReg64 .x3 = 136#64 ∧ out.readReg64 .x4 = 1#64 ∧
    (∀ r, r = Arm64.Reg.x1 ∨ r = Arm64.Reg.lr → out.readReg64 r = cpu.readReg64 r) ∧
    out.mem = paddingBytes cpu.mem (cpu.readReg64 .x8) remaining := by
  let a := cpu.readReg64 .x8 + BitVec.ofNat 64 remaining
  let b := cpu.readReg64 .x8 + 135#64
  let marked := cpu.mem.write8 a (cpu.mem.read8 a ^^^ 1#8)
  have secondRead : marked.canRead b 1 = true := canRead_write8 _ _ _ _ _ readLast
  have secondWrite : marked.canWrite b 1 = true := by simp [marked, b, writeLast]
  have byte (v : BitVec 8) (mask : BitVec 32) :
      ((v.setWidth 32 ^^^ mask).setWidth 64).setWidth 8 = v ^^^ mask.setWidth 8 := by
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 64), BitVec.setWidth_xor]
    simp
  have x8 : Arm64.Reg.x8 = .gpr 8#5 := rfl
  have x3 : Arm64.Reg.x3 = .gpr 3#5 := rfl
  have selected : cpu.readReg64 (.gpr 3#5) = BitVec.ofNat 64 remaining := count
  have firstRead : cpu.mem.canRead (cpu.readReg64 (.gpr 8#5) + BitVec.ofNat 64 remaining) 1 = true := readFirst
  have firstWrite : cpu.mem.canWrite (cpu.readReg64 (.gpr 8#5) + BitVec.ofNat 64 remaining) 1 = true := writeFirst
  simp (config := { decide := true }) [runRoundCode, suffixCode, Arm64.execInstWithSvc, Arm64.execLdr,
    Arm64.execStr, Arm64.execLogicalImm, Arm64.execLogicalShift, Arm64.evalLogical,
    Arm64.execMoveWide, Arm64.State.readReg32, Arm64.State.writeReg32, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
    Arm64.extendVal, Arm64.shiftVal, Arm64.shift64, Arm64.Memory.readSized, Arm64.Memory.writeSized,
    Arm64.Reg.x2, x3, Arm64.Reg.x4, x8, Arm64.Reg.x10, BitVec.truncate_eq_setWidth,
    BitVec.setWidth_setWidth_of_le, BitVec.setWidth_xor, selected, firstRead, firstWrite,
    a, b, marked, secondRead, secondWrite, paddingBytes, byte, BitVec.add_assoc]

def tailCode (remaining : Nat) : List Arm64.Instr :=
  zeroTailCode ++ tailSetup ++ copyPrefix remaining ++ copyGuard ++ suffixCode

structure TailEntry (base : Address) (cpu : Arm64.State) (message : ByteArray) : Prop where
  pc : cpu.pc = base + 0x50#64
  count : cpu.readReg64 .x3 = BitVec.ofNat 64 (message.size % RATE_256)
  access : RoundAccess cpu
  bytes : ∀ i < message.size % RATE_256, cpu.mem.read8 (cpu.readReg64 .x2 + BitVec.ofNat 64 i) =
    (byteAtOrZero message (RATE_256 * (message.size / RATE_256) + i)).toBitVec
  exposed : ∀ i < message.size % RATE_256, cpu.mem.canRead (cpu.readReg64 .x2 + BitVec.ofNat 64 i) 1 = true
  outside : ∀ i < message.size % RATE_256, 136 ≤ (cpu.readReg64 .x2 + BitVec.ofNat 64 i - (cpu.sp + 200#64)).toNat
  scratchWrite : ∀ i < 136, cpu.mem.canWrite (cpu.sp + 200#64 + BitVec.ofNat 64 i) 1 = true
  scratchRead : ∀ i < 136, cpu.mem.canRead (cpu.sp + 200#64 + BitVec.ofNat 64 i) 1 = true

structure TailExit (base : Address) (cpu out : Arm64.State) (message : ByteArray) : Prop where
  pc : out.pc = base + 0xb8#64
  stack : out.sp = cpu.sp
  status : out.status = cpu.status
  source : out.readReg64 .x2 = cpu.sp + 200#64
  count : out.readReg64 .x3 = 136#64
  last : out.readReg64 .x4 = 1#64
  words : ∀ i < 17, out.mem.read64 (wordAddress (cpu.sp + 200#64) i) = (finalLane message i).toBitVec
  outside : ∀ p, 136 ≤ (p - (cpu.sp + 200#64)).toNat → out.mem.cells p = cpu.mem.cells p
  reads : ∀ p width, cpu.mem.canRead p width = true → out.mem.canRead p width = true
  writes : ∀ p width, out.mem.canWrite p width = cpu.mem.canWrite p width
  kept : ∀ r, r = Arm64.Reg.x1 ∨ r = Arm64.Reg.lr → out.readReg64 r = cpu.readReg64 r

attribute [local irreducible] runRoundCode

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4200000 in
theorem prepare_tail {base : Address} (cpu : Arm64.State) (message : ByteArray)
    (entry : TailEntry base cpu message) (running : cpu.status = .Running) :
    TailExit base cpu (runRoundCode (tailCode (message.size % RATE_256)) cpu) message ∧
    AddressPath base cpu (tailCode (message.size % RATE_256)) := by
  let length := message.size % RATE_256
  let start := RATE_256 * (message.size / RATE_256)
  let scratch := cpu.sp + 200#64
  let zeroed := writeWords cpu.mem scratch (fun _ => 0#64) 17
  have short : length < 136 := Nat.mod_lt _ (by decide)
  let cleared := runRoundCode zeroTailCode cpu
  have first : cleared = (cpu.setMem zeroed).setPC (cpu.pc + 36#64) :=
    zero_region_effect cpu entry.access 25 8 (by decide)
  let initial := runRoundCode tailSetup cleared
  have second : initial = ((cleared.writeReg64 .x8 (cleared.sp + 200#64)).writeReg64 .x9 0#64).setPC
      (cleared.pc + 8#64) := tail_setup_effect cleared
  have initializedPC : initial.pc = base + 0x7c#64 := by
    rw [second, first]
    change cpu.pc + 36#64 + 8#64 = _
    rw [entry.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have mem : initial.mem = zeroed := by rw [second, first]; rfl
  have buffer : initial.readReg64 .x8 = scratch := by
    rw [second, first]
    simp (config := { decide := true }) [Arm64.Reg.x8, Arm64.Reg.x9, scratch]
  have source : initial.readReg64 .x2 = cpu.readReg64 .x2 := by
    rw [second, first]
    simp (config := { decide := true }) [Arm64.Reg.x2, Arm64.Reg.x8, Arm64.Reg.x9]
  have lengthAt : initial.readReg64 .x3 = BitVec.ofNat 64 length := by
    rw [second, first]
    simpa (config := { decide := true }) [Arm64.Reg.x3, Arm64.Reg.x8, Arm64.Reg.x9] using entry.count
  have readZero (p : Address) (width : Nat) (granted : cpu.mem.canRead p width = true) :
      initial.mem.canRead p width = true := by
    rw [mem]
    exact writeWords_canRead _ _ _ _ _ _ granted
  have writeZero (p : Address) (width : Nat) : initial.mem.canWrite p width = cpu.mem.canWrite p width := by
    rw [mem]
    exact writeWords_canWrite _ _ _ _ _ _
  have ready : CopyEntry base initial length := by
    refine ⟨initializedPC, lengthAt, short, ?_, ?_, ?_, ?_⟩
    · rw [second]
      simp [Arm64.Reg.x9]
    · intro i inside
      rw [source]
      exact readZero _ _ (entry.exposed i inside)
    · intro i inside
      rw [buffer, writeZero]
      exact entry.scratchWrite i (by omega)
    · intro i inside
      rw [buffer, source]
      exact entry.outside i inside
  let copied := runRoundCode (copyPrefix length) initial
  have initLive : initial.status = .Running := by rw [second, first]; exact running
  have copying := copy_prefix initial length length ready (by omega) initLive
  let exit := runRoundCode copyGuard copied
  have finished : (copied.readReg64 .x3).toNat ≤ (copied.readReg64 .x9).toNat := by
    rw [copying.count, lengthAt, copying.index]
  have jumped : exit =
      (copied.setPState (Arm64.AddWithCarry64 (copied.readReg64 .x9) (~~~(copied.readReg64 .x3)) true).2).setPC
        (base + 0x94#64) := by
    have j := copy_guard_effect copied
    dsimp only at j
    rw [if_pos finished, copying.pc, BitVec.add_assoc] at j
    exact j
  have copyMemory : exit.mem = copied.mem := by rw [jumped]; rfl
  have exitBuf : exit.readReg64 .x8 = scratch := by
    rw [jumped, reg_set_pc, reg_set_flags, copying.destination, buffer]
  have exitCount : exit.readReg64 .x3 = BitVec.ofNat 64 length := by
    rw [jumped, reg_set_pc, reg_set_flags, copying.count, lengthAt]
  have nowRead (p : Address) (width : Nat) (granted : cpu.mem.canRead p width = true) :
      exit.mem.canRead p width = true := by
    rw [copyMemory]
    exact copying.readable _ _ (readZero _ _ granted)
  have nowWrite (p : Address) (width : Nat) :
      exit.mem.canWrite p width = cpu.mem.canWrite p width := by
    rw [copyMemory, copying.writable, writeZero]
  have beforePadding (i : Nat) (inside : i < 136) :
      exit.mem.read8 (scratch + BitVec.ofNat 64 i) = (byteAtOrZero message (start + i)).toBitVec := by
    rw [copyMemory]
    by_cases copiedByte : i < length
    · have followed := copying.bytes i copiedByte
      rw [buffer, source] at followed
      rw [followed, ← entry.bytes i copiedByte, mem]
      unfold zeroed Arm64.Memory.read8
      rw [writeWords_outside cpu.mem scratch (fun _ => 0#64) 17 _ (entry.outside i copiedByte)]
    · have atAddress : (scratch + BitVec.ofNat 64 i - scratch).toNat = i := by
        rw [address_delta, unsigned_index inside]
      have keep := copying.outside (scratch + BitVec.ofNat 64 i) (by rw [buffer, atAddress]; omega)
      have zero : copied.mem.read8 (scratch + BitVec.ofNat 64 i) = 0#8 := by
        have read : copied.mem.read8 (scratch + BitVec.ofNat 64 i) =
            initial.mem.read8 (scratch + BitVec.ofNat 64 i) := by
          change copied.mem.cells _ = _ at keep
          unfold Arm64.Memory.read8
          rw [keep]
        rw [read, mem]
        have wrote := writeWords_byte cpu.mem scratch (fun _ => 0#64) 17 (i / 8) ⟨i % 8, by omega⟩
          (by omega) (by decide)
        simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (i / 8) + i % 8 = i by omega,
          BitVec.extractLsb'_zero] using wrote
      have atEnd : ¬ start + i < message.size := by
        have division := Nat.div_add_mod message.size RATE_256
        change start + length = message.size at division
        omega
      simpa only [byteAtOrZero, dif_neg atEnd] using zero
  let out := runRoundCode suffixCode exit
  obtain ⟨atAbsorb, stack, status, holder, count, last, kept, marked⟩ := suffix_effect exit length short exitCount
    (by rw [exitBuf]; exact nowRead _ _ (entry.scratchRead length short))
    (by rw [exitBuf]; exact nowRead _ _ (entry.scratchRead 135 (by decide)))
    (by rw [exitBuf, nowWrite]; exact entry.scratchWrite length short)
    (by rw [exitBuf, nowWrite]; exact entry.scratchWrite 135 (by decide))
  have changes : out.mem = paddingBytes exit.mem scratch length := by
    rw [exitBuf] at marked
    exact marked
  have afterGuard : exit.status = .Running := by
    rw [jumped]
    exact copying.status.trans initLive
  have atSuffix : exit.pc = base + 0x94#64 := by rw [jumped]; rfl
  have setupPath : AddressPath base cpu (zeroTailCode ++ tailSetup) := fragment_path
    (checked_fragment tail_setup_fragment) entry.pc (by rw [run_append]; exact initLive)
  have guardPath : AddressPath base copied copyGuard :=
    fragment_path (checked_fragment copy_fragments.1) copying.pc afterGuard
  have suffixPath : AddressPath base exit suffixCode :=
    fragment_path (checked_fragment copy_fragments.2.2) atSuffix (status.trans afterGuard)
  have path : AddressPath base cpu (tailCode length) := by
    unfold tailCode
    refine ((setupPath.append ?_).append ?_).append ?_
    · rw [run_append]; exact copying.path
    · simp only [run_append]; exact guardPath
    · simp only [run_append]; exact suffixPath
  refine ⟨?_, path⟩
  simp only [tailCode, run_append]
  change TailExit base cpu out message
  refine ⟨?_, ?_, ?_, holder.trans exitBuf, count, last, ?_, ?_, ?_, ?_, ?_⟩
  · rw [atAbsorb, jumped]
    change base + 0x94#64 + 36#64 = _
    rw [BitVec.add_assoc]
    rfl
  · rw [stack, jumped]
    change copied.sp = cpu.sp
    rw [copying.stack, second, first]
    rfl
  · rw [status, jumped]
    change copied.status = cpu.status
    rw [copying.status, second, first]
    rfl
  · intro i inside
    apply finalLane_bits
    intro k
    have fit : 8 * i + k.val < 136 := by have := k.isLt; omega
    rw [wordAddress_byte, changes, paddingBytes_read _ _ short fit, beforePadding _ fit]
    rw [Nat.add_assoc]
    rfl
  · intro p outside
    have apart (i : Nat) (fit : i < 136) : p ≠ scratch + BitVec.ofNat 64 i := by
      intro hit
      rw [hit, address_delta, unsigned_index fit] at outside
      omega
    rw [changes, paddingBytes, cells_write8_outside _ _ _ _ (apart 135 (by decide)),
      cells_write8_outside _ _ _ _ (apart length short), copyMemory,
      copying.outside p (by rw [buffer]; exact Nat.le_trans (by omega : length ≤ 136) outside), mem, writeWords_outside _ _ _ 17 _ outside]
  · intro p width granted
    rw [changes]
    exact canRead_write8 _ _ _ _ _ (canRead_write8 _ _ _ _ _ (nowRead p width granted))
  · intro p width
    rw [changes]
    simp [paddingBytes, canWrite_write8, nowWrite]
  · intro r preserve
    rw [kept r preserve, jumped, reg_set_pc, reg_set_flags, copying.kept r preserve, second, first]
    rcases preserve with rfl | rfl <;>
      simp (config := { decide := true }) [Arm64.Reg.x1, Arm64.Reg.lr, Arm64.Reg.x8, Arm64.Reg.x9]

end Crypto.Keccak256.ARM64
