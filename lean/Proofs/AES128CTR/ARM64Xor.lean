import Proofs.AES128CTR.ARM64Code
import Proofs.ChaCha20.ARM64XorChunk
import Proofs.Poly1305.ARM64Replay

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add addWithCarry64_sub carry64_sub_ge)
open Crypto.ChaCha20.ARM64 (CopyWidth)
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)
open Crypto.Poly1305.ARM64 (run_append)

def xorOffset : CopyWidth → Nat
  | .word => 0xa4
  | .byte => 0xc0

def xorCode (width : CopyWidth) : List Arm64.Instr :=
  let stride := BitVec.ofNat 64 width.bytes
  [.ldr width.regWidth width.memoryWidth false .x11 (.PostIndex .x20 stride),
   .ldr width.regWidth width.memoryWidth false .x12 (.PostIndex .x10 stride),
   .logicalShift width.regWidth .EOR .x11 .x11 .x12 .LSL 0,
   .str width.memoryWidth .x11 (.PostIndex .x21 stride),
   .addSubImm .W64 .SUB .x9 .x9 width.delta false]

set_option maxRecDepth 4096 in
theorem xor_bound (width : CopyWidth) :
    checkStraightLine (routineImage ctrXorInstructions) (xorOffset width) (xorCode width) = true := by
  cases width <;> decide +kernel

structure XorGrants (width : CopyWidth) (s : Arm64.State) : Prop where
  source : s.mem.canRead (s.readReg64 .x20) width.bytes = true
  stream : s.mem.canRead (s.readReg64 .x10) width.bytes = true
  target : s.mem.canWrite (s.readReg64 .x21) width.bytes = true

def CopyRegisters (s out : Arm64.State) : Prop :=
  out.readReg64 .x19 = s.readReg64 .x19 ∧ out.readReg64 .x23 = s.readReg64 .x23 ∧
    out.readReg64 .x24 = s.readReg64 .x24 ∧ out.readReg64 .x25 = s.readReg64 .x25

theorem CopyRegisters.refl (s : Arm64.State) : CopyRegisters s s := ⟨rfl, rfl, rfl, rfl⟩

theorem CopyRegisters.trans {s t u : Arm64.State} (h : CopyRegisters s t) (k : CopyRegisters t u) :
    CopyRegisters s u := ⟨k.1.trans h.1, k.2.1.trans h.2.1, k.2.2.1.trans h.2.2.1, k.2.2.2.trans h.2.2.2⟩

theorem CopyRegisters.of_regs {s t : Arm64.State} (h : t.regs = s.regs) : CopyRegisters s t := by
  simp [CopyRegisters, Arm64.State.readReg64, h]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2100000 in
theorem xor_effect (width : CopyWidth) (s : Arm64.State) (grants : XorGrants width s) :
    let out := runDecoded (xorCode width) s
    let stride := BitVec.ofNat 64 width.bytes
    out.mem = width.resultMemory s.mem (s.readReg64 .x20) (s.readReg64 .x10) (s.readReg64 .x21) ∧
      out.readReg64 .x20 = s.readReg64 .x20 + stride ∧ out.readReg64 .x10 = s.readReg64 .x10 + stride ∧
      out.readReg64 .x21 = s.readReg64 .x21 + stride ∧ out.readReg64 .x9 = s.readReg64 .x9 - stride ∧
      out.readReg64 .x22 = s.readReg64 .x22 ∧ out.sp = s.sp ∧
      out.status = s.status ∧ out.pc = s.pc + 20#64 := by
  obtain ⟨source, stream, target⟩ := grants
  cases width <;>
    simp (config := {decide := true}) [CopyWidth.bytes, CopyWidth.memoryWidth, Arm64.MemWidth.bytes,
      Arm64.Reg.x20, Arm64.Reg.x10, Arm64.Reg.x21] at source stream target
  all_goals
    simp (config := {decide := true}) [xorCode, runDecoded, CopyWidth.regWidth, CopyWidth.memoryWidth,
      CopyWidth.bytes, CopyWidth.delta, CopyWidth.resultMemory, Arm64.execInstWithSvc, Arm64.execLdr,
      Arm64.execStr, Arm64.evalLogical, Arm64.evalAddSub, Arm64.evalAddrMode, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.shiftVal, Arm64.shift64, Arm64.shift32,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg32, Arm64.Memory.readSized,
      Arm64.Memory.writeSized, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12,
      Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22,
      BitVec.truncate_eq_setWidth, source, stream, target, BitVec.add_assoc]
  case byte => exact addWithCarry64_sub _ 1#64
  case word => exact addWithCarry64_sub _ 8#64

set_option maxRecDepth 4096 in
private theorem xor_instruction_frame (w : CopyWidth) (i : Arm64.Instr) (member : i ∈ xorCode w) (s : Arm64.State) :
    CopyRegisters s (Arm64.execInstWithSvc Arm64.noSyscalls i s) := by
  cases w <;> simp only [xorCode, List.mem_cons, List.not_mem_nil, or_false] at member
  all_goals rcases member with h | h | h | h | h
  all_goals subst i
  all_goals
    simp only [Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execStr, Arm64.execAddSubImm,
      Arm64.execLogicalShift, Arm64.evalAddrMode]
  all_goals repeat' split
  all_goals
    simp (config := {decide := true}) [CopyRegisters, CopyWidth.regWidth, Arm64.State.readReg64,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setMem,
      Arm64.State.setStatus, Arm64.State.setPState, Arm64.RegFile.read, Arm64.RegFile.write]

private theorem xor_code_frame (w : CopyWidth) (s : Arm64.State) :
    CopyRegisters s (runDecoded (xorCode w) s) := by
  have steps (code : List Arm64.Instr) (included : ∀ i ∈ code, i ∈ xorCode w) (cursor : Arm64.State) :
      CopyRegisters cursor (runDecoded code cursor) := by
    induction code generalizing cursor with
    | nil => exact CopyRegisters.refl _
    | cons first rest ih =>
      exact (xor_instruction_frame w first (included first (by simp)) cursor).trans
        (ih (fun i h => included i (by simp [h])) (Arm64.execInstWithSvc Arm64.noSyscalls first cursor))
  exact steps (xorCode w) (fun _ h => h) s

def copySetup : List Arm64.Instr :=
  [.moveWide .W64 .MOVZ .x9 64#16 0,
    .addSubShift .W64 .SUBS .xzr .x22 .x9 .LSL 0,
    .condSelect .W64 .CSEL .x9 .x22 .x9 .CC,
    .addSubShift .W64 .SUB .x22 .x22 .x9 .LSL 0,
    .addSubImm .W64 .ADD .x10 .sp 0#12 false]

def copyGuard : CopyWidth → List Arm64.Instr
  | .word => [.addSubImm .W64 .SUBS .xzr .x9 8#12 false, .bCond .CC 28#64]
  | .byte => [.cbz .W64 false .x9 (-124#64)]

def copyRepeatDistance : CopyWidth → BitVec 64
  | .word => -28#64
  | .byte => -24#64

def copyRepeat (width : CopyWidth) : Arm64.Instr := .b (copyRepeatDistance width)

set_option maxRecDepth 4096 in
theorem copy_control_bound :
    ((ctrXorInstructions.drop (0x88 / 4)).take 5).mapM decodeChunk = some copySetup ∧
    ((ctrXorInstructions.drop (0x9c / 4)).take 8).mapM decodeChunk = some (copyGuard .word ++ xorCode .word ++ [copyRepeat .word]) ∧
    ((ctrXorInstructions.drop (0xbc / 4)).take 7).mapM decodeChunk = some (copyGuard .byte ++ xorCode .byte ++ [copyRepeat .byte]) := by
  decide +kernel

theorem copy_setup_effect (s : Arm64.State) :
    let out := runDecoded copySetup s
    let count := min 64 (s.readReg64 .x22).toNat
    out.readReg64 .x9 = BitVec.ofNat 64 count ∧
      out.readReg64 .x22 = s.readReg64 .x22 - BitVec.ofNat 64 count ∧
      out.readReg64 .x10 = s.sp ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧
      out.readReg64 .x21 = s.readReg64 .x21 ∧ out.mem = s.mem ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 20#64 ∧ CopyRegisters s out := by
  have carry := carry64_sub_ge (s.regs.regs 22#5) 64#64
  change (Arm64.AddWithCarry64 (s.regs.regs 22#5) 18446744073709551551#64 true).2.c =
    decide (64 ≤ (s.regs.regs 22#5).toNat) at carry
  by_cases full : 64 ≤ (s.regs.regs 22#5).toNat
  · simp (config := {decide := true}) [copySetup, runDecoded, Arm64.execInstWithSvc, Arm64.execMoveWide,
      Arm64.execAddSubImm, Arm64.execAddSubShift, Arm64.execCondSelect, Arm64.evalAddSub,
      Arm64.shiftVal, Arm64.shift64, Arm64.ConditionHolds, Arm64.State.setPState, Arm64.State.advancePC,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add,
      carry, full, BitVec.add_assoc, CopyRegisters]
    exact addWithCarry64_sub _ 64#64
  · have chunk : min 64 (s.regs.regs 22#5).toNat = (s.regs.regs 22#5).toNat := Nat.min_eq_right (by omega)
    simp (config := {decide := true}) [copySetup, runDecoded, Arm64.execInstWithSvc, Arm64.execMoveWide,
      Arm64.execAddSubImm, Arm64.execAddSubShift, Arm64.execCondSelect, Arm64.evalAddSub,
      Arm64.shiftVal, Arm64.shift64, Arm64.ConditionHolds, Arm64.State.setPState, Arm64.State.advancePC,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, addWithCarry64_sub,
      carry, full, chunk, BitVec.add_assoc, CopyRegisters]

theorem copy_guard_effect (width : CopyWidth) (s : Arm64.State) :
    let out := runDecoded (copyGuard width) s
    out.mem = s.mem ∧ out.regs = s.regs ∧ out.sp = s.sp ∧ out.status = s.status ∧
      out.pc = s.pc + (if (s.readReg64 .x9).toNat < width.bytes then
        (match width with | .word => 32#64 | .byte => -124#64)
        else (match width with | .word => 8#64 | .byte => 4#64)) := by
  cases width with
  | word =>
    have flag := carry64_sub_ge (s.readReg64 .x9) 8#64
    change (Arm64.AddWithCarry64 (s.readReg64 .x9) 18446744073709551607#64 true).2.c =
      decide (8 ≤ (s.readReg64 .x9).toNat) at flag
    by_cases enough : 8 ≤ (s.readReg64 .x9).toNat
    all_goals
      simp [copyGuard, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
        Arm64.ConditionHolds, Arm64.State.setPState, Arm64.State.setPC, Arm64.State.advancePC,
        Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64, flag, enough,
        Nat.not_lt.mpr, Nat.lt_of_not_ge, CopyWidth.bytes, CopyWidth.memoryWidth, Arm64.MemWidth.bytes,
        BitVec.add_assoc]
  | byte =>
    have zero : (s.readReg64 .x9).toNat < 1 ↔ s.readReg64 .x9 = 0#64 := by
      rw [Nat.lt_one_iff, BitVec.toNat_eq]
      rfl
    by_cases empty : s.readReg64 .x9 = 0#64 <;>
      simp [copyGuard, runDecoded, Arm64.execInstWithSvc, Arm64.State.readReg, Arm64.State.setPC,
        Arm64.State.advancePC, CopyWidth.bytes, CopyWidth.memoryWidth, Arm64.MemWidth.bytes, zero, empty]

def runCopyStep (width : CopyWidth) (s : Arm64.State) : Arm64.State :=
  runDecoded (copyGuard width ++ xorCode width ++ [copyRepeat width]) s

set_option maxRecDepth 4096 in
theorem copy_step_effect (width : CopyWidth) (s : Arm64.State) (grants : XorGrants width s)
    (enough : width.bytes ≤ (s.readReg64 .x9).toNat) :
    let out := runCopyStep width s
    let stride := BitVec.ofNat 64 width.bytes
    out.mem = width.resultMemory s.mem (s.readReg64 .x20) (s.readReg64 .x10) (s.readReg64 .x21) ∧
      out.readReg64 .x20 = s.readReg64 .x20 + stride ∧ out.readReg64 .x10 = s.readReg64 .x10 + stride ∧
      out.readReg64 .x21 = s.readReg64 .x21 + stride ∧ out.readReg64 .x9 = s.readReg64 .x9 - stride ∧
      out.readReg64 .x22 = s.readReg64 .x22 ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc ∧
      CopyRegisters s out := by
  let checked := runDecoded (copyGuard width) s
  obtain ⟨mem, regs, stack, live, pc⟩ := copy_guard_effect width s
  change checked.mem = s.mem at mem
  have kept (r : Arm64.Reg) (id : BitVec 5) (hr : r = .gpr id) :
      checked.readReg64 r = s.readReg64 r := by
    subst r
    change checked.regs = s.regs at regs
    simp only [Arm64.State.readReg64, regs]
  have load := kept .x20 20 rfl
  have target := kept .x21 21 rfl
  have stream := kept .x10 10 rfl
  have count := kept .x9 9 rfl
  have left := kept .x22 22 rfl
  have grants' : XorGrants width checked := by
    constructor
    · simpa only [mem, load] using grants.source
    · simpa only [mem, stream] using grants.stream
    · simpa only [mem, target] using grants.target
  obtain ⟨written, src, ks, dst, todo, remains, sp, status, after⟩ := xor_effect width checked grants'
  have frame := xor_code_frame width checked
  have repeatEffect (cpu : Arm64.State) : runDecoded [copyRepeat width] cpu =
      cpu.setPC (cpu.pc + copyRepeatDistance width) := rfl
  unfold runCopyStep
  rw [run_append, run_append, repeatEffect]
  refine ⟨?_, ?_, ?_, ?_, ?_, remains.trans left, sp.trans stack, status.trans live, ?_,
    (CopyRegisters.of_regs regs).trans frame⟩
  · change (runDecoded (xorCode width) checked).mem = _
    rw [written, mem, load, stream, target]
  · exact src.trans (congrArg (fun a => a + BitVec.ofNat 64 width.bytes) load)
  · exact ks.trans (congrArg (fun a => a + BitVec.ofNat 64 width.bytes) stream)
  · exact dst.trans (congrArg (fun a => a + BitVec.ofNat 64 width.bytes) target)
  · exact todo.trans (congrArg (fun a => a - BitVec.ofNat 64 width.bytes) count)
  · change (runDecoded (xorCode width) checked).pc + _ = _
    rw [after, pc, if_neg (Nat.not_lt.mpr enough)]
    cases width <;> simp [copyRepeatDistance, BitVec.add_assoc]

end Crypto.AES128CTR.ARM64
