import Models.SHA512CallerRebindImage
import Proofs.SHA512Blocks.ARM64Subcall
import Proofs.HMACSHA256.ARM64Return

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add address_delta instructionObservation loaded_fetch_of_fetch)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Poly1305.ARM64 (routineImage decodeAt checkStraightLine Replay)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)

def wrapper := routineImage Crypto.SHA512CallerRebindImage.ARM64.entry
def update := routineImage Crypto.SHA512CallerRebindImage.ARM64.update
def final := routineImage Crypto.SHA512CallerRebindImage.ARM64.final

def initOffset : Nat := 112
def updateOffset : Nat := 160
def finalOffset : Nat := 464
def blocksOffset : Nat := 704
def countLiteralOffset : Nat := 2344

theorem wrapper_calls :
    decodeAt wrapper 44 = some (.bl (BitVec.ofNat 64 (initOffset - 44))) ∧
    decodeAt wrapper 56 = some (.bl (BitVec.ofNat 64 (updateOffset - 56))) ∧
    decodeAt wrapper 68 = some (.bl (BitVec.ofNat 64 (finalOffset - 68))) := by
  decide +kernel

theorem update_calls :
    decodeAt update 136 = some (.bl (BitVec.ofNat 64 (blocksOffset - (updateOffset + 136)))) ∧
    decodeAt update 176 = some (.bl (BitVec.ofNat 64 (blocksOffset - (updateOffset + 176)))) ∧
    decodeAt update 288 = some (.bl (BitVec.ofNat 64 (blocksOffset - (updateOffset + 288)))) := by
  decide +kernel

theorem final_calls :
    decodeAt final 104 = some (.bl (BitVec.ofNat 64 (blocksOffset - (finalOffset + 104)))) ∧
    decodeAt final 164 = some (.bl (BitVec.ofNat 64 (blocksOffset - (finalOffset + 164)))) := by
  decide +kernel

theorem update_frame :
    checkStraightLine update 0 (saveCode 112#64) = true ∧
    checkStraightLine update 212 (restoreCode 112#64) = true := by
  decide +kernel

def storeCount : Arm64.Instr := .str .X64 .x2 (.Offset .sp 96#64)
def pointCount : Arm64.Instr := .addSubImm .W64 .ADD .x2 .sp 96#12 false

theorem update_count_slot :
    checkStraightLine update 168 [storeCount, pointCount] = true := by decide +kernel

def staticCount (origin : Nat) : Arm64.Instr :=
  .adr false .x2 (BitVec.ofNat 64 (countLiteralOffset - origin))

theorem count_literal_sites :
    decodeAt update 132 = some (staticCount (updateOffset + 132)) ∧
    decodeAt update 284 = some (staticCount (updateOffset + 284)) ∧
    decodeAt final 100 = some (staticCount (finalOffset + 100)) ∧
    decodeAt final 160 = some (staticCount (finalOffset + 160)) := by
  decide +kernel

structure BranchView (s t : Arm64.State) (delta : Word) : Prop where
  target : t.pc = s.pc + delta
  link : t.readReg64 .lr = s.pc + 4#64
  frame : t.sp = s.sp
  memory : t.mem = s.mem
  status : t.status = s.status
  hash : t.readReg64 .x0 = s.readReg64 .x0
  data : t.readReg64 .x1 = s.readReg64 .x1
  countPointer : t.readReg64 .x2 = s.readReg64 .x2

theorem branch_effect (s : Arm64.State) (delta : Word) : BranchView s (runDecoded [.bl delta] s) delta := by
  constructor <;>
    simp (config := {decide := true}) [runDecoded, Arm64.execInstWithSvc, Arm64.State.writeReg64,
      Arm64.State.readReg64, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]

structure CountView (s t : Arm64.State) (address value : Word) : Prop where
  pointer : t.readReg64 .x2 = address
  loaded : t.mem.read64 address = value
  pc : t.pc = s.pc + 8#64
  stack : t.sp = s.sp
  state : t.readReg64 .x0 = s.readReg64 .x0
  data : t.readReg64 .x1 = s.readReg64 .x1
  status : t.status = s.status
  frame : t.mem = s.mem.write64 address value

set_option maxRecDepth 8192 in
theorem store_count (s : Arm64.State) (stack : s.spAligned = true)
    (writable : s.mem.canWrite (s.sp + 96#64) 8 = true) :
    CountView s (runDecoded [storeCount, pointCount] s) (s.sp + 96#64) (s.readReg64 .x2) := by
  have act : runDecoded [storeCount, pointCount] s =
      { s.writeReg64 .x2 (s.sp + 96#64) with
        pc := s.pc + 8#64
        mem := s.mem.write64 (s.sp + 96#64) (s.readReg64 .x2) } := by
    simp [storeCount, pointCount, runDecoded, Arm64.execInstWithSvc, Arm64.execStr, Arm64.evalAddrMode,
      Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.State.readReg,
      Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.setMem,
      Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.writeSized,
      stack, writable, Arm64.evalAddSub, addWithCarry64_add, BitVec.add_assoc]
  rw [act]
  constructor <;>
    simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.RegFile.read, Arm64.RegFile.write]
  have stored := Crypto.HMACSHA256.ARM64.writeWords_word s.mem (s.sp + 96#64)
    (fun _ => s.regs.regs 2#5) 1 0 (by decide) (by decide)
  simpa only [Crypto.HMACSHA256.ARM64.writeWords, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using stored

theorem literal_count (s : Arm64.State) (origin : Nat) (base : Word)
    (pc : s.pc = base + BitVec.ofNat 64 origin) (fit : origin ≤ countLiteralOffset)
    (literal : s.mem.read64 (base + BitVec.ofNat 64 countLiteralOffset) = 1#64) :
    let t := runDecoded [staticCount origin] s
    t.readReg64 .x2 = base + BitVec.ofNat 64 countLiteralOffset ∧
    t.mem.read64 (t.readReg64 .x2) = 1#64 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status := by
  have target : s.pc + BitVec.ofNat 64 (countLiteralOffset - origin) =
      base + BitVec.ofNat 64 countLiteralOffset := by
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le fit]
  let result := runDecoded [staticCount origin] s
  have act : result = (s.writeReg64 .x2 (s.pc + BitVec.ofNat 64 (countLiteralOffset - origin))).advancePC := rfl
  have address : result.readReg64 .x2 = base + BitVec.ofNat 64 countLiteralOffset := by
    rw [act, ← target]
    simp (config := {decide := true}) [Arm64.State.advancePC, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.RegFile.read, Arm64.RegFile.write]
  have mem : result.mem = s.mem := by rw [act]; rfl
  have sp : result.sp = s.sp := by rw [act]; rfl
  have status : result.status = s.status := by rw [act]; rfl
  refine ⟨address, ?_, mem, sp, status⟩
  rw [address, mem]
  exact literal

theorem checked_branch {bytes : List (Array UInt8)} {base : Word} {s : Arm64.State}
    {off : Nat} {delta : Word} (fits : off < 2 ^ 64)
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (checked : decodeAt (routineImage bytes) off = some (.bl delta))
    (text : (routineImage bytes base).CodeLoaded s.mem) (live : s.status = .Running) :
    Replay (routineImage bytes base) s [.bl delta] [instructionObservation (.bl delta) s]
      (runDecoded [.bl delta] s) := by
  have offset : (s.pc - base).toNat = off := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  have decoded : (routineImage bytes base).fetch s.pc = some (.bl delta) := by
    change ((routineImage bytes base).readWordOff (s.pc - base).toNat).bind Arm64.decode = _
    rw [offset]
    exact checked
  have next := branch_effect s delta
  exact .step live decoded (loaded_fetch_of_fetch text decoded) (.nil _ (next.status.trans live))

theorem update_direct_count (s : Arm64.State) (aligned : s.spAligned = true)
    (write : s.mem.canWrite (s.sp + 96#64) 8 = true) :
    let ready := runDecoded [storeCount, pointCount] s
    let entry := runDecoded [.bl (BitVec.ofNat 64 (blocksOffset - (updateOffset + 176)))] ready
    ARM64.countValue entry = s.readReg64 .x2 ∧
      entry.readReg64 .x2 = s.sp + 96#64 ∧
      entry.readReg64 .x0 = s.readReg64 .x0 ∧
      entry.readReg64 .x1 = s.readReg64 .x1 ∧
      entry.sp = s.sp ∧ entry.status = s.status := by
  let ready := runDecoded [storeCount, pointCount] s
  let delta := BitVec.ofNat 64 (blocksOffset - (updateOffset + 176))
  let entry := runDecoded [.bl delta] ready
  have count := store_count s aligned write
  have jump := branch_effect ready delta
  refine ⟨?_, jump.countPointer.trans count.pointer, jump.hash.trans count.state,
    jump.data.trans count.data, jump.frame.trans count.stack, jump.status.trans count.status⟩
  change ARM64.countValue entry = _
  unfold ARM64.countValue
  rw [show entry.mem = _ from jump.memory, show entry.readReg64 .x2 = _ from jump.countPointer, count.pointer]
  exact count.loaded

theorem final_short_count (s : Arm64.State) (base : Word)
    (pc : s.pc = base + BitVec.ofNat 64 (finalOffset + 160))
    (literal : s.mem.read64 (base + BitVec.ofNat 64 countLiteralOffset) = 1#64) :
    let ready := runDecoded [staticCount (finalOffset + 160)] s
    let entry := runDecoded [.bl (BitVec.ofNat 64 (blocksOffset - (finalOffset + 164)))] ready
    ARM64.countValue entry = 1#64 ∧ entry.readReg64 .x2 = base + BitVec.ofNat 64 countLiteralOffset ∧
      entry.mem = s.mem ∧ entry.sp = s.sp ∧ entry.status = s.status := by
  let ready := runDecoded [staticCount (finalOffset + 160)] s
  let delta := BitVec.ofNat 64 (blocksOffset - (finalOffset + 164))
  let entry := runDecoded [.bl delta] ready
  have resolved := literal_count s (finalOffset + 160) base pc (by decide) literal
  have jump := branch_effect ready delta
  refine ⟨?_, jump.countPointer.trans resolved.1, jump.memory.trans resolved.2.2.1,
    jump.frame.trans resolved.2.2.2.1, jump.status.trans resolved.2.2.2.2⟩
  change ARM64.countValue entry = 1#64
  unfold ARM64.countValue
  rw [show entry.mem = _ from jump.memory, show entry.readReg64 .x2 = _ from jump.countPointer]
  exact resolved.2.1

end Crypto.SHA512Blocks.ARM64.Caller
