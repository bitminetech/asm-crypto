import Proofs.Poly1305.ARM64Code
import Proofs.Poly1305.State
import Proofs.ChaCha20.ARM64Round
import Proofs.ARM64.ImportedArithmetic
import Proofs.ARM64.ImportedFetchExecution

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (writeWords)

def initLoad : List Arm64.Instr :=
  [.ldp .W64 false .x2 .x3 (.Offset .x0 0),
   .ldp .W64 false .x4 .x5 (.Offset .x0 16)]

def initClamp : List Arm64.Instr :=
  [.moveWide .W64 .MOVZ .x6 0xffff 0,
   .moveWide .W64 .MOVK .x6 0x0fff 16,
   .moveWide .W64 .MOVK .x6 0xfffc 32,
   .moveWide .W64 .MOVK .x6 0x0fff 48,
   .logicalShift .W64 .AND .x2 .x2 .x6 .LSL 0,
   .moveWide .W64 .MOVZ .x6 0xfffc 0,
   .moveWide .W64 .MOVK .x6 0x0fff 16,
   .moveWide .W64 .MOVK .x6 0xfffc 32,
   .moveWide .W64 .MOVK .x6 0x0fff 48,
   .logicalShift .W64 .AND .x3 .x3 .x6 .LSL 0,
   .addSubShift .W64 .ADD .x6 .x3 .x3 .LSR 2]

def initStores : List Arm64.Instr :=
  [.stp .W64 .xzr .xzr (.Offset .x1 0),
   .str .X64 .xzr (.Offset .x1 16),
   .stp .W64 .x2 .x3 (.Offset .x1 24),
   .str .X64 .x6 (.Offset .x1 40),
   .stp .W64 .x4 .x5 (.Offset .x1 48),
   .moveWide .W64 .MOVZ .x0 0 0]

def initProgram : List Arm64.Instr := initLoad ++ initClamp ++ initStores ++ [.ret .lr]

theorem init_program_decoded :
    initInstructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some initProgram := by
  decide +kernel

structure InitMemory (s : Arm64.State) : Prop where
  key : ∀ i < 4, s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 (i * 8)) 8 = true
  out : ∀ i < 8, s.mem.canWrite (s.readReg64 .x1 + BitVec.ofNat 64 (i * 8)) 8 = true

def loadedKey (s : Arm64.State) : Arm64.State :=
  let key := readKeyWords s.mem (s.readReg64 .x0)
  let first := (s.writeReg64 .x2 key.low).writeReg64 .x3 key.high
  (((first.writeReg64 .x4 key.addLo).writeReg64 .x5 key.addHi).setPC (s.pc + 8))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5200000 in
theorem init_load (s : Arm64.State) (entry : InitMemory s) :
    runDecoded initLoad s = loadedKey s := by
  have lo := entry.key 0 (by decide)
  have hi := entry.key 1 (by decide)
  have first := entry.key 2 (by decide)
  have second := entry.key 3 (by decide)
  simp only [Nat.reduceMul, BitVec.add_zero] at lo hi first second
  simp (config := {decide := true}) [initLoad, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLdp, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned,
    Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.State.writeReg, Arm64.State.readReg,
    Arm64.Reg.x0, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5,
    loadedKey, readKeyWords, BitVec.truncate_eq_setWidth, BitVec.add_assoc, lo, hi, first, second]
  cases s
  simp [Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.writeReg64, BitVec.add_assoc]

def clampedKey (s : Arm64.State) : Arm64.State :=
  let k := readKeyWords s.mem (s.readReg64 .x0)
  (((loadedKey s).writeReg64 .x2 (clampLow k.low)).writeReg64 .x3 (clampHigh k.high)
    |>.writeReg64 .x6 (initWord k 5)).setPC (s.pc + 52)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
theorem init_clamp (s : Arm64.State) :
    runDecoded initClamp (loadedKey s) = clampedKey s := by
  simp (config := {decide := true}) [initClamp, runDecoded, Arm64.execInstWithSvc, Arm64.execMoveWide,
    Arm64.evalLogical, Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.shiftVal, Arm64.shift64, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x6,
    BitVec.truncate_eq_setWidth, addWithCarry64_add, lowMask, highMask,
    clampedKey, loadedKey, initWord, clampLow, clampHigh, BitVec.add_assoc]
  cases s
  simp [Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.writeReg64, Arm64.RegFile.write,
    BitVec.add_assoc]
  funext r
  by_cases r2 : r = 2#5 <;> by_cases r3 : r = 3#5 <;> by_cases r6 : r = 6#5 <;>
    simp_all [Arm64.RegFile.write]

def initialized (s : Arm64.State) : Arm64.State :=
  let mem := initStateMemory s.mem (s.readReg64 .x1) (readKeyWords s.mem (s.readReg64 .x0))
  (((clampedKey s).setMem mem).writeReg64 .x0 0).setPC (s.pc + 76)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6800000 in
theorem init_store (s : Arm64.State) (entry : InitMemory s) :
    runDecoded initStores (clampedKey s) = initialized s := by
  have w0 := entry.out 0 (by decide)
  have w1 := entry.out 1 (by decide)
  have w2 := entry.out 2 (by decide)
  have w3 := entry.out 3 (by decide)
  have w4 := entry.out 4 (by decide)
  have w5 := entry.out 5 (by decide)
  have w6 := entry.out 6 (by decide)
  have w7 := entry.out 7 (by decide)
  simp only [Nat.reduceMul, BitVec.add_zero] at w0 w1 w2 w3 w4 w5 w6 w7
  simp (config := {decide := true}) [initStores, runDecoded, Arm64.execInstWithSvc,
    Arm64.State.writeReg, Arm64.execMoveWide, Arm64.execStp, Arm64.execStr, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg,
    Arm64.checkRegSPAligned, Arm64.evalAddrMode, Arm64.Memory.writeSized,
    Arm64.Reg.x1, Arm64.Reg.x0, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6,
    initialized, clampedKey, loadedKey, initStateMemory, writeWords, initWord, readKeyWords,
    BitVec.add_assoc, w0, w1, w2, w3, w4, w5, w6, w7]
  cases s
  simp [Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.setMem, Arm64.State.writeReg64, BitVec.add_assoc]

theorem run_append (a b : List Arm64.Instr) (s : Arm64.State) :
    runDecoded (a ++ b) s = runDecoded b (runDecoded a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i tail ih => exact ih (execute i s)

theorem init_execute (s : Arm64.State) (entry : InitMemory s) :
    runDecoded initProgram s = (initialized s).setPC (s.readReg64 .lr) := by
  simp only [initProgram, run_append, init_load s entry, init_clamp, init_store s entry, runDecoded]
  simp (config := {decide := true}) [Arm64.execInstWithSvc, initialized, clampedKey, loadedKey,
    Arm64.Reg.lr, Arm64.Reg.x0, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6]

theorem init_memory (s : Arm64.State) (entry : InitMemory s) :
    (runDecoded initProgram s).mem =
      initStateMemory s.mem (s.readReg64 .x1) (readKeyWords s.mem (s.readReg64 .x0)) := by
  rw [init_execute s entry]
  rfl

end Crypto.Poly1305.ARM64
