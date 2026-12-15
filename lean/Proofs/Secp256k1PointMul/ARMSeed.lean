import Proofs.Secp256k1PointMul.ARMCopy
import Proofs.Secp256k1PointMul.ARMLoop

namespace Crypto.Secp256k1.PointMul.ARM64

open Arm64 (Instr State Memory)
open Crypto.ARM64.Imported (runDecoded canWrite_write64)
open Crypto.Poly1305.ARM64 (run_append checkStraightLine)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.P256.PointLoad (read_written_limbs)
open Crypto.Secp256k1.PointAdd (Montgomery)

set_option maxRecDepth 19000
set_option maxHeartbeats 13000000

def zeroWords : Words := ⟨0, 0, 0, 0⟩

def zeroCode (off : BitVec 64) : List Instr :=
  [.stp .W64 .xzr .xzr (.Offset .sp off), .stp .W64 .xzr .xzr (.Offset .sp (off + 16#64))]

def setIndex : List Instr := [.moveWide .W64 .MOVZ .x21 255 0]

theorem seed_split :
    seed = zeroCode 0 ++ copyAt .montgomeryOne 32 40 ++ zeroCode 64 ++ setIndex := rfl

structure Zeroed (s t : State) (off : BitVec 64) : Prop where
  memory : t.mem = writeLimbs s.mem (s.sp + off) zeroWords
  registers : RoundRegisters s t
  pc : t.pc = s.pc + 8#64
  status : t.status = s.status

theorem zero_effect (s : State) (off : BitVec 64) (aligned : s.spAligned = true)
    (grant : WriteBlock s.mem (s.sp + off)) :
    Zeroed s (runDecoded (zeroCode off) s) off := by
  obtain ⟨w0,w1,w2,w3⟩ := grant
  have a : (s.sp &&& 15#64 == 0#64) = true := aligned
  simp only [BitVec.add_assoc] at w1 w2 w3
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [zeroCode, runDecoded, Arm64.execInstWithSvc, Arm64.execStp,
      Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.State.spAligned, Arm64.AddrMode.baseReg,
      Arm64.evalAddrMode, Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.advancePC, Arm64.State.setMem,
      Arm64.RegFile.read, Arm64.Memory.writeSized, canWrite_write64, w0, w1, w2, w3, a,
      zeroWords, writeLimbs, writeWords, wordAt, BitVec.add_assoc]

theorem setIndex_effect (s : State) :
    let out := runDecoded setIndex s
    out.mem = s.mem ∧ out.sp = s.sp ∧ out.readReg64 .x21 = 255#64 ∧
      out.readReg64 .x19 = s.readReg64 .x19 ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧
      out.readReg64 .x28 = s.readReg64 .x28 ∧ out.pc = s.pc + 4#64 ∧ out.status = s.status := by
  simp (config := {decide := true}) [setIndex, runDecoded, Arm64.execInstWithSvc, Arm64.execMoveWide,
    Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg,
    Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write]

theorem seed_checked : checkStraightLine mulImage 116 seed = true := by decide +kernel

structure Seeded (s t : State) : Prop where
  memory : t.mem = writeLimbs
    (writeLimbs (writeLimbs s.mem s.sp zeroWords) (s.sp + 32#64)
      (readLimbs s.mem (s.readReg64 .x28 + 40#64))) (s.sp + 64#64) zeroWords
  pc : t.pc = s.pc + 44#64
  stack : t.sp = s.sp
  output : t.readReg64 .x19 = s.readReg64 .x19
  scalar : t.readReg64 .x20 = s.readReg64 .x20
  pool : t.readReg64 .x28 = s.readReg64 .x28
  index : t.readReg64 .x21 = 255#64
  live : t.status = s.status

private theorem write_preserved (m : Memory) (atAddress p : BitVec 64) (v : Words)
    (grant : WriteBlock m p) : WriteBlock (writeLimbs m atAddress v) p :=
  ⟨(Crypto.HMACSHA256.ARM64.writeWords_canWrite _ _ _ _ _ _).trans grant.first,
    (Crypto.HMACSHA256.ARM64.writeWords_canWrite _ _ _ _ _ _).trans grant.second,
    (Crypto.HMACSHA256.ARM64.writeWords_canWrite _ _ _ _ _ _).trans grant.third,
    (Crypto.HMACSHA256.ARM64.writeWords_canWrite _ _ _ _ _ _).trans grant.fourth⟩

private theorem read_preserved (m : Memory) (atAddress p : BitVec 64) (v : Words)
    (grant : ReadBlock m p) : ReadBlock (writeLimbs m atAddress v) p :=
  ⟨Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ grant.first,
    Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ grant.second,
    Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ grant.third,
    Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ grant.fourth⟩

theorem seed_effect (s : State) (aligned : s.spAligned = true)
    (write0 : WriteBlock s.mem s.sp) (write1 : WriteBlock s.mem (s.sp + 32#64))
    (write2 : WriteBlock s.mem (s.sp + 64#64))
    (pool : ReadBlock s.mem (s.readReg64 .x28 + 40#64))
    (oneKeeps : readLimbs (writeLimbs s.mem s.sp zeroWords) (s.readReg64 .x28 + 40#64) =
      readLimbs s.mem (s.readReg64 .x28 + 40#64)) :
    Seeded s (runDecoded seed s) := by
  let a := runDecoded (zeroCode 0) s
  let b := runDecoded (copyAt .montgomeryOne 32 40) a
  let c := runDecoded (zeroCode 64) b
  let t := runDecoded setIndex c
  have zeroed : Zeroed s a 0 := zero_effect s 0 aligned (by simpa using write0)
  have aMem : a.mem = writeLimbs s.mem s.sp zeroWords := by simpa using zeroed.memory
  have midRead : ReadBlock a.mem (sourceAt a .montgomeryOne 40) := by
    unfold sourceAt
    rw [zeroed.registers.table, aMem]
    exact read_preserved _ _ _ _ pool
  have midWrite : WriteBlock a.mem (targetAt a .montgomeryOne 32) := by
    unfold targetAt
    rw [zeroed.registers.stack, aMem]
    exact write_preserved _ _ _ _ write1
  have copiedOne : Copied .montgomeryOne 32 40 a b := copied a _ _ _ midRead midWrite
  have bStack : b.sp = s.sp := copiedOne.stack.trans zeroed.registers.stack
  have bMem : b.mem = writeLimbs (writeLimbs s.mem s.sp zeroWords) (s.sp + 32#64)
      (readLimbs s.mem (s.readReg64 .x28 + 40#64)) := by
    rw [copiedOne.memory, sourceAt, targetAt, zeroed.registers.table, zeroed.registers.stack, aMem]
    change writeLimbs _ _ (readLimbs (writeLimbs s.mem s.sp zeroWords) (s.readReg64 .x28 + 40#64)) = _
    rw [oneKeeps]
    rfl
  have bAlign : b.spAligned = true := by
    change (b.sp &&& 15#64 == 0#64) = true
    rw [bStack]
    exact aligned
  have lastWrite : WriteBlock b.mem (b.sp + 64#64) := by
    rw [bStack, bMem]
    exact write_preserved _ _ _ _ (write_preserved _ _ _ _ write2)
  have last : Zeroed b c 64 := zero_effect b 64 bAlign lastWrite
  obtain ⟨memory, stk, index, output, scalar, table, pc, status⟩ := setIndex_effect c
  have execution : runDecoded seed s = t := by
    rw [seed_split, run_append, run_append, run_append]
  rw [execution]
  refine ⟨?_, ?_, stk.trans (last.registers.stack.trans bStack),
    output.trans (last.registers.output.trans (copiedOne.outputAddress.trans zeroed.registers.output)),
    scalar.trans (last.registers.scalar.trans (copiedOne.scalarAddress.trans zeroed.registers.scalar)),
    table.trans (last.registers.table.trans (copiedOne.modulusAddress.trans zeroed.registers.table)), index,
    status.trans (last.status.trans (copiedOne.live.trans zeroed.status))⟩
  · change t.mem = _
    rw [memory, last.memory, bMem, bStack]
    rfl
  · change t.pc = _
    rw [pc, last.pc, copiedOne.pc, zeroed.pc]
    bv_omega

end Crypto.Secp256k1.PointMul.ARM64
