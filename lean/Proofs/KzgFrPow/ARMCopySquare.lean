import Proofs.KzgFrPow.ARMCode
import Proofs.KzgFrFromDigest.ARMEntry

set_option autoImplicit false
set_option maxRecDepth 10000

namespace Crypto.Kzg.FrPow.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.Kzg.FrFromDigest.ARM64 (store_pair)

def squareWords (s : State) := readLimbs s.mem (s.sp + 64#64)

def squareLoaded (s : State) : State :=
  let w := squareWords s
  ((((s.writeReg64 .x9 w.low).writeReg64 .x10 w.midLow).writeReg64 .x11 w.midHigh).writeReg64
    .x12 w.high).setPC (s.pc + 8#64)

def squareCopied (s : State) : State :=
  ((squareLoaded s).setMem (writeLimbs s.mem s.sp (squareWords s))).setPC (s.pc + 16#64)

private theorem load_square (s : State) (aligned : s.spAligned = true)
    (read : ReadBlock s.mem (s.sp + 64#64)) :
    runDecoded (copySquare.take 2) s = squareLoaded s := by
  have h0 : s.mem.canRead (s.sp + 64#64) 8 = true := read.first
  have h1 : s.mem.canRead (s.sp + 64#64 + 8#64) 8 = true := read.second
  have h2 : s.mem.canRead (s.sp + 80#64) 8 = true := by simpa [BitVec.add_assoc] using read.third
  have h3 : s.mem.canRead (s.sp + 80#64 + 8#64) 8 = true := by simpa [BitVec.add_assoc] using read.fourth
  rw [BitVec.add_assoc] at h1 h3
  change s.mem.canRead (s.sp + 72#64) 8 = true at h1
  change s.mem.canRead (s.sp + 88#64) 8 = true at h3
  have next₀ : s.sp + 64#64 + 16#64 = s.sp + 80#64 := by rw [BitVec.add_assoc]; rfl
  have next₁ : s.sp + 64#64 + 24#64 = s.sp + 80#64 + 8#64 := by simp only [BitVec.add_assoc]; rfl
  change (s.sp &&& 15#64 == 0#64) = true at aligned
  simp (config := {decide := true}) [copySquare, squareLoaded, squareWords, runDecoded, execInstWithSvc, execLdp,
    checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, evalAddrMode, Memory.readSized,
    State.writeReg, State.readReg, State.writeReg64, State.readReg64, State.setPC, State.advancePC,
    RegFile.read, RegFile.write, Reg.x9, Reg.x10, Reg.x11, Reg.x12, Reg.sp, readLimbs,
    next₀, next₁, h0, h1, h2, h3, State.spAligned, aligned, BitVec.add_assoc]

set_option maxHeartbeats 3000000 in
theorem copy_square (s : State) (aligned : s.spAligned = true)
    (reads : ReadBlock s.mem (s.sp + 64#64)) (writes : WriteBlock s.mem s.sp) :
    runDecoded copySquare s = squareCopied s := by
  rw [show copySquare = copySquare.take 2 ++ copySquare.drop 2 from rfl,
    Crypto.Poly1305.ARM64.run_append, load_square s aligned reads]
  let t := squareLoaded s
  have put₀ : t.mem.canWrite (t.sp + 0#64) 8 = true := by simpa using writes.first
  have put₁ : t.mem.canWrite (t.sp + 0#64 + 8#64) 8 = true := by simpa using writes.second
  have align : t.spAligned = true := aligned
  have first := store_pair t .x9 .x10 0 align put₀ put₁
  let u := (t.setMem ((t.mem.write64 (t.sp + 0#64) (t.readReg64 .x9)).write64
    (t.sp + 0#64 + 8#64) (t.readReg64 .x10))).setPC (t.pc + 4#64)
  have put₂ : u.mem.canWrite (u.sp + 16#64) 8 = true := by simpa [u] using writes.third
  have put₃ : u.mem.canWrite (u.sp + 16#64 + 8#64) 8 = true := by
    simpa [u, BitVec.add_assoc] using writes.fourth
  have second := store_pair u .x11 .x12 16 align put₂ put₃
  change runDecoded [.stp .W64 .x9 .x10 (.Offset .sp 0), .stp .W64 .x11 .x12 (.Offset .sp 16)] t = _
  rw [show [Instr.stp .W64 .x9 .x10 (.Offset .sp 0), Instr.stp .W64 .x11 .x12 (.Offset .sp 16)] =
    [Instr.stp .W64 .x9 .x10 (.Offset .sp 0)] ++ [Instr.stp .W64 .x11 .x12 (.Offset .sp 16)] from rfl,
    Crypto.Poly1305.ARM64.run_append, first]
  change runDecoded [.stp .W64 .x11 .x12 (.Offset .sp 16)] u = _
  rw [second]
  simp (config := {decide := true}) [u, t, squareCopied, squareLoaded, writeLimbs, writeWords, wordAt,
    State.setPC, State.setMem, State.writeReg64, State.readReg64, RegFile.write, RegFile.read,
    Reg.x9, Reg.x10, Reg.x11, Reg.x12, BitVec.add_assoc]

end Crypto.Kzg.FrPow.ARM64
