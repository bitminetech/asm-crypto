import Proofs.KzgFft.HalfWord
import Proofs.KzgFft.ARMCopy
import Proofs.KzgFft.ARMIndices

namespace Crypto.Kzg.Fft.ARM64
open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 22000
set_option maxHeartbeats 3500000

set_option linter.unusedSimpArgs false

open Crypto.P256.ModAdd.ARM64 (WriteBlock writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords)

def Written (s t : State) (k : Nat) : Prop :=
  t.status = s.status ∧ t.sp = s.sp ∧ t.pc = s.pc + 24#64 ∧
  t.mem = writeLimbs (s.mem) (s.sp) (halfWords k) ∧
  t.readReg64 .x19 = s.readReg64 .x19 ∧
  t.readReg64 .x20 = s.readReg64 .x20 ∧
  t.readReg64 .x21 = s.readReg64 .x21 ∧
  t.readReg64 .x22 = s.readReg64 .x22 ∧
  t.readReg64 .x23 = s.readReg64 .x23 ∧
  t.readReg64 .x24 = s.readReg64 .x24 ∧
  t.readReg64 .x25 = s.readReg64 .x25 ∧
  t.readReg64 .x26 = s.readReg64 .x26 ∧
  t.readReg64 .x27 = s.readReg64 .x27 ∧
  t.readReg64 .x28 = s.readReg64 .x28 ∧
  t.readReg64 .x29 = s.readReg64 .x29 ∧
  t.readReg64 .x30 = s.readReg64 .x30

theorem half_effect (s : State) (k : Nat) (bound : k < 59) (depth : s.readReg64 .x23 = BitVec.ofNat 64 k)
    (aligned : s.spAligned = true) (w : WriteBlock s.mem s.sp) : Written s (runDecoded halfWrite s) k := by
  unfold State.spAligned at aligned
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at depth
  simp (config := {decide := true}) [Written,halfWrite_bytes,halfWriteOps,runDecoded,execInstWithSvc,
    execMoveWide,execAddSubShift,evalAddSub,shiftVal,shift64,addWithCarry64_sub,execDataProc2,
    execStp,checkAddrSPAligned,AddrMode.baseReg,checkRegSPAligned,evalAddrMode,Memory.writeSized,
    MemWidth.bytes,State.setMem,State.setPC,State.advancePC,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,RegFile.read,RegFile.write,State.spAligned,BitVec.add_assoc,w.first,w.second,
    w.third,w.fourth,aligned,canWrite_write64,writeLimbs,wordAt,writeWords,halfWords,depth,high_limb bound]

  congr 1
  simpa using high_limb bound

#print axioms half_effect
end Crypto.Kzg.Fft.ARM64
