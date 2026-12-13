import Proofs.Ed25519Verify.ARM64ScalarGate

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.HMACSHA256.ARM64 (writeWords)

def copyField (source destination : Reg) (fromOffset toOffset : BitVec 64) : List Instr :=
  [.ldp .W64 false .x9 .x10 (.Offset source fromOffset),
    .ldp .W64 false .x11 .x12 (.Offset source (fromOffset + 16#64)),
    .stp .W64 .x9 .x10 (.Offset destination toOffset),
    .stp .W64 .x11 .x12 (.Offset destination (toOffset + 16#64))]

def prefixCopy := copyField .x21 .sp 0 448 ++ copyField .x19 .sp 0 480

def negationCopy (offset : BitVec 64) := copyField .sp .sp 0 offset

def zeroField : List Instr :=
  [.addSubImm .W64 .ADD .x13 .sp 576 false,
    .stp .W64 .xzr .xzr (.Offset .x13 0),
    .stp .W64 .xzr .xzr (.Offset .x13 16)]

theorem transfers_decode :
    checkStraightLine program 112 prefixCopy = true ∧
      checkStraightLine program 208 zeroField = true ∧
      checkStraightLine program 236 (negationCopy 256) = true ∧
      checkStraightLine program 268 (negationCopy 352) = true := by decide +kernel

structure FieldCopyAccess (s : State) (src dst : BitVec 64) : Prop where
  aligned : s.spAligned = true
  source : ∀ i : Fin 4, s.mem.canRead (src + BitVec.ofNat 64 (8 * i.val)) 8 = true
  destination : ∀ i : Fin 4, s.mem.canWrite (dst + BitVec.ofNat 64 (8 * i.val)) 8 = true

def fieldCopyMemory (s : State) (src dst : BitVec 64) :=
  writeWords s.mem dst (fun i => s.mem.read64 (src + BitVec.ofNat 64 (8 * i))) 4

structure FieldCopyEffect (s out : State) (src dst : BitVec 64) : Prop where
  mem : out.mem = fieldCopyMemory s src dst
  pc : out.pc = s.pc + 16#64
  sp : out.sp = s.sp
  status : out.status = s.status

inductive FieldTransfer | r | a | negX | negT

def FieldTransfer.srcReg : FieldTransfer → Reg
  | .r => .x21
  | .a => .x19
  | .negX | .negT => .sp

def FieldTransfer.offset : FieldTransfer → BitVec 64
  | .r => 448
  | .a => 480
  | .negX => 256
  | .negT => 352

def FieldTransfer.code (f : FieldTransfer) := copyField f.srcReg .sp 0 f.offset

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem fieldTransfer_effect (f : FieldTransfer) (s : State)
    (grants : FieldCopyAccess s (s.readReg64 f.srcReg) (s.sp + f.offset)) :
    FieldCopyEffect s (runDecoded f.code s) (s.readReg64 f.srcReg) (s.sp + f.offset) := by
  have r0 := grants.source 0
  have r1 := grants.source 1
  have r2 := grants.source 2
  have r3 := grants.source 3
  have w0 := grants.destination 0
  have w1 := grants.destination 1
  have w2 := grants.destination 2
  have w3 := grants.destination 3
  have alignment := grants.aligned
  unfold State.spAligned at alignment
  cases f <;>
    simp (config := {decide := true}) [FieldTransfer.srcReg, FieldTransfer.offset,
      State.readReg64, State.readReg, RegFile.read, BitVec.add_assoc] at r0 r1 r2 r3 w0 w1 w2 w3
  all_goals
    constructor <;>
      simp (config := {decide := true}) [FieldTransfer.code, FieldTransfer.offset, FieldTransfer.srcReg,
        copyField, fieldCopyMemory, writeWords, runDecoded, execInstWithSvc, execLdp, execStp,
        checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, State.readReg64,
        State.writeReg, State.writeReg64, State.readReg, RegFile.read, RegFile.write,
        State.advancePC, State.setMem, Memory.readSized, Memory.writeSized,
        r0, r1, r2, r3, w0, w1, w2, w3, BitVec.add_assoc, State.spAligned, alignment]

end Crypto.Ed25519.Verify.ARM64
