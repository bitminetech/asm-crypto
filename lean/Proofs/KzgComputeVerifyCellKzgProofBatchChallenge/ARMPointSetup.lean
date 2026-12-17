import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMMetadata
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Pointers

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 23000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported

structure PointSetup (s u : State) (b : Buffers) (item : ListBuffer) (i len : Nat)
    (memory : Arm64.Memory) : Prop where
  pc : u.pc = s.pc + BitVec.ofNat 64 len
  stack : u.sp = s.sp
  input : u.readReg64 .x0 = (item.item 48 i).base
  point : u.readReg64 .x1 = b.point.base
  written : u.mem = memory
  status : u.status = s.status
  saved0 : u.readReg64 .x19 = s.readReg64 .x19
  saved1 : u.readReg64 .x20 = s.readReg64 .x20
  saved2 : u.readReg64 .x21 = s.readReg64 .x21
  saved3 : u.readReg64 .x22 = s.readReg64 .x22
  saved4 : u.readReg64 .x23 = s.readReg64 .x23
  saved5 : u.readReg64 .x24 = s.readReg64 .x24
  saved6 : u.readReg64 .x25 = s.readReg64 .x25
  saved7 : u.readReg64 .x26 = s.readReg64 .x26
  saved8 : u.readReg64 .x27 = s.readReg64 .x27
  saved9 : u.readReg64 .x28 = s.readReg64 .x28

theorem commitArgs_effect (s : State) (b : Buffers) (q : Request) (i : Nat)
    (grant : s.mem.canWrite (b.slot q.m i).base 8 = true)
    (ptr : s.readReg64 .x19 = b.commitments.data)
    (place : s.readReg64 .x24 = b.request.base)
    (cursor : s.readReg64 .x28 = BitVec.ofNat 64 i) :
    PointSetup s (runDecoded commitArgs s) b b.commitments i 20
      (b.insert q.m i s.mem) := by
  rw [commitArgs_bytes]
  have address : BitVec.ofNat 64 i * 48#64 + b.commitments.data = (b.commitments.item 48 i).base :=
    b.commitments.scaled i 48
  have reversed : b.commitments.data + BitVec.ofNat 64 i * 48#64 = (b.commitments.item 48 i).base :=
    (BitVec.add_comm _ _).trans address
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at ptr place cursor
  constructor <;> simp (config := {decide := true}) [commitArgsOps,runDecoded,execInstWithSvc,execAddSubImm,
    evalAddSub,addWithCarry64_add,execDataProc3,execMoveWide,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc,
    ptr,place,cursor,reversed,b.point_base,
    execStr,extendVal,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    MemWidth.bytes,Memory.writeSized,State.setMem,Buffers.insert,b.slot_base q.m i,grant]

theorem proofArgs_effect (s : State) (b : Buffers) (i : Nat)
    (ptr : s.readReg64 .x23 = b.proofs.data)
    (place : s.readReg64 .x24 = b.request.base)
    (cursor : s.readReg64 .x28 = BitVec.ofNat 64 i) :
    PointSetup s (runDecoded proofArgs s) b b.proofs i 12
      s.mem := by
  rw [proofArgs_bytes]
  have address : BitVec.ofNat 64 i * 48#64 + b.proofs.data = (b.proofs.item 48 i).base :=
    b.proofs.scaled i 48
  have reversed : b.proofs.data + BitVec.ofNat 64 i * 48#64 = (b.proofs.item 48 i).base :=
    (BitVec.add_comm _ _).trans address
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at ptr place cursor
  constructor <;> simp (config := {decide := true}) [proofArgsOps,runDecoded,execInstWithSvc,execAddSubImm,
    evalAddSub,addWithCarry64_add,execDataProc3,execMoveWide,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc,
    ptr,place,cursor,reversed,b.point_base]

#print axioms commitArgs_effect
#print axioms proofArgs_effect
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
