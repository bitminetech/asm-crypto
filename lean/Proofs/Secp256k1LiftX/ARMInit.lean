import Proofs.Secp256k1LiftX.ARMRootScan

namespace Crypto.Secp256k1.LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (writeLimbs wordAt WriteBlock)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Arm64 (Instr)
open Crypto.ARM64.Imported (addWithCarry64_add canWrite_write64)
open Crypto.Poly1305.ARM64 (checkStraightLine)

def initCode : Bool → List Instr
  | true => [.addSubImm .W64 .ADD .x13 .sp 128 false, .moveWide .W64 .MOVZ .x9 1 0,
      .stp .W64 .x9 .xzr (.Offset .x13 0), .stp .W64 .xzr .xzr (.Offset .x13 16)]
  | false => [.addSubImm .W64 .ADD .x13 .sp 160 false,
      .stp .W64 .xzr .xzr (.Offset .x13 0), .stp .W64 .xzr .xzr (.Offset .x13 16)]

def initOffset (one : Bool) : Nat := if one then 312 else 384
def initSlot (one : Bool) : Slot := if one then .rawOne else .zero
def initWords (one : Bool) : Words := ⟨if one then 1#64 else 0#64,0,0,0⟩
def initAddress (one : Bool) : BitVec 64 := if one then 128#64 else 160#64
def initWidth (one : Bool) : BitVec 64 := if one then 16#64 else 12#64

theorem init_checked : ∀ b, checkStraightLine wrapperImage (initOffset b) (initCode b) = true := by decide +kernel

structure Initialized (one : Bool) (s t : State) : Prop where
  memory : t.mem = writeLimbs s.mem (s.sp + initAddress one) (initWords one)
  pc : t.pc = s.pc + initWidth one
  stack : t.sp = s.sp
  input : t.readReg64 .x20 = s.readReg64 .x20
  output : t.readReg64 .x19 = s.readReg64 .x19
  pool : t.readReg64 .x28 = s.readReg64 .x28
  tag : t.readReg64 .x21 = s.readReg64 .x21
  live : t.status = s.status

theorem initialize_slot (one : Bool) (s : State) (writable : WriteBlock s.mem (s.sp + initAddress one)) :
    Initialized one s (runDecoded (initCode one) s) := by
  obtain ⟨a,b,c,d⟩ := writable
  cases one <;> simp only [initAddress,if_true,Bool.false_eq_true,if_false,BitVec.add_assoc,BitVec.reduceAdd] at a b c d <;>
    constructor <;>
    simp (config := {decide := true}) [initCode,initWidth,initAddress,initWords,runDecoded,Arm64.execInstWithSvc,
      Arm64.execAddSubImm,Arm64.evalAddSub,addWithCarry64_add,Arm64.execStp,
      Arm64.checkAddrSPAligned,Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,Arm64.evalAddrMode,
      Arm64.Memory.writeSized,Arm64.State.readReg,Arm64.State.writeReg,Arm64.State.readReg64,
      Arm64.State.writeReg64,Arm64.State.advancePC,Arm64.State.setMem,Arm64.RegFile.read,Arm64.RegFile.write,
      Arm64.Reg.x9,Arm64.Reg.x13,Arm64.Reg.x19,Arm64.Reg.x20,Arm64.Reg.x21,Arm64.Reg.x28,Arm64.Reg.xzr,
      BitVec.add_assoc,writeLimbs,wordAt,writeWords,canWrite_write64,a,b,c,d]

end Crypto.Secp256k1.LiftX.ARM64
