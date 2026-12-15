import Proofs.Secp256k1LiftX.ARMInitRun
import Proofs.Secp256k1PointAdd.ARMFrame

namespace Crypto.Secp256k1.LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.ARM64.Linked (LinkedExecution)
open Arm64 (Instr Reg State)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add canWrite_write64)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords)

open Crypto.Secp256k1.PointAdd.ARM64 (copyCoordinate)
open Crypto.Poly1305.ARM64 (checkStraightLine)

def copyCode (y : Bool) : List Instr :=
  if y then copyCoordinate .x19 .sp 32 64 else copyCoordinate .x19 .x28 64 40

def copyOffset (y : Bool) : Nat := if y then 348 else 416
def copyWidth (y : Bool) : BitVec 64 := if y then 24#64 else 24#64
def copySource (y : Bool) (u : State) := if y then u.sp + 64#64 else u.readReg64 .x28 + 40#64
def copyTarget (y : Bool) (u : State) := u.readReg64 .x19 + if y then 32#64 else 64#64

theorem copy_checked : ∀ y, checkStraightLine wrapperImage (copyOffset y) (copyCode y) = true := by decide +kernel

structure Copied (y : Bool) (s t : State) : Prop where
  memory : t.mem = writeLimbs s.mem (copyTarget y s) (readLimbs s.mem (copySource y s))
  pc : t.pc = s.pc + copyWidth y
  stack : t.sp = s.sp
  input : t.readReg64 .x20 = s.readReg64 .x20
  output : t.readReg64 .x19 = s.readReg64 .x19
  pool : t.readReg64 .x28 = s.readReg64 .x28
  tag : t.readReg64 .x21 = s.readReg64 .x21
  live : t.status = s.status

theorem copy_effect (y : Bool) (s : State)
    (readable : ReadBlock s.mem (copySource y s)) (writable : WriteBlock s.mem (copyTarget y s)) :
    Copied y s (runDecoded (copyCode y) s) := by
  obtain ⟨a, b, c, d⟩ := readable
  obtain ⟨e, f, g, h⟩ := writable
  cases y <;>
    simp (config := {decide := true}) [copySource, copyTarget, copyWidth, Arm64.State.readReg64,
      Arm64.RegFile.read, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x19, Arm64.Reg.x28, BitVec.add_assoc] at a b c d e f g h
  all_goals
    constructor <;> simp (config := {decide := true}) [copyCode, copyCoordinate, runDecoded, Arm64.execInstWithSvc,
      Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add, Arm64.execLdp, Arm64.execStp,
      Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
      Arm64.Memory.readSized, Arm64.Memory.writeSized, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setMem,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11,
      Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x19, Arm64.Reg.x20,Arm64.Reg.x21, Arm64.Reg.x28,
      copySource, copyTarget, copyWidth, readLimbs, writeLimbs, wordAt, writeWords, BitVec.add_assoc,
      canWrite_write64, a, b, c, d, e, f, g, h]

end Crypto.Secp256k1.LiftX.ARM64
