import Proofs.BlsG1Uncompress.ARMLinked

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (addImm checkStraightLine decodeAt routineImage)

inductive CallSite where
  | parse | square | cube | add | sqrt | sign | negate

def CallSite.offset : CallSite → Nat
  | .parse => 0x108
  | .square => 0x11c
  | .cube => 0x12c
  | .add => 0x140
  | .sqrt => 0x14c
  | .sign => 0x15c
  | .negate => 0x198

def CallSite.start : CallSite → Nat
  | .parse => 0x100
  | .square => 0x110
  | .cube => 0x120
  | .add => 0x130
  | .sqrt => 0x144
  | .sign => 0x154
  | .negate => 0x190

def CallSite.delta : CallSite → Int
  | .parse => arm64FromBytesDelta
  | .square | .cube => arm64MulDelta
  | .add => arm64AddDelta
  | .sqrt => arm64SqrtDelta
  | .sign => arm64SignBitDelta
  | .negate => arm64NegDelta

def CallSite.arguments (site : CallSite) : List Instr := slice site.start site.offset

def CallSite.branch (site : CallSite) : Instr := .bl (BitVec.ofInt 64 (site.delta - site.offset))

private def work := addImm .x0 .sp 144
private def getX := addImm .x1 .sp 0
private def getRhs := addImm .x1 .sp 144
private def setY := addImm .x0 .sp 48

theorem argument_shapes :
    CallSite.parse.arguments = [addImm .x0 .sp 144, addImm .x1 .sp 0] ∧
    CallSite.square.arguments = [addImm .x0 .sp 0, getX, addImm .x2 .sp 144] ∧
    CallSite.cube.arguments = [work, getX, addImm .x2 .sp 48] ∧
    CallSite.add.arguments = [.adr false .x9 (BitVec.ofNat 64 (arm64FourDelta - 0x130)), setY, move .x1 .x9, addImm .x2 .sp 144] ∧
    CallSite.sqrt.arguments = [work, addImm .x1 .sp 48] ∧
    CallSite.sign.arguments = [setY, addImm .x1 .sp 192] ∧
    CallSite.negate.arguments = [work, addImm .x1 .sp 48] := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3800000 in
theorem call_sites (site : CallSite) :
    checkStraightLine (routineImage arm64Instructions) site.start site.arguments = true ∧
      decodeAt (routineImage arm64Instructions) site.offset = some site.branch := by
  cases site <;> decide +kernel

def CallSite.first : CallSite → State → Address
  | .parse | .cube | .sqrt | .negate => fun s => s.sp + 144
  | .square => fun s => s.sp
  | .add | .sign => fun s => s.sp + 48

def CallSite.second : CallSite → State → Address
  | .parse | .square | .cube => fun s => s.sp
  | .add => fun s => s.pc + BitVec.ofNat 64 (arm64FourDelta - 0x130)
  | .sqrt | .negate => fun s => s.sp + 48
  | .sign => fun s => s.sp + 192

def CallSite.third : CallSite → State → Address
  | .square | .add => fun s => s.sp + 144
  | .cube => fun s => s.sp + 48
  | _ => fun s => s.readReg64 .x2

structure Prepared (site : CallSite) (s t : State) : Prop where
  first : t.readReg64 .x0 = site.first s
  second : t.readReg64 .x1 = site.second s
  third : t.readReg64 .x2 = site.third s
  input : t.readReg64 .x19 = s.readReg64 .x19
  output : t.readReg64 .x20 = s.readReg64 .x20
  header : t.readReg64 .x21 = s.readReg64 .x21
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  live : t.status = s.status
  pc : t.pc = s.pc + BitVec.ofNat 64 (site.offset - site.start)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3800000 in
theorem prepare_effect (site : CallSite) (s : State) :
    Prepared site s (runDecoded site.arguments s) := by
  rcases argument_shapes with ⟨aParse, aSquare, aCube, aAdd, aRoot, aSign, aNegate⟩
  cases site <;> constructor <;>
    simp (config := {decide := true}) [aParse, aSquare, aCube, aAdd, aRoot, aSign, aNegate,
      CallSite.first, CallSite.second, CallSite.third, CallSite.offset, CallSite.start, getX, getRhs,
      work, setY, addImm, move, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.execLogicalShift, Arm64.evalAddSub, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC,
      Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc]

end Crypto.BlsG1Uncompress.ARM64
