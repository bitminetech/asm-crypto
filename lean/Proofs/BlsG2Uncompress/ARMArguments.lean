import Proofs.BlsG2Uncompress.ARMParserSetup
import Proofs.BlsG2Uncompress.ARMInputCopy

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm checkStraightLine decodeAt routineImage)

inductive CallSite where
  | parseHigh | parseLow | square | cube | add | sqrt | sign | negate

def CallSite.offset : CallSite → Nat
  | .parseHigh => 0x180
  | .parseLow => 0x190
  | .square => 0x1a0
  | .cube => 0x1b0
  | .add => 0x1c4
  | .sqrt => 0x1d0
  | .sign => 0x1e0
  | .negate => 0x2c8

def CallSite.start : CallSite → Nat
  | .parseHigh => 0x178
  | .parseLow => 0x188
  | .square => 0x198
  | .cube => 0x1a4
  | .add => 0x1b4
  | .sqrt => 0x1c8
  | .sign => 0x1d8
  | .negate => 0x2c0

def CallSite.delta : CallSite → Int
  | .parseHigh => arm64FromBytesDelta
  | .parseLow => arm64FromBytesDelta
  | .square => arm64SquareDelta
  | .cube => arm64MulDelta
  | .add => arm64AddDelta
  | .sqrt => arm64SqrtDelta
  | .sign => arm64SignBitDelta
  | .negate => arm64NegDelta

def CallSite.arguments (site : CallSite) : List Instr := slice site.start site.offset

def CallSite.branch (site : CallSite) : Instr := .bl (BitVec.ofInt 64 (site.delta - site.offset))

theorem argument_shapes :
    CallSite.parseHigh.arguments = parserSetup true ∧
    CallSite.parseLow.arguments = parserSetup false ∧
    CallSite.square.arguments = [addImm .x0 .sp 0, addImm .x1 .sp 192] ∧
    CallSite.cube.arguments = [addImm .x0 .sp 192, addImm .x1 .sp 0, addImm .x2 .sp 288] ∧
    CallSite.add.arguments = [.adr false .x1 (BitVec.ofNat 64 (arm64TwistDelta - 0x1b4)),
      addImm .x0 .sp 0, addImm .x0 .x0 288, addImm .x2 .sp 192] ∧
    CallSite.sqrt.arguments = [addImm .x0 .sp 192, addImm .x1 .sp 96] ∧
    CallSite.sign.arguments = [addImm .x0 .sp 96, addImm .x1 .sp 384] ∧
    CallSite.negate.arguments = [addImm .x0 .sp 96, addImm .x1 .x20 96] := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3800000 in
theorem call_sites (site : CallSite) :
    checkStraightLine (routineImage arm64Instructions) site.start site.arguments = true ∧
      decodeAt (routineImage arm64Instructions) site.offset = some site.branch := by
  cases site <;> decide +kernel

def CallSite.first : CallSite → State → Address
  | .parseHigh => fun s => s.sp + 288
  | .parseLow => fun s => s.sp + 336
  | .square => fun s => s.sp
  | .cube => fun s => s.sp + 192
  | .add => fun s => s.sp + 288
  | .sqrt => fun s => s.sp + 192
  | .sign => fun s => s.sp + 96
  | .negate => fun s => s.sp + 96

def CallSite.second : CallSite → State → Address
  | .parseHigh => fun s => s.sp + 48
  | .parseLow => fun s => s.sp
  | .square => fun s => s.sp + 192
  | .cube => fun s => s.sp
  | .add => fun s => s.pc + BitVec.ofNat 64 (arm64TwistDelta - 0x1b4)
  | .sqrt => fun s => s.sp + 96
  | .sign => fun s => s.sp + 384
  | .negate => fun s => s.readReg64 .x20 + 96

def CallSite.third : CallSite → State → Address
  | .cube => fun s => s.sp + 288
  | .add => fun s => s.sp + 192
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
  rcases argument_shapes with ⟨aHigh, aLow, aSquare, aCube, aAdd, aRoot, aSign, aNegate⟩
  cases site <;> constructor <;>
    simp (config := {decide := true}) [aHigh, aLow, aSquare, aCube, aAdd, aRoot, aSign, aNegate,
      CallSite.first, CallSite.second, CallSite.third, CallSite.offset, CallSite.start, parserSetup,
      addImm, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.evalAddSub,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC,
      Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc]

#print axioms argument_shapes
#print axioms call_sites
#print axioms prepare_effect

end Crypto.BlsG2Uncompress.ARM64
