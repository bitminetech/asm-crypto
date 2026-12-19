import Proofs.KzgVerifyImpl.ARMCode
import Proofs.BlsFp12Conjugate.ARMCode
import Proofs.ARM64.LinkedExecution

namespace Crypto.Kzg.VerifyImpl.ARM64

open Arm64 (State Instr)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm checkStraightLine decodeAt routineImage)

abbrev Address := BitVec 64

open Crypto.KzgVerifyImpl.Image

inductive CallSite where
  | negY | canonY | mulP | addP | negH | negZ | canonZ | mulQ | addQ | pairing
  deriving DecidableEq

def CallSite.offset : CallSite → Nat
  | .negY => 52
  | .canonY => 64
  | .mulP => 176
  | .addP => 192
  | .negH => 364
  | .negZ => 456
  | .canonZ => 468
  | .mulQ => 644
  | .addQ => 660
  | .pairing => 684

def CallSite.start : CallSite → Nat
  | .negY => 44
  | .canonY => 56
  | .mulP => 164
  | .addP => 180
  | .negH => 356
  | .negZ => 448
  | .canonZ => 460
  | .mulQ => 632
  | .addQ => 648
  | .pairing => 672

def CallSite.delta : CallSite → Int
  | .negY => arm64NegDelta
  | .canonY => arm64CanonicalDelta
  | .mulP => arm64G1MulDelta
  | .addP => arm64G1AddDelta
  | .negH => arm64Fp2NegDelta
  | .negZ => arm64NegDelta
  | .canonZ => arm64CanonicalDelta
  | .mulQ => arm64G2MulDelta
  | .addQ => arm64G2AddDelta
  | .pairing => arm64PairingDelta

def CallSite.arguments : CallSite → List Instr
  | .negY => [addImm .x0 .x20 320, addImm .x1 .x20 1256]
  | .canonY => [addImm .x0 .x20 1256, addImm .x1 .x20 352]
  | .mulP => [addImm .x0 .x22 8, addImm .x1 .x20 352, addImm .x2 .x20 1256]
  | .addP => [addImm .x0 .x20 0, addImm .x1 .x20 1256, addImm .x2 .x22 8]
  | .negH => [.adr false .x0 10108#64, addImm .x1 .x22 248]
  | .negZ => [addImm .x0 .x20 288, addImm .x1 .x20 1256]
  | .canonZ => [addImm .x0 .x20 1256, addImm .x1 .x20 352]
  | .mulQ => [addImm .x0 .x22 584, addImm .x1 .x20 352, addImm .x2 .x20 1256]
  | .addQ => [addImm .x0 .x19 0, addImm .x1 .x20 1256, addImm .x2 .x22 584]
  | .pairing => [move .x0 .x22, addImm .x1 .x20 1256, move .x2 .x21]

def CallSite.branch (site : CallSite) : Instr := .bl (BitVec.ofInt 64 (site.delta - site.offset))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem call_sites (site : CallSite) :
    checkStraightLine (routineImage arm64Instructions) site.start site.arguments = true ∧
      decodeAt (routineImage arm64Instructions) site.offset = some site.branch := by
  cases site <;> decide +kernel

def CallSite.first : CallSite → State → Address
  | .negY => fun s => s.readReg64 .x20 + 320
  | .canonY => fun s => s.readReg64 .x20 + 1256
  | .mulP => fun s => s.readReg64 .x22 + 8
  | .addP => fun s => s.readReg64 .x20
  | .negH => fun s => s.pc + 10108
  | .negZ => fun s => s.readReg64 .x20 + 288
  | .canonZ => fun s => s.readReg64 .x20 + 1256
  | .mulQ => fun s => s.readReg64 .x22 + 584
  | .addQ => fun s => s.readReg64 .x19
  | .pairing => fun s => s.readReg64 .x22

def CallSite.second : CallSite → State → Address
  | .negY => fun s => s.readReg64 .x20 + 1256
  | .canonY => fun s => s.readReg64 .x20 + 352
  | .mulP => fun s => s.readReg64 .x20 + 352
  | .addP => fun s => s.readReg64 .x20 + 1256
  | .negH => fun s => s.readReg64 .x22 + 248
  | .negZ => fun s => s.readReg64 .x20 + 1256
  | .canonZ => fun s => s.readReg64 .x20 + 352
  | .mulQ => fun s => s.readReg64 .x20 + 352
  | .addQ => fun s => s.readReg64 .x20 + 1256
  | .pairing => fun s => s.readReg64 .x20 + 1256

def CallSite.third : CallSite → State → Address
  | .negY => fun s => s.readReg64 .x2
  | .canonY => fun s => s.readReg64 .x2
  | .mulP => fun s => s.readReg64 .x20 + 1256
  | .addP => fun s => s.readReg64 .x22 + 8
  | .negH => fun s => s.readReg64 .x2
  | .negZ => fun s => s.readReg64 .x2
  | .canonZ => fun s => s.readReg64 .x2
  | .mulQ => fun s => s.readReg64 .x20 + 1256
  | .addQ => fun s => s.readReg64 .x22 + 584
  | .pairing => fun s => s.readReg64 .x21

def CallSite.fourth : CallSite → State → Address
  | .negY => fun s => s.readReg64 .x3
  | .canonY => fun s => s.readReg64 .x3
  | .mulP => fun s => s.readReg64 .x3
  | .addP => fun s => s.readReg64 .x3
  | .negH => fun s => s.readReg64 .x3
  | .negZ => fun s => s.readReg64 .x3
  | .canonZ => fun s => s.readReg64 .x3
  | .mulQ => fun s => s.readReg64 .x3
  | .addQ => fun s => s.readReg64 .x3
  | .pairing => fun s => s.readReg64 .x3

def CallSite.slot (_site : CallSite) (s : State) : Address := s.readReg64 .x21

structure Prepared (site : CallSite) (s t : State) : Prop where
  first : t.readReg64 .x0 = site.first s
  second : t.readReg64 .x1 = site.second s
  third : t.readReg64 .x2 = site.third s
  fourth : t.readReg64 .x3 = site.fourth s
  slot : t.readReg64 .x21 = site.slot s
  point : t.readReg64 .x22 = s.readReg64 .x22
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  live : t.status = s.status
  pc : t.pc = s.pc + BitVec.ofNat 64 (site.offset - site.start)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem prepare_effect (site : CallSite) (s : State) :
    Prepared site s (runDecoded site.arguments s) := by
  cases site <;> constructor <;>
    simp (config := {decide := true}) [CallSite.arguments, CallSite.first, CallSite.second, CallSite.third,
      CallSite.fourth, CallSite.slot, CallSite.offset, CallSite.start,
      move, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      addImm, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.evalAddSub,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC,
      Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc]

#print axioms call_sites
#print axioms prepare_effect

end Crypto.Kzg.VerifyImpl.ARM64
