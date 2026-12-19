import Proofs.KzgVerifyImpl.ARMArrival

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4200000

namespace Crypto.Kzg.VerifyImpl.ARM64

open Arm64 (State Instr)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm checkStraightLine decodeAt routineImage)



open Crypto.KzgVerifyImpl.Image


inductive Chunk where
  | key | generator | one | h | realH | q | realQ
  deriving DecidableEq

def Chunk.setup : Chunk → List Instr
  | .key => startKey
  | .generator => startGenerator
  | .one => startOne 128 104
  | .h => startTwist 196 152
  | .realH => startOne 304 344
  | .q => startTwist 472 584
  | .realQ => startOne 580 776

def Chunk.start : Chunk → Nat
  | .key => 368
  | .generator => 68
  | .one => 128
  | .h => 196
  | .realH => 304
  | .q => 472
  | .realQ => 580

def Chunk.body : Chunk → Nat
  | .key => 376
  | .generator => 80
  | .one => 140
  | .h => 208
  | .realH => 316
  | .q => 484
  | .realQ => 592

def Chunk.finish : Chunk → Nat
  | .key => 448
  | .generator => 128
  | .one => 164
  | .h => 304
  | .realH => 340
  | .q => 580
  | .realQ => 616

def Chunk.words : Chunk → Nat
  | .key => 18
  | .generator => 12
  | .one => 6
  | .h => 24
  | .realH => 6
  | .q => 24
  | .realQ => 6

def Chunk.shift : Chunk → Nat
  | .key => 440
  | .generator => 8
  | .one => 104
  | .h => 152
  | .realH => 344
  | .q => 584
  | .realQ => 776

def Chunk.input : Chunk → Address → State → Address
  | .key => fun _ s => s.readReg64 .x20 + 144#64
  | .generator => fun base _ => base + 10560#64
  | .one => fun base _ => base + 10128#64
  | .h => fun base _ => base + 10368#64
  | .realH => fun base _ => base + 10128#64
  | .q => fun base _ => base + 10368#64
  | .realQ => fun base _ => base + 10128#64

def Chunk.output (c : Chunk) (s : State) : Address := s.readReg64 .x22 + BitVec.ofNat 64 c.shift

theorem setup_checked (c : Chunk) :
    checkStraightLine program c.start c.setup = true := by
  cases c <;> decide +kernel

structure Started (base : Address) (c : Chunk) (s t : State) : Prop where
  src : t.readReg64 .x11 = c.input base s
  dst : t.readReg64 .x12 = c.output s
  mem : t.mem = s.mem
  pc : t.pc = base + BitVec.ofNat 64 c.body
  stack : t.sp = s.sp
  key : t.readReg64 .x19 = s.readReg64 .x19
  msg : t.readReg64 .x20 = s.readReg64 .x20
  sig : t.readReg64 .x21 = s.readReg64 .x21
  work : t.readReg64 .x22 = s.readReg64 .x22
  valid : t.readReg64 .x23 = s.readReg64 .x23
  live : t.status = s.status

theorem setup_effect (base : Address) (c : Chunk) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 c.start) :
    Started base c s (runDecoded c.setup s) := by
  cases c <;> constructor <;>
    simp (config := {decide := true}) [Chunk.setup,Chunk.input,Chunk.output,Chunk.shift,Chunk.body,pc,
      startKey,startGenerator,startOne,startTwist,addImm,runDecoded,Arm64.execInstWithSvc,Arm64.execAddSubImm,
      Arm64.evalAddSub,State.readReg,State.readReg64,State.writeReg,State.writeReg64,State.advancePC,
      Arm64.RegFile.read,Arm64.RegFile.write,addWithCarry64_add,BitVec.add_assoc]

#print axioms setup_checked
#print axioms setup_effect

end Crypto.Kzg.VerifyImpl.ARM64
