import Proofs.BlsFastAggregateVerifyCached.ARMDispatch

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (addImm)

def CallSite.first : CallSite → State → BitVec 64
  | .validate, s => s.readReg64 .x27
  | .add, s => s.sp
  | .core, s => s.sp

def CallSite.second : CallSite → State → BitVec 64
  | .validate, s => s.sp + 144#64
  | .add, s => s.readReg64 .x28 + 56#64
  | .core, s => s.readReg64 .x22

def CallSite.third : CallSite → State → BitVec 64
  | .validate, s => s.readReg64 .x2
  | .add, s => s.sp + 144#64
  | .core, s => s.readReg64 .x23

def CallSite.fourth : CallSite → State → BitVec 64
  | .validate, s => s.readReg64 .x3
  | .add, s => s.readReg64 .x3
  | .core, s => s.readReg64 .x24

def CallSite.fifth : CallSite → State → BitVec 64
  | .validate, s => s.readReg64 .x4
  | .add, s => s.readReg64 .x4
  | .core, s => s.readReg64 .x25

structure Prepared (site : CallSite) (s t : State) : Prop where
  pc : t.pc = s.pc + BitVec.ofNat 64 (site.offset - site.start)
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  live : t.status = s.status
  vectors : t.vregs = s.vregs
  fpsr : t.fpsr = s.fpsr
  tp : t.tpidrEl0 = s.tpidrEl0
  first : t.readReg64 .x0 = site.first s
  second : t.readReg64 .x1 = site.second s
  third : t.readReg64 .x2 = site.third s
  fourth : t.readReg64 .x3 = site.fourth s
  fifth : t.readReg64 .x4 = site.fifth s
  r18 : t.readReg64 .x18 = s.readReg64 .x18
  r19 : t.readReg64 .x19 = s.readReg64 .x19
  r20 : t.readReg64 .x20 = s.readReg64 .x20
  r21 : t.readReg64 .x21 = s.readReg64 .x21
  r22 : t.readReg64 .x22 = s.readReg64 .x22
  r23 : t.readReg64 .x23 = s.readReg64 .x23
  r24 : t.readReg64 .x24 = s.readReg64 .x24
  r25 : t.readReg64 .x25 = s.readReg64 .x25
  r26 : t.readReg64 .x26 = s.readReg64 .x26
  r27 : t.readReg64 .x27 = s.readReg64 .x27
  r28 : t.readReg64 .x28 = s.readReg64 .x28
  r29 : t.readReg64 .x29 = s.readReg64 .x29

theorem arguments_effect (site : CallSite) (s : State) :
    Prepared site s (runDecoded site.arguments s) := by
  cases site <;> constructor <;>
    simp (config := {decide := true}) [CallSite.first,CallSite.second,CallSite.third,CallSite.fourth,CallSite.fifth,
    CallSite.start,CallSite.offset,CallSite.arguments,runDecoded,addImm,move,
      Arm64.execInstWithSvc,Arm64.execLogicalShift,Arm64.evalLogical,Arm64.execAddSubImm,
      Arm64.shiftVal,Arm64.shift64,Arm64.evalAddSub,State.readReg,State.writeReg,State.readReg64,
      State.writeReg64,Arm64.RegFile.read,Arm64.RegFile.write,State.advancePC,
      addWithCarry64_add,BitVec.add_assoc]

#print axioms arguments_effect

end Crypto.BlsFastAggregateVerifyCached.ARM64
