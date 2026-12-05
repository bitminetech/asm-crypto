import Proofs.BlsFp12Square.ARMDispatch

namespace Crypto.BlsFp12Square.ARM64

structure ChildResult (initial curr out : Arm64.State) (site : Site) : Prop where
  value : Step (layout initial) site curr.mem out.mem
  returns : out.pc = curr.readReg64 .lr
  stack : out.sp = curr.sp
  live : out.status = .Running
  resultPointer : out.readReg64 .x19 = curr.readReg64 .x19
  leftPointer : out.readReg64 .x20 = curr.readReg64 .x20
  rightPointer : out.readReg64 .x21 = curr.readReg64 .x21
  x18 : out.readReg64 .x18 = curr.readReg64 .x18
  vectors : out.vregs = curr.vregs
  fpsr : out.fpsr = curr.fpsr
  threadPointer : out.tpidrEl0 = curr.tpidrEl0

end Crypto.BlsFp12Square.ARM64
