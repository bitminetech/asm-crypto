import Models.BlsFp12MulLineImage
import Proofs.BlsFp12MulLine.Plan

namespace Crypto.BlsFp12MulLine

inductive Callee where
  | multiply2 | add2 | subtract2 | twist2
  | add6 | subtract6 | rotate6
  deriving DecidableEq

def Site.callee : Site → Callee
  | .fp2 _ (.multiply ..) => .multiply2
  | .fp2 _ (.add ..) => .add2
  | .fp2 _ (.subtract ..) => .subtract2
  | .fp2 _ (.twist ..) => .twist2
  | .fp6 _ (.add ..) => .add6
  | .fp6 _ (.subtract ..) => .subtract6
  | .fp6 _ (.rotate ..) => .rotate6

def Site.destination : Site → Operand
  | .fp2 dst _ => .writable dst
  | .fp6 dst _ => dst.operand 0

def Site.firstArg : Site → Operand
  | .fp2 _ (.multiply a _) | .fp2 _ (.add a _) | .fp2 _ (.subtract a _) | .fp2 _ (.twist a) => a
  | .fp6 _ (.add a _) | .fp6 _ (.subtract a _) | .fp6 _ (.rotate a) => a.operand 0

def Site.secondArg : Site → Option Operand
  | .fp2 _ (.multiply _ b) | .fp2 _ (.add _ b) | .fp2 _ (.subtract _ b) => some b
  | .fp6 _ (.add _ b) | .fp6 _ (.subtract _ b) => some (b.operand 0)
  | .fp2 _ (.twist _) | .fp6 _ (.rotate _) => none

def Site.arguments (site : Site) : List Operand :=
  site.destination :: site.firstArg :: site.secondArg.toList

def Callee.armDelta : Callee → Int
  | .multiply2 => arm64Mul2Delta
  | .add2 => arm64Add2Delta
  | .subtract2 => arm64Sub2Delta
  | .twist2 => arm64Twist2Delta
  | .add6 => arm64Add6Delta
  | .subtract6 => arm64Sub6Delta
  | .rotate6 => arm64Rotate6Delta

def Callee.x86Delta : Callee → Int
  | .multiply2 => x86Mul2Delta
  | .add2 => x86Add2Delta
  | .subtract2 => x86Sub2Delta
  | .twist2 => x86Twist2Delta
  | .add6 => x86Add6Delta
  | .subtract6 => x86Sub6Delta
  | .rotate6 => x86Rotate6Delta

def Callee.rvDelta : Callee → Int
  | .multiply2 => riscvMul2Delta
  | .add2 => riscvAdd2Delta
  | .subtract2 => riscvSub2Delta
  | .twist2 => riscvTwist2Delta
  | .add6 => riscvAdd6Delta
  | .subtract6 => riscvSub6Delta
  | .rotate6 => riscvRotate6Delta

end Crypto.BlsFp12MulLine
