import Proofs.KzgFft.RISCVFragments
import Proofs.BlsG1Mul.RISCVStandardCall

namespace Crypto.Kzg.Fft.RISCV64
open Crypto.Kzg.Fft.Image
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op scalar)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

def setupOps : List Op :=
  [scalar (.addi 2 2 (-176#64)) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 1 2 64#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 8 2 72#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 9 2 80#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 18 2 88#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 19 2 96#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 20 2 104#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 21 2 112#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 22 2 120#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 23 2 128#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 24 2 136#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 25 2 144#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 26 2 152#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 27 2 160#64) 2,
   scalar (.add 9 0 10) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 18 11 0#64) 4,
   scalar (.add 19 0 12) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 20 13 0#64) 4,
   scalar (.auipc 12 24576#64) 4,
   scalar (.addi 12 12 (-936#64)) 4]

theorem setup_bytes : setup = setupOps := by decide +kernel

theorem reversalCall_bytes : reversalCall = [.core (linkedCall riscvReversalDelta 48)] := by decide +kernel

def startOps : List Op :=
  [scalar (.addi 21 0 0#64) 2,
   scalar (.srli 22 18 1#6) 4]

theorem start_bytes : start = startOps := by decide +kernel

def stageGuardOps : List Op :=
  [scalar (.branch (Crypto.RISCV64.Branch.eq) 22 0 160#64) 4]

theorem stageGuard_bytes : stageGuard = stageGuardOps := by decide +kernel

def resetOps : List Op :=
  [scalar (.addi 23 0 0#64) 2]

theorem reset_bytes : reset = resetOps := by decide +kernel

def indicesOps : List Op :=
  [.core (.shiftRight 5 23 21),
   scalar (.addi 6 0 1#64) 2,
   .shiftLeft 6 6 21,
   scalar (.addi 7 6 (-1#64)) 4,
   scalar (.and 7 23 7) 4,
   scalar (.addi 28 21 1#64) 4,
   .shiftLeft 5 5 28,
   scalar (.add 24 5 7) 4,
   scalar (.add 25 24 6) 4,
   .core (.core (.core (.mul false 29 22 7)))]

theorem indices_bytes : indices = indicesOps := by decide +kernel

def directionOps : List Op :=
  [scalar (.branch (Crypto.RISCV64.Branch.eq) 20 0 16#64) 4]

theorem direction_bytes : direction = directionOps := by decide +kernel

def invertIndexOps : List Op :=
  [.core (.core (.core (.core (.core (.sub 29 18 29 false))))),
   scalar (.addi 30 18 (-1#64)) 4,
   scalar (.and 29 29 30) 4]

theorem invertIndex_bytes : invertIndex = invertIndexOps := by decide +kernel

def productArgsOps : List Op :=
  [scalar (.add 12 0 2) 2,
   scalar (.slli 10 25 5#6) 4,
   scalar (.add 10 10 9) 2,
   scalar (.slli 11 29 5#6) 4,
   scalar (.add 11 11 19) 2]

theorem productArgs_bytes : productArgs = productArgsOps := by decide +kernel

theorem productCall_bytes : productCall = [.core (linkedCall riscvMulDelta 132)] := by decide +kernel

def diffArgsOps : List Op :=
  [scalar (.slli 12 25 5#6) 4,
   scalar (.add 12 12 9) 2,
   scalar (.slli 10 24 5#6) 4,
   scalar (.add 10 10 9) 2,
   scalar (.add 11 0 2) 2]

theorem diffArgs_bytes : diffArgs = diffArgsOps := by decide +kernel

theorem diffCall_bytes : diffCall = [.core (linkedCall riscvSubDelta 150)] := by decide +kernel

def sumArgsOps : List Op :=
  [scalar (.slli 10 24 5#6) 4,
   scalar (.add 10 10 9) 2,
   scalar (.add 11 0 2) 2,
   scalar (.addi 12 2 32#64) 2]

theorem sumArgs_bytes : sumArgs = sumArgsOps := by decide +kernel

theorem sumCall_bytes : sumCall = [.core (linkedCall riscvAddDelta 164)] := by decide +kernel

def copyOps : List Op :=
  [scalar (.slli 5 24 5#6) 4,
   scalar (.add 5 5 9) 2,
   scalar (.addi 29 2 32#64) 4,
   scalar (.add 30 0 5) 2,
   scalar (.addi 7 0 4#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 28 29 0#64) 4,
   scalar (.store (Crypto.RISCV64.Width.double) 28 30 0#64) 4,
   scalar (.addi 29 29 8#64) 2,
   scalar (.addi 30 30 8#64) 2,
   scalar (.addi 7 7 (-1#64)) 2,
   scalar (.branch (Crypto.RISCV64.Branch.ne) 7 0 (-14#64)) 4]

theorem copy_bytes : copy = copyOps := by decide +kernel

def pairNextOps : List Op :=
  [scalar (.addi 23 23 1#64) 2,
   scalar (.srli 5 18 1#6) 4,
   scalar (.branch (Crypto.RISCV64.Branch.ltu) 23 5 (-142#64)) 4]

theorem pairNext_bytes : pairNext = pairNextOps := by decide +kernel

def stageNextOps : List Op :=
  [scalar (.addi 21 21 1#64) 2,
   scalar (.srli 22 22 1#6) 4,
   scalar (.jump (-158#64)) 2]

theorem stageNext_bytes : stageNext = stageNextOps := by decide +kernel

def inverseGuardOps : List Op :=
  [scalar (.branch (Crypto.RISCV64.Branch.eq) 20 0 88#64) 4]

theorem inverseGuard_bytes : inverseGuard = inverseGuardOps := by decide +kernel

def halfWriteOps : List Op :=
  [scalar (.addi 5 0 63#64) 4,
   .core (.core (.core (.core (.core (.sub 5 5 21 false))))),
   scalar (.addi 6 0 1#64) 2,
   .shiftLeft 6 6 5,
   scalar (.store (Crypto.RISCV64.Width.double) 0 2 0#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 0 2 8#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 0 2 16#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 6 2 24#64) 2]

theorem halfWrite_bytes : halfWrite = halfWriteOps := by decide +kernel

def doubleArgsOps : List Op :=
  [scalar (.add 10 0 2) 2,
   scalar (.add 11 0 2) 2,
   scalar (.addi 12 2 32#64) 2]

theorem doubleArgs_bytes : doubleArgs = doubleArgsOps := by decide +kernel

theorem doubleCall_bytes : doubleCall = [.core (linkedCall riscvAddDelta 250)] := by decide +kernel

def scaleStartOps : List Op :=
  [scalar (.addi 23 0 0#64) 2]

theorem scaleStart_bytes : scaleStart = scaleStartOps := by decide +kernel

def scaleArgsOps : List Op :=
  [scalar (.slli 10 23 5#6) 4,
   scalar (.add 10 10 9) 2,
   scalar (.addi 11 2 32#64) 2,
   scalar (.add 12 0 2) 2]

theorem scaleArgs_bytes : scaleArgs = scaleArgsOps := by decide +kernel

theorem scaleCall_bytes : scaleCall = [.core (linkedCall riscvMulDelta 266)] := by decide +kernel

def scaleCopyOps : List Op :=
  [scalar (.slli 5 23 5#6) 4,
   scalar (.add 5 5 9) 2,
   scalar (.add 29 0 2) 2,
   scalar (.add 30 0 5) 2,
   scalar (.addi 7 0 4#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 28 29 0#64) 4,
   scalar (.store (Crypto.RISCV64.Width.double) 28 30 0#64) 4,
   scalar (.addi 29 29 8#64) 2,
   scalar (.addi 30 30 8#64) 2,
   scalar (.addi 7 7 (-1#64)) 2,
   scalar (.branch (Crypto.RISCV64.Branch.ne) 7 0 (-14#64)) 4]

theorem scaleCopy_bytes : scaleCopy = scaleCopyOps := by decide +kernel

def scaleNextOps : List Op :=
  [scalar (.addi 23 23 1#64) 2,
   scalar (.branch (Crypto.RISCV64.Branch.ltu) 23 18 (-46#64)) 4]

theorem scaleNext_bytes : scaleNext = scaleNextOps := by decide +kernel

def leaveOps : List Op :=
  [scalar (.addi 10 0 0#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 1 2 64#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 8 2 72#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 9 2 80#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 18 2 88#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 19 2 96#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 20 2 104#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 21 2 112#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 22 2 120#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 23 2 128#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 24 2 136#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 25 2 144#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 26 2 152#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 27 2 160#64) 2,
   scalar (.addi 2 2 176#64) 2,
   scalar (.ret) 2]

theorem leave_bytes : leave = leaveOps := by decide +kernel

end Crypto.Kzg.Fft.RISCV64
