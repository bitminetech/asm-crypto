import Proofs.KzgFk20.RISCVFragments
import Proofs.BlsG1Mul.RISCVStandardCall

namespace Crypto.Kzg.Fk20.RISCV64
open Crypto.Kzg.Fk20.Image
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

def setupOps : List Op :=
  [scalar (.addi 2 2 (-112#64)) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 1 2 0#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 8 2 8#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 9 2 16#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 18 2 24#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 19 2 32#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 20 2 40#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 21 2 48#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 22 2 56#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 23 2 64#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 24 2 72#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 25 2 80#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 26 2 88#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 27 2 96#64) 2,
   scalar (.add 9 0 10) 2,
   scalar (.add 18 0 11) 2,
   scalar (.add 19 0 12) 2,
   scalar (.add 20 0 13) 2,
   scalar (.add 21 0 14) 2,
   scalar (.add 10 0 18) 2,
   scalar (.add 11 0 19) 2,
   .core (.core (.core (.core (.lui 12 262144#64)))),
   scalar (.add 12 12 11) 2,
   scalar (.add 13 0 20) 2]

theorem setup_bytes : setup = setupOps := by decide +kernel

theorem extendedCall_bytes : extendedCall = [linkedCall riscvExtendedDelta 50] := by decide +kernel

def shiftStartOps : List Op :=
  [.core (.core (.core (.core (.lui 5 524288#64)))),
   scalar (.add 22 19 5) 4,
   scalar (.addi 23 0 1#64) 2]

theorem shiftStart_bytes : shiftStart = shiftStartOps := by decide +kernel

def linearArgsOps : List Op :=
  [scalar (.addi 6 23 (-1#64)) 4,
   scalar (.addi 5 0 144#64) 4,
   .core (.core (.mul false 10 6 5)),
   scalar (.add 10 10 22) 2,
   .core (.core (.core (.core (.lui 5 589824#64)))),
   scalar (.add 11 9 5) 4,
   scalar (.slli 12 23 11#6) 4,
   scalar (.add 12 12 18) 2,
   scalar (.slli 13 23 6#6) 4,
   scalar (.addi 5 0 4096#64) 2,
   .core (.core (.core (.core (.sub 13 5 13 false)))),
   .core (.core (.core (.core (.lui 5 548864#64)))),
   scalar (.add 14 19 5) 4,
   scalar (.store (Crypto.RISCV64.Width.double) 13 14 0#64) 2,
   scalar (.addi 5 0 36864#64) 2,
   scalar (.addi 5 5 296#64) 4,
   scalar (.slli 13 13 5#6) 2,
   scalar (.add 5 5 13) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 5 14 8#64) 4,
   scalar (.add 5 0 10) 2,
   scalar (.add 10 0 11) 2,
   scalar (.add 11 0 12) 2,
   scalar (.add 12 0 14) 2,
   scalar (.addi 13 14 8#64) 4,
   scalar (.add 14 0 5) 2]

theorem linearArgs_bytes : linearArgs = linearArgsOps := by decide +kernel

theorem linearCall_bytes : linearCall = [linkedCall riscvLincombDelta 140] := by decide +kernel

def linearNextOps : List Op :=
  [scalar (.addi 23 23 1#64) 2,
   scalar (.addi 5 0 64#64) 4,
   scalar (.branch (Crypto.RISCV64.Branch.ltu) 23 5 (-86#64)) 4]

theorem linearNext_bytes : linearNext = linearNextOps := by decide +kernel

def padStartOps : List Op :=
  [scalar (.addi 23 0 63#64) 4]

theorem padStart_bytes : padStart = padStartOps := by decide +kernel

def padXOps : List Op :=
  [scalar (.addi 5 0 144#64) 4,
   .core (.core (.mul false 14 23 5)),
   scalar (.add 14 14 22) 2,
   scalar (.auipc 29 4096#64) 4,
   scalar (.addi 29 29 16#64) 4,
   scalar (.addi 29 29 56#64) 4,
   scalar (.add 30 0 14) 2,
   scalar (.addi 7 0 6#64) 2]

theorem padX_bytes : padX = padXOps := by decide +kernel

def copyXOps : List Op :=
  [scalar (.load (Crypto.RISCV64.Width.double) 28 29 0#64) 4,
   scalar (.store (Crypto.RISCV64.Width.double) 28 30 0#64) 4,
   scalar (.addi 29 29 8#64) 2,
   scalar (.addi 30 30 8#64) 2,
   scalar (.addi 7 7 (-1#64)) 2,
   scalar (.branch (Crypto.RISCV64.Branch.ne) 7 0 (-14#64)) 4]

theorem copyX_bytes : copyX = copyXOps := by decide +kernel

def padYOps : List Op :=
  [scalar (.auipc 29 4096#64) 4,
   scalar (.addi 29 29 (-18#64)) 4,
   scalar (.addi 29 29 56#64) 4,
   scalar (.addi 30 14 48#64) 4,
   scalar (.addi 7 0 6#64) 2]

theorem padY_bytes : padY = padYOps := by decide +kernel

def copyYOps : List Op :=
  [scalar (.load (Crypto.RISCV64.Width.double) 28 29 0#64) 4,
   scalar (.store (Crypto.RISCV64.Width.double) 28 30 0#64) 4,
   scalar (.addi 29 29 8#64) 2,
   scalar (.addi 30 30 8#64) 2,
   scalar (.addi 7 7 (-1#64)) 2,
   scalar (.branch (Crypto.RISCV64.Branch.ne) 7 0 (-14#64)) 4]

theorem copyY_bytes : copyY = copyYOps := by decide +kernel

def padZOps : List Op :=
  [scalar (.addi 30 14 96#64) 4,
   scalar (.addi 7 0 6#64) 2]

theorem padZ_bytes : padZ = padZOps := by decide +kernel

def zeroZOps : List Op :=
  [scalar (.store (Crypto.RISCV64.Width.double) 0 30 0#64) 4,
   scalar (.addi 30 30 8#64) 2,
   scalar (.addi 7 7 (-1#64)) 2,
   scalar (.branch (Crypto.RISCV64.Branch.ne) 7 0 (-8#64)) 4]

theorem zeroZ_bytes : zeroZ = zeroZOps := by decide +kernel

def padNextOps : List Op :=
  [scalar (.addi 23 23 1#64) 2,
   scalar (.addi 5 0 128#64) 4,
   scalar (.branch (Crypto.RISCV64.Branch.ltu) 23 5 (-104#64)) 4]

theorem padNext_bytes : padNext = padNextOps := by decide +kernel

def rootsArgsOps : List Op :=
  [.core (.core (.core (.core (.lui 5 544768#64)))),
   scalar (.addi 5 5 (-2048#64)) 4,
   scalar (.add 10 19 5) 4,
   scalar (.add 11 0 10) 2,
   scalar (.auipc 10 4096#64) 4,
   scalar (.addi 10 10 (-984#64)) 4]

theorem rootsArgs_bytes : rootsArgs = rootsArgsOps := by decide +kernel

theorem rootsCall_bytes : rootsCall = [linkedCall riscvRootsDelta 288] := by decide +kernel

def fftArgsOps : List Op :=
  [scalar (.add 10 0 22) 2,
   scalar (.auipc 11 16384#64) 4,
   scalar (.addi 11 11 (-782#64)) 4,
   .core (.core (.core (.core (.lui 5 544768#64)))),
   scalar (.addi 5 5 (-2048#64)) 4,
   scalar (.add 12 19 5) 4]

theorem fftArgs_bytes : fftArgs = fftArgsOps := by decide +kernel

theorem fftCall_bytes : fftCall = [linkedCall riscvFftDelta 314] := by decide +kernel

def reversalArgsOps : List Op :=
  [scalar (.add 10 0 22) 2,
   scalar (.auipc 11 16384#64) 4,
   scalar (.addi 11 11 (-808#64)) 4,
   scalar (.auipc 12 16384#64) 4,
   scalar (.addi 12 12 (-784#64)) 4]

theorem reversalArgs_bytes : reversalArgs = reversalArgsOps := by decide +kernel

theorem reversalCall_bytes : reversalCall = [linkedCall riscvReversalDelta 336] := by decide +kernel

def proofStartOps : List Op :=
  [scalar (.addi 23 0 0#64) 2]

theorem proofStart_bytes : proofStart = proofStartOps := by decide +kernel

def compressArgsOps : List Op :=
  [scalar (.addi 5 0 144#64) 4,
   .core (.core (.mul false 10 23 5)),
   scalar (.add 10 10 22) 2,
   scalar (.addi 5 0 48#64) 4,
   .core (.core (.mul false 11 23 5)),
   scalar (.add 11 11 21) 2]

theorem compressArgs_bytes : compressArgs = compressArgsOps := by decide +kernel

theorem compressCall_bytes : compressCall = [linkedCall riscvCompressDelta 362] := by decide +kernel

def compressNextOps : List Op :=
  [scalar (.addi 23 23 1#64) 2,
   scalar (.addi 5 0 128#64) 4,
   scalar (.branch (Crypto.RISCV64.Branch.ltu) 23 5 (-30#64)) 4]

theorem compressNext_bytes : compressNext = compressNextOps := by decide +kernel

def leaveOps : List Op :=
  [scalar (.load (Crypto.RISCV64.Width.double) 1 2 0#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 8 2 8#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 9 2 16#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 18 2 24#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 19 2 32#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 20 2 40#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 21 2 48#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 22 2 56#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 23 2 64#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 24 2 72#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 25 2 80#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 26 2 88#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 27 2 96#64) 2,
   scalar (.addi 2 2 112#64) 2,
   scalar (.ret) 2]

theorem leave_bytes : leave = leaveOps := by decide +kernel

end Crypto.Kzg.Fk20.RISCV64
