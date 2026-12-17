import Proofs.KzgG1Fft.RISCVFragments
import Proofs.BlsG1Mul.RISCVStandardCall

namespace Crypto.Kzg.G1Fft.RISCV64
open Crypto.Kzg.G1Fft.Image
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

def setupOps : List Op :=
  [scalar (.addi 2 2 (-432#64)) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 1 2 320#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 8 2 328#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 9 2 336#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 18 2 344#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 19 2 352#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 20 2 360#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 21 2 368#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 22 2 376#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 23 2 384#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 24 2 392#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 25 2 400#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 26 2 408#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 27 2 416#64) 2,
   scalar (.add 9 0 10) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 18 11 0#64) 4,
   scalar (.add 19 0 12) 2,
   scalar (.auipc 12 16384#64) 4,
   scalar (.addi 12 12 (-268#64)) 4]

theorem setup_bytes : setup = setupOps := by decide +kernel

theorem reversalCall_bytes : reversalCall = [linkedCall riscvReversalDelta 44] := by decide +kernel

def startOps : List Op :=
  [scalar (.addi 21 0 1#64) 2,
   scalar (.srli 22 18 1#6) 4]

theorem start_bytes : start = startOps := by decide +kernel

def stageGuardOps : List Op :=
  [scalar (.branch (Crypto.RISCV64.Branch.eq) 22 0 138#64) 4]

theorem stageGuard_bytes : stageGuard = stageGuardOps := by decide +kernel

def resetOps : List Op :=
  [scalar (.addi 23 0 0#64) 2]

theorem reset_bytes : reset = resetOps := by decide +kernel

def indicesOps : List Op :=
  [scalar (.addi 7 21 (-1#64)) 4,
   scalar (.and 7 23 7) 4,
   scalar (.add 5 23 23) 4,
   .core (.core (.core (.core (.sub 5 5 7 false)))),
   scalar (.add 6 5 21) 4,
   scalar (.addi 28 0 144#64) 4,
   .core (.core (.mul false 24 5 28)),
   scalar (.add 24 24 9) 2,
   .core (.core (.mul false 25 6 28)),
   scalar (.add 25 25 9) 2,
   .core (.core (.mul false 29 22 7)),
   scalar (.addi 11 2 288#64) 2,
   scalar (.slli 10 29 5#6) 4,
   scalar (.add 10 10 19) 2]

theorem indices_bytes : indices = indicesOps := by decide +kernel

theorem canonicalCall_bytes : canonicalCall = [linkedCall riscvCanonicalDelta 108] := by decide +kernel

def productArgsOps : List Op :=
  [scalar (.add 10 0 25) 2,
   scalar (.addi 11 2 288#64) 2,
   scalar (.add 12 0 2) 2]

theorem productArgs_bytes : productArgs = productArgsOps := by decide +kernel

theorem productCall_bytes : productCall = [linkedCall riscvMulDelta 118] := by decide +kernel

def negArgsOps : List Op :=
  [scalar (.add 10 0 2) 2,
   scalar (.addi 11 2 144#64) 2]

theorem negArgs_bytes : negArgs = negArgsOps := by decide +kernel

theorem negCall_bytes : negCall = [linkedCall riscvNegDelta 126] := by decide +kernel

def diffArgsOps : List Op :=
  [scalar (.add 10 0 24) 2,
   scalar (.addi 11 2 144#64) 2,
   scalar (.add 12 0 25) 2]

theorem diffArgs_bytes : diffArgs = diffArgsOps := by decide +kernel

theorem diffCall_bytes : diffCall = [linkedCall riscvAddDelta 136] := by decide +kernel

def sumArgsOps : List Op :=
  [scalar (.add 10 0 24) 2,
   scalar (.add 11 0 2) 2,
   scalar (.addi 12 2 144#64) 2]

theorem sumArgs_bytes : sumArgs = sumArgsOps := by decide +kernel

theorem sumCall_bytes : sumCall = [linkedCall riscvAddDelta 146] := by decide +kernel

def copyStartOps : List Op :=
  [scalar (.addi 5 2 144#64) 4,
   scalar (.addi 6 5 144#64) 4]

theorem copyStart_bytes : copyStart = copyStartOps := by decide +kernel

def copyOps : List Op :=
  [scalar (.load (Crypto.RISCV64.Width.double) 10 5 0#64) 4,
   scalar (.store (Crypto.RISCV64.Width.double) 10 24 0#64) 4,
   scalar (.addi 5 5 8#64) 2,
   scalar (.addi 24 24 8#64) 2,
   scalar (.branch (Crypto.RISCV64.Branch.ltu) 5 6 (-12#64)) 4]

theorem copy_bytes : copy = copyOps := by decide +kernel

def pairNextOps : List Op :=
  [scalar (.addi 23 23 1#64) 2,
   scalar (.srli 5 18 1#6) 4,
   scalar (.branch (Crypto.RISCV64.Branch.ltu) 23 5 (-120#64)) 4]

theorem pairNext_bytes : pairNext = pairNextOps := by decide +kernel

def stageNextOps : List Op :=
  [scalar (.add 21 21 21) 2,
   scalar (.srli 22 22 1#6) 4,
   scalar (.jump (-136#64)) 2]

theorem stageNext_bytes : stageNext = stageNextOps := by decide +kernel

def leaveOps : List Op :=
  [scalar (.addi 10 0 0#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 1 2 320#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 8 2 328#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 9 2 336#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 18 2 344#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 19 2 352#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 20 2 360#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 21 2 368#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 22 2 376#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 23 2 384#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 24 2 392#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 25 2 400#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 26 2 408#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 27 2 416#64) 2,
   scalar (.addi 2 2 432#64) 2,
   scalar (.ret) 2]

theorem leave_bytes : leave = leaveOps := by decide +kernel

end Crypto.Kzg.G1Fft.RISCV64
