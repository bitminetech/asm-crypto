import Proofs.KzgEvaluate.RISCVFragments
import Proofs.BlsG1Mul.RISCVStandardCall

namespace Crypto.Kzg.Evaluate.RISCV64
open Crypto.Kzg.Evaluate.Image
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

def setupOps : List Op :=
  [scalar (.addi 2 2 (-208#64)) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 1 2 96#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 8 2 104#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 9 2 112#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 18 2 120#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 19 2 128#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 20 2 136#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 21 2 144#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 22 2 152#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 23 2 160#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 24 2 168#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 25 2 176#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 26 2 184#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 27 2 192#64) 2,
   scalar (.add 9 0 13) 2,
   scalar (.add 18 0 11) 2,
   scalar (.add 19 0 10) 2,
   scalar (.add 20 0 12) 2,
   .core (.core (.core (.core (.lui 5 131072#64)))),
   scalar (.add 21 20 5) 4,
   .core (.core (.core (.core (.lui 5 262144#64)))),
   scalar (.add 22 20 5) 4,
   scalar (.add 10 0 20) 2]

theorem setup_bytes : setup = setupOps := by decide +kernel

theorem domainCall_bytes : domainCall = [linkedCall riscvDomainDelta 54] := by decide +kernel

def startOps : List Op :=
  [scalar (.addi 23 0 0#64) 2]

theorem start_bytes : start = startOps := by decide +kernel

def compareOps : List Op :=
  [scalar (.slli 11 23 5#6) 4,
   scalar (.add 11 11 20) 2,
   scalar (.add 12 0 19) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 10 11 0#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 13 12 0#64) 2,
   scalar (.xor 10 10 13) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 14 11 8#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 13 12 8#64) 2,
   scalar (.xor 14 14 13) 2,
   scalar (.or 10 10 14) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 14 11 16#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 13 12 16#64) 2,
   scalar (.xor 14 14 13) 2,
   scalar (.or 10 10 14) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 14 11 24#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 13 12 24#64) 2,
   scalar (.xor 14 14 13) 2,
   scalar (.or 10 10 14) 2,
   scalar (.branch (Crypto.RISCV64.Branch.ne) 10 0 26#64) 2]

theorem compare_bytes : compare = compareOps := by decide +kernel

def hitCopyOps : List Op :=
  [scalar (.slli 11 23 5#6) 4,
   scalar (.add 11 11 18) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 12 11 0#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 12 9 0#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 12 11 8#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 12 9 8#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 12 11 16#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 12 9 16#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 12 11 24#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 12 9 24#64) 2]

theorem hitCopy_bytes : hitCopy = hitCopyOps := by decide +kernel

def hitExitOps : List Op :=
  [scalar (.jump 204#64) 2]

theorem hitExit_bytes : hitExit = hitExitOps := by decide +kernel

def scanNextOps : List Op :=
  [scalar (.addi 23 23 1#64) 2,
   scalar (.addi 5 0 4096#64) 2,
   scalar (.branch (Crypto.RISCV64.Branch.ltu) 23 5 (-68#64)) 4]

theorem scanNext_bytes : scanNext = scanNextOps := by decide +kernel

def rewindOps : List Op :=
  [scalar (.addi 23 0 0#64) 2]

theorem rewind_bytes : rewind = rewindOps := by decide +kernel

def subArgsOps : List Op :=
  [scalar (.slli 11 23 5#6) 4,
   scalar (.add 12 21 11) 4,
   scalar (.add 10 0 19) 2,
   scalar (.add 11 11 20) 2]

theorem subArgs_bytes : subArgs = subArgsOps := by decide +kernel

theorem subCall_bytes : subCall = [linkedCall riscvSubDelta 146] := by decide +kernel

def nextOps : List Op :=
  [scalar (.addi 23 23 1#64) 2,
   scalar (.addi 5 0 4096#64) 2,
   scalar (.branch (Crypto.RISCV64.Branch.ltu) 23 5 (-20#64)) 4]

theorem next_bytes : next = nextOps := by decide +kernel

def batchArgsOps : List Op :=
  [scalar (.add 12 0 22) 2,
   scalar (.add 10 0 21) 2,
   scalar (.auipc 11 8192#64) 4,
   scalar (.addi 11 11 (-698#64)) 4]

theorem batchArgs_bytes : batchArgs = batchArgsOps := by decide +kernel

theorem batchCall_bytes : batchCall = [linkedCall riscvBatchDelta 170] := by decide +kernel

def clearOps : List Op :=
  [scalar (.store (Crypto.RISCV64.Width.double) 0 9 0#64) 4,
   scalar (.store (Crypto.RISCV64.Width.double) 0 9 8#64) 4,
   scalar (.store (Crypto.RISCV64.Width.double) 0 9 16#64) 4,
   scalar (.store (Crypto.RISCV64.Width.double) 0 9 24#64) 4,
   scalar (.addi 23 0 0#64) 2]

theorem clear_bytes : clear = clearOps := by decide +kernel

def scaleArgsOps : List Op :=
  [scalar (.slli 11 23 5#6) 4,
   scalar (.add 12 0 2) 2,
   scalar (.add 10 18 11) 4,
   scalar (.add 11 11 20) 2]

theorem scaleArgs_bytes : scaleArgs = scaleArgsOps := by decide +kernel

theorem scaleCall_bytes : scaleCall = [linkedCall riscvMulDelta 204] := by decide +kernel

def weightArgsOps : List Op :=
  [scalar (.add 10 0 2) 2,
   scalar (.slli 11 23 5#6) 4,
   scalar (.add 11 11 22) 2,
   scalar (.addi 12 2 64#64) 2]

theorem weightArgs_bytes : weightArgs = weightArgsOps := by decide +kernel

theorem weightCall_bytes : weightCall = [linkedCall riscvMulDelta 218] := by decide +kernel

def addArgsOps : List Op :=
  [scalar (.add 10 0 9) 2,
   scalar (.addi 11 2 64#64) 2,
   scalar (.add 12 0 2) 2]

theorem addArgs_bytes : addArgs = addArgsOps := by decide +kernel

theorem addCall_bytes : addCall = [linkedCall riscvAddDelta 228] := by decide +kernel

def copyOps : List Op :=
  [scalar (.load (Crypto.RISCV64.Width.double) 28 2 0#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 28 9 0#64) 4,
   scalar (.load (Crypto.RISCV64.Width.double) 28 2 8#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 28 9 8#64) 4,
   scalar (.load (Crypto.RISCV64.Width.double) 28 2 16#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 28 9 16#64) 4,
   scalar (.load (Crypto.RISCV64.Width.double) 28 2 24#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 28 9 24#64) 4]

theorem copy_bytes : copy = copyOps := by decide +kernel

def advanceOps : List Op :=
  [scalar (.addi 23 23 1#64) 2,
   scalar (.addi 5 0 4096#64) 2,
   scalar (.branch (Crypto.RISCV64.Branch.ltu) 23 5 (-68#64)) 4]

theorem advance_bytes : advance = advanceOps := by decide +kernel

def exponentOps : List Op :=
  [scalar (.addi 5 0 4096#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 5 2 64#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 0 2 72#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 0 2 80#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 0 2 88#64) 2]

theorem exponent_bytes : exponent = exponentOps := by decide +kernel

def powerArgsOps : List Op :=
  [scalar (.add 10 0 19) 2,
   scalar (.addi 11 2 64#64) 2,
   scalar (.add 12 0 2) 2]

theorem powerArgs_bytes : powerArgs = powerArgsOps := by decide +kernel

theorem powerCall_bytes : powerCall = [linkedCall riscvPowerDelta 280] := by decide +kernel

def minusArgsOps : List Op :=
  [scalar (.add 10 0 2) 2,
   scalar (.add 11 0 20) 2,
   scalar (.addi 12 2 64#64) 2]

theorem minusArgs_bytes : minusArgs = minusArgsOps := by decide +kernel

theorem minusCall_bytes : minusCall = [linkedCall riscvSubDelta 290] := by decide +kernel

def factorArgsOps : List Op :=
  [scalar (.add 10 0 9) 2,
   scalar (.addi 11 2 64#64) 2,
   scalar (.add 12 0 2) 2]

theorem factorArgs_bytes : factorArgs = factorArgsOps := by decide +kernel

theorem factorCall_bytes : factorCall = [linkedCall riscvMulDelta 300] := by decide +kernel

def reciprocalOps : List Op :=
  [scalar (.addi 5 0 1#64) 2,
   scalar (.slli 5 5 52#6) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 0 2 64#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 0 2 72#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 0 2 80#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 5 2 88#64) 2]

theorem reciprocal_bytes : reciprocal = reciprocalOps := by decide +kernel

def finishArgsOps : List Op :=
  [scalar (.add 10 0 2) 2,
   scalar (.addi 11 2 64#64) 2,
   scalar (.add 12 0 9) 2]

theorem finishArgs_bytes : finishArgs = finishArgsOps := by decide +kernel

theorem finishCall_bytes : finishCall = [linkedCall riscvMulDelta 322] := by decide +kernel

def leaveOps : List Op :=
  [scalar (.addi 10 0 0#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 1 2 96#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 8 2 104#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 9 2 112#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 18 2 120#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 19 2 128#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 20 2 136#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 21 2 144#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 22 2 152#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 23 2 160#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 24 2 168#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 25 2 176#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 26 2 184#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 27 2 192#64) 2,
   scalar (.addi 2 2 208#64) 2,
   scalar (.ret) 2]

theorem leave_bytes : leave = leaveOps := by decide +kernel

end Crypto.Kzg.Evaluate.RISCV64
