import Proofs.KzgQuotientInDomain.RISCVFragments
import Proofs.BlsG1Mul.RISCVStandardCall

namespace Crypto.Kzg.QuotientInDomain.RISCV64
open Crypto.Kzg.QuotientInDomain.Image
open Crypto.X25519.Invert.RISCV64 (Op scalar)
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
   scalar (.add 9 0 14) 2,
   scalar (.add 18 0 10) 2,
   scalar (.add 19 0 11) 2,
   scalar (.add 20 0 12) 2,
   scalar (.add 21 0 13) 2,
   .core (.core (.core (.core (.lui 5 131072#64)))),
   scalar (.add 22 21 5) 4,
   .core (.core (.core (.core (.lui 5 262144#64)))),
   scalar (.add 23 21 5) 4,
   scalar (.add 10 0 21) 2]

theorem setup_bytes : setup = setupOps := by decide +kernel

theorem domainCall_bytes : domainCall = [linkedCall riscvDomainDelta 56] := by decide +kernel

def startOps : List Op :=
  [scalar (.addi 24 0 0#64) 2]

theorem start_bytes : start = startOps := by decide +kernel

def subArgsOps : List Op :=
  [scalar (.slli 11 24 5#6) 4,
   scalar (.add 12 0 2) 2,
   scalar (.add 10 0 18) 2,
   scalar (.add 11 11 21) 2]

theorem subArgs_bytes : subArgs = subArgsOps := by decide +kernel

theorem subCall_bytes : subCall = [linkedCall riscvSubDelta 72] := by decide +kernel

def mulArgsOps : List Op :=
  [scalar (.slli 12 24 5#6) 4,
   scalar (.add 12 12 22) 2,
   scalar (.add 10 0 18) 2,
   scalar (.add 11 0 2) 2]

theorem mulArgs_bytes : mulArgs = mulArgsOps := by decide +kernel

theorem mulCall_bytes : mulCall = [linkedCall riscvMulDelta 86] := by decide +kernel

def nextOps : List Op :=
  [scalar (.addi 24 24 1#64) 2,
   scalar (.addi 5 0 4096#64) 2,
   scalar (.branch (Crypto.RISCV64.Branch.ltu) 24 5 (-32#64)) 4]

theorem next_bytes : next = nextOps := by decide +kernel

def batchArgsOps : List Op :=
  [scalar (.add 12 0 23) 2,
   scalar (.add 10 0 22) 2,
   scalar (.auipc 11 8192#64) 4,
   scalar (.addi 11 11 (-1038#64)) 4]

theorem batchArgs_bytes : batchArgs = batchArgsOps := by decide +kernel

theorem batchCall_bytes : batchCall = [linkedCall riscvBatchDelta 110] := by decide +kernel

def clearOps : List Op :=
  [scalar (.store (Crypto.RISCV64.Width.double) 0 9 0#64) 4,
   scalar (.store (Crypto.RISCV64.Width.double) 0 9 8#64) 4,
   scalar (.store (Crypto.RISCV64.Width.double) 0 9 16#64) 4,
   scalar (.store (Crypto.RISCV64.Width.double) 0 9 24#64) 4,
   scalar (.addi 24 0 0#64) 2]

theorem clear_bytes : clear = clearOps := by decide +kernel

def diffArgsOps : List Op :=
  [scalar (.slli 25 24 5#6) 4,
   scalar (.add 25 25 21) 2,
   scalar (.add 12 0 2) 2,
   scalar (.slli 10 24 5#6) 4,
   scalar (.add 10 10 19) 2,
   scalar (.add 11 0 20) 2]

theorem diffArgs_bytes : diffArgs = diffArgsOps := by decide +kernel

theorem diffCall_bytes : diffCall = [linkedCall riscvSubDelta 148] := by decide +kernel

def scaleArgsOps : List Op :=
  [scalar (.add 10 0 2) 2,
   scalar (.add 11 0 25) 2,
   scalar (.addi 12 2 32#64) 2]

theorem scaleArgs_bytes : scaleArgs = scaleArgsOps := by decide +kernel

theorem scaleCall_bytes : scaleCall = [linkedCall riscvMulDelta 158] := by decide +kernel

def weightArgsOps : List Op :=
  [scalar (.addi 10 2 32#64) 2,
   scalar (.slli 11 24 5#6) 4,
   scalar (.add 11 11 23) 2,
   scalar (.add 12 0 2) 2]

theorem weightArgs_bytes : weightArgs = weightArgsOps := by decide +kernel

theorem weightCall_bytes : weightCall = [linkedCall riscvMulDelta 172] := by decide +kernel

def addArgsOps : List Op :=
  [scalar (.add 10 0 9) 2,
   scalar (.add 11 0 2) 2,
   scalar (.addi 12 2 32#64) 2]

theorem addArgs_bytes : addArgs = addArgsOps := by decide +kernel

theorem addCall_bytes : addCall = [linkedCall riscvAddDelta 182] := by decide +kernel

def copyOps : List Op :=
  [scalar (.load (Crypto.RISCV64.Width.double) 28 2 32#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 28 9 0#64) 4,
   scalar (.load (Crypto.RISCV64.Width.double) 28 2 40#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 28 9 8#64) 4,
   scalar (.load (Crypto.RISCV64.Width.double) 28 2 48#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 28 9 16#64) 4,
   scalar (.load (Crypto.RISCV64.Width.double) 28 2 56#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 28 9 24#64) 4]

theorem copy_bytes : copy = copyOps := by decide +kernel

def advanceOps : List Op :=
  [scalar (.addi 24 24 1#64) 2,
   scalar (.addi 5 0 4096#64) 2,
   scalar (.branch (Crypto.RISCV64.Branch.ltu) 24 5 (-82#64)) 4]

theorem advance_bytes : advance = advanceOps := by decide +kernel

def finishOps : List Op :=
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

theorem finish_bytes : finish = finishOps := by decide +kernel

end Crypto.Kzg.QuotientInDomain.RISCV64
