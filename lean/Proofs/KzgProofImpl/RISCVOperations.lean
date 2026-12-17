import Proofs.KzgProofImpl.RISCVFragments
import Proofs.BlsG1Mul.RISCVStandardCall

namespace Crypto.Kzg.ProofImpl.RISCV64
open Crypto.Kzg.ProofImpl.Image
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
   scalar (.add 22 0 15) 2,
   scalar (.add 13 0 22) 2,
   scalar (.add 11 0 18) 2,
   scalar (.add 10 0 19) 2,
   .core (.core (.core (.core (.lui 5 655360#64)))),
   scalar (.add 12 20 5) 4,
   .core (.core (.core (.core (.lui 14 393216#64)))),
   scalar (.store (Crypto.RISCV64.Width.double) 14 12 0#64) 2]

theorem setup_bytes : setup = setupOps := by decide +kernel

theorem evaluateCall_bytes : evaluateCall = [linkedCall riscvEvaluateDelta 60] := by decide +kernel

def domainArgsOps : List Op :=
  [scalar (.add 10 0 20) 2]

theorem domainArgs_bytes : domainArgs = domainArgsOps := by decide +kernel

theorem domainCall_bytes : domainCall = [linkedCall riscvDomainDelta 66] := by decide +kernel

def startOps : List Op :=
  [scalar (.addi 23 0 0#64) 2]

theorem start_bytes : start = startOps := by decide +kernel

def shiftArgsOps : List Op :=
  [scalar (.slli 24 23 5#6) 4,
   .core (.core (.core (.core (.lui 5 131072#64)))),
   scalar (.add 12 20 5) 4,
   scalar (.add 12 12 24) 2,
   scalar (.add 10 18 24) 4,
   scalar (.add 11 0 22) 2]

theorem shiftArgs_bytes : shiftArgs = shiftArgsOps := by decide +kernel

theorem shiftCall_bytes : shiftCall = [linkedCall riscvSubDelta 92] := by decide +kernel

def denArgsOps : List Op :=
  [.core (.core (.core (.core (.lui 5 262144#64)))),
   scalar (.add 12 20 5) 4,
   scalar (.add 12 12 24) 2,
   scalar (.add 10 20 24) 4,
   scalar (.add 11 0 19) 2]

theorem denArgs_bytes : denArgs = denArgsOps := by decide +kernel

theorem denCall_bytes : denCall = [linkedCall riscvSubDelta 112] := by decide +kernel

def nextOps : List Op :=
  [scalar (.addi 23 23 1#64) 2,
   scalar (.addi 5 0 4096#64) 2,
   scalar (.branch (Crypto.RISCV64.Branch.ltu) 23 5 (-48#64)) 4]

theorem next_bytes : next = nextOps := by decide +kernel

def batchArgsOps : List Op :=
  [.core (.core (.core (.core (.lui 5 393216#64)))),
   scalar (.add 12 20 5) 4,
   .core (.core (.core (.core (.lui 5 262144#64)))),
   scalar (.add 10 20 5) 4,
   scalar (.auipc 11 8192#64) 4,
   scalar (.addi 11 11 (-1348#64)) 4]

theorem batchArgs_bytes : batchArgs = batchArgsOps := by decide +kernel

theorem batchCall_bytes : batchCall = [linkedCall riscvBatchDelta 148] := by decide +kernel

def rewindOps : List Op :=
  [scalar (.addi 23 0 0#64) 2]

theorem rewind_bytes : rewind = rewindOps := by decide +kernel

def probeStartOps : List Op :=
  [scalar (.slli 24 23 5#6) 4,
   .core (.core (.core (.core (.lui 5 262144#64)))),
   scalar (.add 25 20 5) 4,
   scalar (.add 25 25 24) 2,
   scalar (.add 29 0 25) 2,
   scalar (.addi 7 0 4#64) 2,
   scalar (.addi 5 0 0#64) 2]

theorem probeStart_bytes : probeStart = probeStartOps := by decide +kernel

def probeWordOps : List Op :=
  [scalar (.load (Crypto.RISCV64.Width.double) 6 29 0#64) 4,
   scalar (.or 5 5 6) 4,
   scalar (.addi 29 29 8#64) 2,
   scalar (.addi 7 7 (-1#64)) 2,
   scalar (.branch (Crypto.RISCV64.Branch.ne) 7 0 (-12#64)) 4]

theorem probeWord_bytes : probeWord = probeWordOps := by decide +kernel

def probeOps : List Op :=
  [scalar (.branch (Crypto.RISCV64.Branch.ne) 5 0 42#64) 4]

theorem probe_bytes : probe = probeOps := by decide +kernel

def hitArgsOps : List Op :=
  [.core (.core (.core (.core (.lui 5 524288#64)))),
   scalar (.add 14 20 5) 4,
   scalar (.add 14 14 24) 2,
   scalar (.add 10 20 24) 4,
   scalar (.add 11 0 18) 2,
   scalar (.add 12 0 22) 2,
   .core (.core (.core (.core (.lui 5 655360#64)))),
   scalar (.add 13 20 5) 4,
   .core (.core (.core (.core (.lui 15 393216#64)))),
   scalar (.store (Crypto.RISCV64.Width.double) 15 13 0#64) 2]

theorem hitArgs_bytes : hitArgs = hitArgsOps := by decide +kernel

theorem hitCall_bytes : hitCall = [linkedCall riscvQuotientDelta 226] := by decide +kernel

def skipOps : List Op :=
  [scalar (.jump 36#64) 2]

theorem skip_bytes : skip = skipOps := by decide +kernel

def scaleArgsOps : List Op :=
  [.core (.core (.core (.core (.lui 5 524288#64)))),
   scalar (.add 12 20 5) 4,
   scalar (.add 12 12 24) 2,
   .core (.core (.core (.core (.lui 5 131072#64)))),
   scalar (.add 10 20 5) 4,
   scalar (.add 10 10 24) 2,
   .core (.core (.core (.core (.lui 5 393216#64)))),
   scalar (.add 11 20 5) 4,
   scalar (.add 11 11 24) 2]

theorem scaleArgs_bytes : scaleArgs = scaleArgsOps := by decide +kernel

theorem scaleCall_bytes : scaleCall = [linkedCall riscvMulDelta 262] := by decide +kernel

def advanceOps : List Op :=
  [scalar (.addi 23 23 1#64) 2,
   scalar (.addi 5 0 4096#64) 2,
   scalar (.branch (Crypto.RISCV64.Branch.ltu) 23 5 (-116#64)) 4]

theorem advance_bytes : advance = advanceOps := by decide +kernel

def linearArgsOps : List Op :=
  [scalar (.add 10 0 21) 2,
   scalar (.add 11 0 9) 2,
   .core (.core (.core (.core (.lui 5 524288#64)))),
   scalar (.add 12 20 5) 4,
   scalar (.addi 13 0 4096#64) 2,
   .core (.core (.core (.core (.lui 5 655360#64)))),
   scalar (.add 14 20 5) 4,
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

theorem linearCall_bytes : linearCall = [linkedCall riscvLincombDelta 326] := by decide +kernel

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

end Crypto.Kzg.ProofImpl.RISCV64
