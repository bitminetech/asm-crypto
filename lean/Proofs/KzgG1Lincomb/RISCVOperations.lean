import Proofs.KzgG1Lincomb.RISCVFragments
import Proofs.BlsG1Mul.RISCVStandardCall

namespace Crypto.Kzg.G1Lincomb.RISCV64
open Crypto.Kzg.G1Lincomb.Image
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
   scalar (.add 9 0 14) 2,
   scalar (.add 18 0 10) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 19 12 0#64) 4,
   scalar (.addi 20 13 8#64) 4,
   scalar (.slli 5 19 5#6) 4,
   scalar (.add 21 20 5) 4,
   scalar (.addi 6 0 36864#64) 2,
   scalar (.addi 6 6 296#64) 4,
   scalar (.add 6 6 5) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 7 13 0#64) 4,
   scalar (.addi 10 0 1#64) 2,
   scalar (.branch (Crypto.RISCV64.Branch.ltu) 7 6 444#64) 4]

theorem setup_bytes : setup = setupOps := by decide +kernel

def initStartOps : List Op :=
  [scalar (.add 25 0 11) 2,
   scalar (.auipc 28 4096#64) 4,
   scalar (.addi 28 28 1604#64) 4,
   scalar (.addi 5 0 0#64) 2]

theorem initStart_bytes : initStart = initStartOps := by decide +kernel

def initWordOps : List Op :=
  [scalar (.add 6 28 5) 4,
   scalar (.load (Crypto.RISCV64.Width.double) 7 6 0#64) 4,
   scalar (.add 6 9 5) 4,
   scalar (.store (Crypto.RISCV64.Width.double) 7 6 0#64) 4,
   scalar (.addi 5 5 8#64) 2,
   scalar (.addi 6 0 144#64) 4,
   scalar (.branch (Crypto.RISCV64.Branch.ltu) 5 6 (-22#64)) 4]

theorem initWord_bytes : initWord = initWordOps := by decide +kernel

def initGuardOps : List Op :=
  [scalar (.branch (Crypto.RISCV64.Branch.eq) 19 0 400#64) 4]

theorem initGuard_bytes : initGuard = initGuardOps := by decide +kernel

def convertStartOps : List Op :=
  [scalar (.addi 22 0 0#64) 2]

theorem convertStart_bytes : convertStart = convertStartOps := by decide +kernel

def convertArgsOps : List Op :=
  [scalar (.slli 5 22 5#6) 4,
   scalar (.add 10 25 5) 4,
   scalar (.add 11 20 5) 4]

theorem convertArgs_bytes : convertArgs = convertArgsOps := by decide +kernel

theorem canonicalCall_bytes : canonicalCall = [linkedCall riscvCanonicalDelta 122] := by decide +kernel

def convertNextOps : List Op :=
  [scalar (.addi 22 22 1#64) 2,
   scalar (.branch (Crypto.RISCV64.Branch.ltu) 22 19 (-18#64)) 4]

theorem convertNext_bytes : convertNext = convertNextOps := by decide +kernel

def scanStartOps : List Op :=
  [scalar (.addi 25 0 36864#64) 2,
   scalar (.add 25 25 21) 2,
   scalar (.addi 23 0 32#64) 4]

theorem scanStart_bytes : scanStart = scanStartOps := by decide +kernel

def scanWindowOps : List Op :=
  [scalar (.addi 23 23 (-1#64)) 2,
   scalar (.addi 22 0 0#64) 2]

theorem scanWindow_bytes : scanWindow = scanWindowOps := by decide +kernel

def scanDigitOps : List Op :=
  [scalar (.slli 5 22 5#6) 4,
   scalar (.add 5 5 20) 2,
   scalar (.add 5 5 23) 2,
   scalar (.load (Crypto.RISCV64.Width.byte) 6 5 0#64) 4,
   scalar (.branch (Crypto.RISCV64.Branch.ne) 6 0 16#64) 4]

theorem scanDigit_bytes : scanDigit = scanDigitOps := by decide +kernel

def scanNextOps : List Op :=
  [scalar (.addi 22 22 1#64) 2,
   scalar (.branch (Crypto.RISCV64.Branch.ltu) 22 19 (-18#64)) 4]

theorem scanNext_bytes : scanNext = scanNextOps := by decide +kernel

def scanMoreOps : List Op :=
  [scalar (.branch (Crypto.RISCV64.Branch.ne) 23 0 (-26#64)) 4]

theorem scanMore_bytes : scanMore = scanMoreOps := by decide +kernel

def scanEndOps : List Op :=
  [scalar (.jump 334#64) 2]

theorem scanEnd_bytes : scanEnd = scanEndOps := by decide +kernel

def clearStartOps : List Op :=
  [scalar (.addi 22 0 1#64) 2,
   scalar (.auipc 28 4096#64) 4,
   scalar (.addi 28 28 1498#64) 4]

theorem clearStart_bytes : clearStart = clearStartOps := by decide +kernel

def clearArgsOps : List Op :=
  [scalar (.addi 29 0 144#64) 4,
   .core (.core (.mul false 29 22 29)),
   scalar (.add 29 29 21) 2,
   scalar (.addi 5 0 0#64) 2]

theorem clearArgs_bytes : clearArgs = clearArgsOps := by decide +kernel

def clearWordOps : List Op :=
  [scalar (.add 6 28 5) 4,
   scalar (.load (Crypto.RISCV64.Width.double) 7 6 0#64) 4,
   scalar (.add 6 29 5) 4,
   scalar (.store (Crypto.RISCV64.Width.double) 7 6 0#64) 4,
   scalar (.addi 5 5 8#64) 2,
   scalar (.addi 6 0 144#64) 4,
   scalar (.branch (Crypto.RISCV64.Branch.ltu) 5 6 (-22#64)) 4]

theorem clearWord_bytes : clearWord = clearWordOps := by decide +kernel

def clearNextOps : List Op :=
  [scalar (.addi 22 22 1#64) 2,
   scalar (.addi 5 0 258#64) 4,
   scalar (.branch (Crypto.RISCV64.Branch.ltu) 22 5 (-44#64)) 4]

theorem clearNext_bytes : clearNext = clearNextOps := by decide +kernel

def bucketStartOps : List Op :=
  [scalar (.addi 22 0 0#64) 2]

theorem bucketStart_bytes : bucketStart = bucketStartOps := by decide +kernel

def bucketDigitOps : List Op :=
  [scalar (.slli 5 22 5#6) 4,
   scalar (.add 5 5 20) 2,
   scalar (.add 5 5 23) 2,
   scalar (.load (Crypto.RISCV64.Width.byte) 6 5 0#64) 4,
   scalar (.branch (Crypto.RISCV64.Branch.eq) 6 0 56#64) 4]

theorem bucketDigit_bytes : bucketDigit = bucketDigitOps := by decide +kernel

def bucketArgsOps : List Op :=
  [scalar (.addi 5 0 144#64) 4,
   .core (.core (.mul false 10 6 5)),
   scalar (.add 10 10 21) 2,
   .core (.core (.mul false 11 22 5)),
   scalar (.add 11 11 18) 2,
   scalar (.add 24 0 10) 2,
   scalar (.add 12 0 21) 2]

theorem bucketArgs_bytes : bucketArgs = bucketArgsOps := by decide +kernel

theorem bucketCall_bytes : bucketCall = [linkedCall riscvAddDelta 268] := by decide +kernel

def bucketCopyOps : List Op :=
  [scalar (.addi 5 0 0#64) 2]

theorem bucketCopy_bytes : bucketCopy = bucketCopyOps := by decide +kernel

def bucketWordOps : List Op :=
  [scalar (.add 6 21 5) 4,
   scalar (.load (Crypto.RISCV64.Width.double) 7 6 0#64) 4,
   scalar (.add 6 24 5) 4,
   scalar (.store (Crypto.RISCV64.Width.double) 7 6 0#64) 4,
   scalar (.addi 5 5 8#64) 2,
   scalar (.addi 6 0 144#64) 4,
   scalar (.branch (Crypto.RISCV64.Branch.ltu) 5 6 (-22#64)) 4]

theorem bucketWord_bytes : bucketWord = bucketWordOps := by decide +kernel

def bucketNextOps : List Op :=
  [scalar (.addi 22 22 1#64) 2,
   scalar (.branch (Crypto.RISCV64.Branch.ltu) 22 19 (-70#64)) 4]

theorem bucketNext_bytes : bucketNext = bucketNextOps := by decide +kernel

def runningStartOps : List Op :=
  [scalar (.addi 22 0 255#64) 4]

theorem runningStart_bytes : runningStart = runningStartOps := by decide +kernel

def runningArgsOps : List Op :=
  [scalar (.addi 5 0 144#64) 4,
   scalar (.add 10 0 25) 2,
   .core (.core (.mul false 11 22 5)),
   scalar (.add 11 11 21) 2,
   scalar (.add 24 0 10) 2,
   scalar (.add 12 0 21) 2]

theorem runningArgs_bytes : runningArgs = runningArgsOps := by decide +kernel

theorem runningCall_bytes : runningCall = [linkedCall riscvAddDelta 326] := by decide +kernel

def runningCopyOps : List Op :=
  [scalar (.addi 5 0 0#64) 2]

theorem runningCopy_bytes : runningCopy = runningCopyOps := by decide +kernel

def runningWordOps : List Op :=
  [scalar (.add 6 21 5) 4,
   scalar (.load (Crypto.RISCV64.Width.double) 7 6 0#64) 4,
   scalar (.add 6 24 5) 4,
   scalar (.store (Crypto.RISCV64.Width.double) 7 6 0#64) 4,
   scalar (.addi 5 5 8#64) 2,
   scalar (.addi 6 0 144#64) 4,
   scalar (.branch (Crypto.RISCV64.Branch.ltu) 5 6 (-22#64)) 4]

theorem runningWord_bytes : runningWord = runningWordOps := by decide +kernel

def partialArgsOps : List Op :=
  [scalar (.addi 10 25 144#64) 4,
   scalar (.add 11 0 25) 2,
   scalar (.add 24 0 10) 2,
   scalar (.add 12 0 21) 2]

theorem partialArgs_bytes : partialArgs = partialArgsOps := by decide +kernel

theorem partialCall_bytes : partialCall = [linkedCall riscvAddDelta 368] := by decide +kernel

def partialCopyOps : List Op :=
  [scalar (.addi 5 0 0#64) 2]

theorem partialCopy_bytes : partialCopy = partialCopyOps := by decide +kernel

def partialWordOps : List Op :=
  [scalar (.add 6 21 5) 4,
   scalar (.load (Crypto.RISCV64.Width.double) 7 6 0#64) 4,
   scalar (.add 6 24 5) 4,
   scalar (.store (Crypto.RISCV64.Width.double) 7 6 0#64) 4,
   scalar (.addi 5 5 8#64) 2,
   scalar (.addi 6 0 144#64) 4,
   scalar (.branch (Crypto.RISCV64.Branch.ltu) 5 6 (-22#64)) 4]

theorem partialWord_bytes : partialWord = partialWordOps := by decide +kernel

def runningNextOps : List Op :=
  [scalar (.addi 22 22 (-1#64)) 2,
   scalar (.branch (Crypto.RISCV64.Branch.ne) 22 0 (-92#64)) 4]

theorem runningNext_bytes : runningNext = runningNextOps := by decide +kernel

def totalArgsOps : List Op :=
  [scalar (.add 10 0 9) 2,
   scalar (.addi 11 25 144#64) 4,
   scalar (.add 24 0 10) 2,
   scalar (.add 12 0 21) 2]

theorem totalArgs_bytes : totalArgs = totalArgsOps := by decide +kernel

theorem totalCall_bytes : totalCall = [linkedCall riscvAddDelta 416] := by decide +kernel

def totalCopyOps : List Op :=
  [scalar (.addi 5 0 0#64) 2]

theorem totalCopy_bytes : totalCopy = totalCopyOps := by decide +kernel

def totalWordOps : List Op :=
  [scalar (.add 6 21 5) 4,
   scalar (.load (Crypto.RISCV64.Width.double) 7 6 0#64) 4,
   scalar (.add 6 24 5) 4,
   scalar (.store (Crypto.RISCV64.Width.double) 7 6 0#64) 4,
   scalar (.addi 5 5 8#64) 2,
   scalar (.addi 6 0 144#64) 4,
   scalar (.branch (Crypto.RISCV64.Branch.ltu) 5 6 (-22#64)) 4]

theorem totalWord_bytes : totalWord = totalWordOps := by decide +kernel

def totalGuardOps : List Op :=
  [scalar (.branch (Crypto.RISCV64.Branch.eq) 23 0 56#64) 4]

theorem totalGuard_bytes : totalGuard = totalGuardOps := by decide +kernel

def twiceStartOps : List Op :=
  [scalar (.addi 23 23 (-1#64)) 2,
   scalar (.addi 22 0 8#64) 2]

theorem twiceStart_bytes : twiceStart = twiceStartOps := by decide +kernel

def twiceArgsOps : List Op :=
  [scalar (.add 10 0 9) 2,
   scalar (.add 11 0 9) 2,
   scalar (.add 24 0 10) 2,
   scalar (.add 12 0 21) 2]

theorem twiceArgs_bytes : twiceArgs = twiceArgsOps := by decide +kernel

theorem twiceCall_bytes : twiceCall = [linkedCall riscvAddDelta 464] := by decide +kernel

def twiceCopyOps : List Op :=
  [scalar (.addi 5 0 0#64) 2]

theorem twiceCopy_bytes : twiceCopy = twiceCopyOps := by decide +kernel

def twiceWordOps : List Op :=
  [scalar (.add 6 21 5) 4,
   scalar (.load (Crypto.RISCV64.Width.double) 7 6 0#64) 4,
   scalar (.add 6 24 5) 4,
   scalar (.store (Crypto.RISCV64.Width.double) 7 6 0#64) 4,
   scalar (.addi 5 5 8#64) 2,
   scalar (.addi 6 0 144#64) 4,
   scalar (.branch (Crypto.RISCV64.Branch.ltu) 5 6 (-22#64)) 4]

theorem twiceWord_bytes : twiceWord = twiceWordOps := by decide +kernel

def twiceNextOps : List Op :=
  [scalar (.addi 22 22 (-1#64)) 2,
   scalar (.branch (Crypto.RISCV64.Branch.ne) 22 0 (-42#64)) 4]

theorem twiceNext_bytes : twiceNext = twiceNextOps := by decide +kernel

def restartOps : List Op :=
  [scalar (.jump (-330#64)) 2]

theorem restart_bytes : restart = restartOps := by decide +kernel

def successOps : List Op :=
  [scalar (.addi 10 0 0#64) 2]

theorem success_bytes : success = successOps := by decide +kernel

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

end Crypto.Kzg.G1Lincomb.RISCV64
