import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Code
import Proofs.BlsG1Mul.X86StandardChildCalls

namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (callAt)

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

def enter := span 0 22
def enterOps : List Instr :=
  [⟨.push .q (.reg .rbx), 1⟩,
   ⟨.push .q (.reg .rbp), 1⟩,
   ⟨.push .q (.reg .r12), 2⟩,
   ⟨.push .q (.reg .r13), 2⟩,
   ⟨.push .q (.reg .r14), 2⟩,
   ⟨.push .q (.reg .r15), 2⟩,
   ⟨.bin .sub .q (.reg .rsp) (.imm 24#64), 4⟩,
   ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩,
   ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩,
   ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩,
   ⟨.mov .q (.reg .r13) (.reg .rcx), 3⟩,
   ⟨.mov .q (.reg .r14) (.reg .r8), 3⟩,
   ⟨.mov .q (.reg .r15) (.reg .r9), 3⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rbx 16#64)), 4⟩,
   ⟨.mov .q (.mem (fromReg .rsp 0#64)) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rcx) (.mem (fromReg .rbp 16#64)), 4⟩,
   ⟨.mov .q (.mem (fromReg .rsp 8#64)) (.reg .rcx), 5⟩,
   ⟨.bin .add .q (.reg .rax) (.reg .rcx), 3⟩,
   ⟨.bin .add .q (.reg .rax) (.imm 256#64), 6⟩,
   ⟨.mov .q (.reg .rcx) (.mem (fromReg .r15 0#64)), 3⟩,
   ⟨.shift .shr .q (.reg .rcx) (.imm8 13#8), 4⟩,
   ⟨.bin .cmp .q (.reg .rcx) (.reg .rax), 3⟩]

theorem enter_bytes : enter = enterOps := by decide +kernel

def capacity := span 22 1
def capacityOps : List Instr :=
  [⟨.jcc .b 431#64, 6⟩]

theorem capacity_bytes : capacity = capacityOps := by decide +kernel

def sizeA := span 23 3
def sizeAOps : List Instr :=
  [⟨.bin .add .q (.reg .r15) (.imm 8#64), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 8#64)), 5⟩,
   ⟨.bin .cmp .q (.mem (fromReg .r12 16#64)) (.reg .rax), 5⟩]

theorem sizeA_bytes : sizeA = sizeAOps := by decide +kernel

def matchA := span 26 1
def matchAOps : List Instr :=
  [⟨.jcc .ne 431#64, 6⟩]

theorem matchA_bytes : matchA = matchAOps := by decide +kernel

def sizeB := span 27 1
def sizeBOps : List Instr :=
  [⟨.bin .cmp .q (.mem (fromReg .r13 16#64)) (.reg .rax), 4⟩]

theorem sizeB_bytes : sizeB = sizeBOps := by decide +kernel

def matchB := span 28 1
def matchBOps : List Instr :=
  [⟨.jcc .ne 421#64, 6⟩]

theorem matchB_bytes : matchB = matchBOps := by decide +kernel

def sizeC := span 29 1
def sizeCOps : List Instr :=
  [⟨.bin .cmp .q (.mem (fromReg .r14 16#64)) (.reg .rax), 4⟩]

theorem sizeC_bytes : sizeC = sizeCOps := by decide +kernel

def matchC := span 30 1
def matchCOps : List Instr :=
  [⟨.jcc .ne 411#64, 6⟩]

theorem matchC_bytes : matchC = matchCOps := by decide +kernel

def request := span 31 21
def requestOps : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (fromReg .rbx 8#64)), 4⟩,
   ⟨.bin .add .q (.reg .rbx) (.reg .rax), 3⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rbp 8#64)), 4⟩,
   ⟨.bin .add .q (.reg .rbp) (.reg .rax), 3⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .r12 8#64)), 5⟩,
   ⟨.bin .add .q (.reg .r12) (.reg .rax), 3⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .r13 8#64)), 4⟩,
   ⟨.bin .add .q (.reg .r13) (.reg .rax), 3⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .r14 8#64)), 4⟩,
   ⟨.bin .add .q (.reg .r14) (.reg .rax), 3⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 0#64)), 4⟩,
   ⟨.mov .q (.mem (fromReg .r15 0#64)) (.reg .rax), 3⟩,
   ⟨.lea .q .rax (fromReg .r15 2288#64), 7⟩,
   ⟨.mov .q (.mem (fromReg .r15 8#64)) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 8#64)), 5⟩,
   ⟨.mov .q (.mem (fromReg .r15 16#64)) (.reg .rax), 4⟩,
   ⟨.mov .q (.mem (fromReg .r15 24#64)) (.reg .rbp), 4⟩,
   ⟨.mov .q (.mem (fromReg .r15 32#64)) (.reg .r12), 4⟩,
   ⟨.mov .q (.mem (fromReg .r15 40#64)) (.reg .r13), 4⟩,
   ⟨.mov .q (.mem (fromReg .r15 48#64)) (.reg .r14), 4⟩,
   ⟨.mov .q (.mem (fromReg .rsp 16#64)) (.imm 0#64), 9⟩]

theorem request_bytes : request = requestOps := by decide +kernel

def commitTest := span 52 2
def commitTestOps : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 16#64)), 5⟩,
   ⟨.bin .cmp .q (.reg .rax) (.mem (fromReg .rsp 0#64)), 4⟩]

theorem commitTest_bytes : commitTest = commitTestOps := by decide +kernel

def commitExit := span 54 1
def commitExitOps : List Instr :=
  [⟨.jcc .ae 41#64, 2⟩]

theorem commitExit_bytes : commitExit = commitExitOps := by decide +kernel

def commitArgs := span 55 4
def commitArgsOps : List Instr :=
  [⟨.imulr .q .rdi (.reg .rax) (some 48#64), 4⟩,
   ⟨.bin .add .q (.reg .rdi) (.reg .rbx), 3⟩,
   ⟨.mov .q (.mem { base := some .r15, index := some .rax, scale := .s8, disp := 2288#64, ripRel := false, seg := none, lock := false, ripWf := by decide }) (.reg .rdi), 8⟩,
   ⟨.lea .q .rsi (fromReg .r15 96#64), 4⟩]

theorem commitArgs_bytes : commitArgs = commitArgsOps := by decide +kernel

def validateCall := span 59 1
theorem validateCall_bytes : validateCall = [callAt x86ValidateCall x86ValidateDelta] := by decide +kernel

def commitBad := span 60 2
def commitBadOps : List Instr :=
  [⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩,
   ⟨.jcc .ne 299#64, 6⟩]

theorem commitBad_bytes : commitBad = commitBadOps := by decide +kernel

def commitNext := span 62 1
def commitNextOps : List Instr :=
  [⟨.bin .add .q (.mem (fromReg .rsp 16#64)) (.imm 1#64), 6⟩]

theorem commitNext_bytes : commitNext = commitNextOps := by decide +kernel

def commitBack := span 63 1
def commitBackOps : List Instr :=
  [⟨.jmp (.rel (-52#64)), 2⟩]

theorem commitBack_bytes : commitBack = commitBackOps := by decide +kernel

def startIndex := span 64 1
def startIndexOps : List Instr :=
  [⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩]

theorem startIndex_bytes : startIndex = startIndexOps := by decide +kernel

def indexTest := span 65 1
def indexTestOps : List Instr :=
  [⟨.bin .cmp .q (.reg .rax) (.mem (fromReg .rsp 8#64)), 5⟩]

theorem indexTest_bytes : indexTest = indexTestOps := by decide +kernel

def indexExit := span 66 1
def indexExitOps : List Instr :=
  [⟨.jcc .ae 21#64, 2⟩]

theorem indexExit_bytes : indexExit = indexExitOps := by decide +kernel

def readIndex := span 67 2
def readIndexOps : List Instr :=
  [⟨.mov .q (.reg .rcx) (.mem { base := some .rbp, index := some .rax, scale := .s8, disp := 0#64, ripRel := false, seg := none, lock := false, ripWf := by decide }), 5⟩,
   ⟨.bin .cmp .q (.reg .rcx) (.mem (fromReg .rsp 0#64)), 4⟩]

theorem readIndex_bytes : readIndex = readIndexOps := by decide +kernel

def indexBad := span 69 1
def indexBadOps : List Instr :=
  [⟨.jcc .ae 287#64, 6⟩]

theorem indexBad_bytes : indexBad = indexBadOps := by decide +kernel

def indexNext := span 70 1
def indexNextOps : List Instr :=
  [⟨.bin .add .q (.reg .rax) (.imm 1#64), 4⟩]

theorem indexNext_bytes : indexNext = indexNextOps := by decide +kernel

def indexBack := span 71 1
def indexBackOps : List Instr :=
  [⟨.jmp (.rel (-28#64)), 2⟩]

theorem indexBack_bytes : indexBack = indexBackOps := by decide +kernel

def indicesArgs := span 72 2
def indicesArgsOps : List Instr :=
  [⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩,
   ⟨.lea .q .rsi (fromReg .rsp 8#64), 5⟩]

theorem indicesArgs_bytes : indicesArgs = indicesArgsOps := by decide +kernel

def indicesCall := span 74 1
theorem indicesCall_bytes : indicesCall = [callAt x86IndicesCall x86IndicesDelta] := by decide +kernel

def indicesBad := span 75 2
def indicesBadOps : List Instr :=
  [⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩,
   ⟨.jcc .ne 184#64, 6⟩]

theorem indicesBad_bytes : indicesBad = indicesBadOps := by decide +kernel

def startProof := span 77 1
def startProofOps : List Instr :=
  [⟨.mov .q (.mem (fromReg .rsp 16#64)) (.imm 0#64), 9⟩]

theorem startProof_bytes : startProof = startProofOps := by decide +kernel

def proofTest := span 78 2
def proofTestOps : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 16#64)), 5⟩,
   ⟨.bin .cmp .q (.reg .rax) (.mem (fromReg .rsp 8#64)), 5⟩]

theorem proofTest_bytes : proofTest = proofTestOps := by decide +kernel

def proofExit := span 80 1
def proofExitOps : List Instr :=
  [⟨.jcc .ae 33#64, 2⟩]

theorem proofExit_bytes : proofExit = proofExitOps := by decide +kernel

def proofArgs := span 81 3
def proofArgsOps : List Instr :=
  [⟨.imulr .q .rdi (.reg .rax) (some 48#64), 4⟩,
   ⟨.bin .add .q (.reg .rdi) (.reg .r14), 3⟩,
   ⟨.lea .q .rsi (fromReg .r15 96#64), 4⟩]

theorem proofArgs_bytes : proofArgs = proofArgsOps := by decide +kernel

def proofCall := span 84 1
theorem proofCall_bytes : proofCall = [callAt x86ProofCall x86ValidateDelta] := by decide +kernel

def proofBad := span 85 2
def proofBadOps : List Instr :=
  [⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩,
   ⟨.jcc .ne 233#64, 6⟩]

theorem proofBad_bytes : proofBad = proofBadOps := by decide +kernel

def proofNext := span 87 1
def proofNextOps : List Instr :=
  [⟨.bin .add .q (.mem (fromReg .rsp 16#64)) (.imm 1#64), 6⟩]

theorem proofNext_bytes : proofNext = proofNextOps := by decide +kernel

def proofBack := span 88 1
def proofBackOps : List Instr :=
  [⟨.jmp (.rel (-45#64)), 2⟩]

theorem proofBack_bytes : proofBack = proofBackOps := by decide +kernel

def startCell := span 89 1
def startCellOps : List Instr :=
  [⟨.mov .q (.mem (fromReg .rsp 16#64)) (.imm 0#64), 9⟩]

theorem startCell_bytes : startCell = startCellOps := by decide +kernel

def cellTest := span 90 2
def cellTestOps : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 16#64)), 5⟩,
   ⟨.bin .cmp .q (.reg .rax) (.mem (fromReg .rsp 8#64)), 5⟩]

theorem cellTest_bytes : cellTest = cellTestOps := by decide +kernel

def cellExit := span 92 1
def cellExitOps : List Instr :=
  [⟨.jcc .ae 42#64, 2⟩]

theorem cellExit_bytes : cellExit = cellExitOps := by decide +kernel

def parseArgs := span 93 5
def parseArgsOps : List Instr :=
  [⟨.lea .q .rdx (fromReg .r15 240#64), 7⟩,
   ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩,
   ⟨.shift .shl .q (.reg .rdi) (.imm8 11#8), 4⟩,
   ⟨.bin .add .q (.reg .rdi) (.reg .r13), 3⟩,
   ⟨.lea .q .rsi { base := none, index := none, scale := .s1, disp := 4091#64, ripRel := true, seg := none, lock := false, ripWf := by decide }, 7⟩]

theorem parseArgs_bytes : parseArgs = parseArgsOps := by decide +kernel

def parseCall := span 98 1
theorem parseCall_bytes : parseCall = [callAt x86ParseCall x86ParseDelta] := by decide +kernel

def cellBad := span 99 2
def cellBadOps : List Instr :=
  [⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩,
   ⟨.jcc .ne 75#64, 2⟩]

theorem cellBad_bytes : cellBad = cellBadOps := by decide +kernel

def cellNext := span 101 1
def cellNextOps : List Instr :=
  [⟨.bin .add .q (.mem (fromReg .rsp 16#64)) (.imm 1#64), 6⟩]

theorem cellNext_bytes : cellNext = cellNextOps := by decide +kernel

def cellBack := span 102 1
def cellBackOps : List Instr :=
  [⟨.jmp (.rel (-54#64)), 2⟩]

theorem cellBack_bytes : cellBack = cellBackOps := by decide +kernel

def hashArgs := span 103 8
def hashArgsOps : List Instr :=
  [⟨.lea .q .rdi (fromReg .r15 0#64), 3⟩,
   ⟨.mov .q (.reg .rsi) (.mem (fromReg .rsp 0#64)), 4⟩,
   ⟨.imulr .q .rcx (.reg .rax) (some 2112#64), 7⟩,
   ⟨.imulr .q .rax (.reg .rsi) (some 48#64), 4⟩,
   ⟨.lea .q .rsi { base := some .r15, index := some .rsi, scale := .s8, disp := 2288#64, ripRel := false, seg := none, lock := false, ripWf := by decide }, 8⟩,
   ⟨.lea .q .rdx (fromReg .r15 64#64), 4⟩,
   ⟨.lea .q .rax { base := some .rax, index := some .rcx, scale := .s1, disp := 112#64, ripRel := false, seg := none, lock := false, ripWf := by decide }, 5⟩,
   ⟨.mov .q (.mem (fromReg .rsi 0#64)) (.reg .rax), 3⟩]

theorem hashArgs_bytes : hashArgs = hashArgsOps := by decide +kernel

def hashCall := span 111 1
theorem hashCall_bytes : hashCall = [callAt x86HashCall x86HashDelta] := by decide +kernel

def hashBad := span 112 2
def hashBadOps : List Instr :=
  [⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩,
   ⟨.jcc .ne 19#64, 2⟩]

theorem hashBad_bytes : hashBad = hashBadOps := by decide +kernel

def encodeArgs := span 114 2
def encodeArgsOps : List Instr :=
  [⟨.mov .q (.reg .rsi) (.mem (fromReg .rsp 80#64)), 5⟩,
   ⟨.lea .q .rdi (fromReg .r15 64#64), 4⟩]

theorem encodeArgs_bytes : encodeArgs = encodeArgsOps := by decide +kernel

def encodeCall := span 116 1
theorem encodeCall_bytes : encodeCall = [callAt x86EncodeCall x86EncodeDelta] := by decide +kernel

def success := span 117 1
def successOps : List Instr :=
  [⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩]

theorem success_bytes : success = successOps := by decide +kernel

def finish := span 118 8
def finishOps : List Instr :=
  [⟨.bin .add .q (.reg .rsp) (.imm 24#64), 4⟩,
   ⟨.pop .q (.reg .r15), 2⟩,
   ⟨.pop .q (.reg .r14), 2⟩,
   ⟨.pop .q (.reg .r13), 2⟩,
   ⟨.pop .q (.reg .r12), 2⟩,
   ⟨.pop .q (.reg .rbp), 1⟩,
   ⟨.pop .q (.reg .rbx), 1⟩,
   ⟨.ret, 1⟩]

theorem finish_bytes : finish = finishOps := by decide +kernel

def shortSpace := span 126 9
def shortSpaceOps : List Instr :=
  [⟨.mov .d (.reg .rax) (.imm 1#64), 5⟩,
   ⟨.bin .add .q (.reg .rsp) (.imm 24#64), 4⟩,
   ⟨.pop .q (.reg .r15), 2⟩,
   ⟨.pop .q (.reg .r14), 2⟩,
   ⟨.pop .q (.reg .r13), 2⟩,
   ⟨.pop .q (.reg .r12), 2⟩,
   ⟨.pop .q (.reg .rbp), 1⟩,
   ⟨.pop .q (.reg .rbx), 1⟩,
   ⟨.ret, 1⟩]

theorem shortSpace_bytes : shortSpace = shortSpaceOps := by decide +kernel

def mismatch := span 135 9
def mismatchOps : List Instr :=
  [⟨.mov .d (.reg .rax) (.imm 15#64), 5⟩,
   ⟨.bin .add .q (.reg .rsp) (.imm 24#64), 4⟩,
   ⟨.pop .q (.reg .r15), 2⟩,
   ⟨.pop .q (.reg .r14), 2⟩,
   ⟨.pop .q (.reg .r13), 2⟩,
   ⟨.pop .q (.reg .r12), 2⟩,
   ⟨.pop .q (.reg .rbp), 1⟩,
   ⟨.pop .q (.reg .rbx), 1⟩,
   ⟨.ret, 1⟩]

theorem mismatch_bytes : mismatch = mismatchOps := by decide +kernel

def badCommit := span 144 9
def badCommitOps : List Instr :=
  [⟨.mov .d (.reg .rax) (.imm 13#64), 5⟩,
   ⟨.bin .add .q (.reg .rsp) (.imm 24#64), 4⟩,
   ⟨.pop .q (.reg .r15), 2⟩,
   ⟨.pop .q (.reg .r14), 2⟩,
   ⟨.pop .q (.reg .r13), 2⟩,
   ⟨.pop .q (.reg .r12), 2⟩,
   ⟨.pop .q (.reg .rbp), 1⟩,
   ⟨.pop .q (.reg .rbx), 1⟩,
   ⟨.ret, 1⟩]

theorem badCommit_bytes : badCommit = badCommitOps := by decide +kernel

def badIndex := span 153 9
def badIndexOps : List Instr :=
  [⟨.mov .d (.reg .rax) (.imm 17#64), 5⟩,
   ⟨.bin .add .q (.reg .rsp) (.imm 24#64), 4⟩,
   ⟨.pop .q (.reg .r15), 2⟩,
   ⟨.pop .q (.reg .r14), 2⟩,
   ⟨.pop .q (.reg .r13), 2⟩,
   ⟨.pop .q (.reg .r12), 2⟩,
   ⟨.pop .q (.reg .rbp), 1⟩,
   ⟨.pop .q (.reg .rbx), 1⟩,
   ⟨.ret, 1⟩]

theorem badIndex_bytes : badIndex = badIndexOps := by decide +kernel

def badProof := span 162 9
def badProofOps : List Instr :=
  [⟨.mov .d (.reg .rax) (.imm 14#64), 5⟩,
   ⟨.bin .add .q (.reg .rsp) (.imm 24#64), 4⟩,
   ⟨.pop .q (.reg .r15), 2⟩,
   ⟨.pop .q (.reg .r14), 2⟩,
   ⟨.pop .q (.reg .r13), 2⟩,
   ⟨.pop .q (.reg .r12), 2⟩,
   ⟨.pop .q (.reg .rbp), 1⟩,
   ⟨.pop .q (.reg .rbx), 1⟩,
   ⟨.ret, 1⟩]

theorem badProof_bytes : badProof = badProofOps := by decide +kernel

theorem partition : span 0 171 =
    enter ++ capacity ++ sizeA ++ matchA ++ sizeB ++
    matchB ++ sizeC ++ matchC ++ request ++ commitTest ++
    commitExit ++ commitArgs ++ validateCall ++ commitBad ++ commitNext ++
    commitBack ++ startIndex ++ indexTest ++ indexExit ++ readIndex ++
    indexBad ++ indexNext ++ indexBack ++ indicesArgs ++ indicesCall ++
    indicesBad ++ startProof ++ proofTest ++ proofExit ++ proofArgs ++
    proofCall ++ proofBad ++ proofNext ++ proofBack ++ startCell ++
    cellTest ++ cellExit ++ parseArgs ++ parseCall ++ cellBad ++
    cellNext ++ cellBack ++ hashArgs ++ hashCall ++ hashBad ++
    encodeArgs ++ encodeCall ++ success ++ finish ++ shortSpace ++
    mismatch ++ badCommit ++ badIndex ++ badProof := by decide +kernel

end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
