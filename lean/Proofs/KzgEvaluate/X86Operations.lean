import Proofs.KzgEvaluate.X86Fragments

namespace Crypto.Kzg.Evaluate.X86_64
open Crypto.Kzg.Evaluate.Image
open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (callAt)

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

def setupOps : List Instr :=
  [⟨.push .q (.reg .rbx), 1⟩,
   ⟨.push .q (.reg .rbp), 1⟩,
   ⟨.push .q (.reg .r12), 2⟩,
   ⟨.push .q (.reg .r13), 2⟩,
   ⟨.push .q (.reg .r14), 2⟩,
   ⟨.push .q (.reg .r15), 2⟩,
   ⟨.bin .sub .q (.reg .rsp) (.imm 72#64), 4⟩,
   ⟨.mov .q (.reg .rbx) (.reg .rcx), 3⟩,
   ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩,
   ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩,
   ⟨.mov .q (.reg .r13) (.reg .rdx), 3⟩,
   ⟨.lea .q .r14 (fromReg .r13 131072#64), 7⟩,
   ⟨.lea .q .r15 (fromReg .r13 262144#64), 7⟩,
   ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩]

theorem setup_bytes : setup = setupOps := by decide +kernel

theorem domainCall_bytes (adx : Bool) : domainCall adx = [callAt 43 (domainDelta adx)] := by cases adx <;> decide +kernel

def startOps : List Instr :=
  [⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.mov .q (.mem (fromReg .rsp 32#64)) (.reg .rax), 5⟩]

theorem start_bytes : start = startOps := by decide +kernel

def compareOps : List Instr :=
  [⟨.mov .q (.reg .rsi) (.mem (fromReg .rsp 32#64)), 5⟩,
   ⟨.shift .shl .q (.reg .rsi) (.imm8 5#8), 4⟩,
   ⟨.bin .add .q (.reg .rsi) (.reg .r13), 3⟩,
   ⟨.lea .q .rcx (fromReg .rsi 0#64), 3⟩,
   ⟨.lea .q .rdx (fromReg .r12 0#64), 4⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.mov .q (.reg .r8) (.mem (fromReg .rcx 0#64)), 3⟩,
   ⟨.bin .xor .q (.reg .r8) (.mem (fromReg .rdx 0#64)), 3⟩,
   ⟨.bin .or .q (.reg .rax) (.reg .r8), 3⟩,
   ⟨.lea .q .rcx (fromReg .rcx 8#64), 4⟩,
   ⟨.lea .q .rdx (fromReg .rdx 8#64), 4⟩,
   ⟨.mov .q (.reg .r8) (.mem (fromReg .rcx 0#64)), 3⟩,
   ⟨.bin .xor .q (.reg .r8) (.mem (fromReg .rdx 0#64)), 3⟩,
   ⟨.bin .or .q (.reg .rax) (.reg .r8), 3⟩,
   ⟨.lea .q .rcx (fromReg .rcx 8#64), 4⟩,
   ⟨.lea .q .rdx (fromReg .rdx 8#64), 4⟩,
   ⟨.mov .q (.reg .r8) (.mem (fromReg .rcx 0#64)), 3⟩,
   ⟨.bin .xor .q (.reg .r8) (.mem (fromReg .rdx 0#64)), 3⟩,
   ⟨.bin .or .q (.reg .rax) (.reg .r8), 3⟩,
   ⟨.lea .q .rcx (fromReg .rcx 8#64), 4⟩,
   ⟨.lea .q .rdx (fromReg .rdx 8#64), 4⟩,
   ⟨.mov .q (.reg .r8) (.mem (fromReg .rcx 0#64)), 3⟩,
   ⟨.bin .xor .q (.reg .r8) (.mem (fromReg .rdx 0#64)), 3⟩,
   ⟨.bin .or .q (.reg .rax) (.reg .r8), 3⟩,
   ⟨.lea .q .rcx (fromReg .rcx 8#64), 4⟩,
   ⟨.lea .q .rdx (fromReg .rdx 8#64), 4⟩,
   ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩,
   ⟨.jcc .ne 79#64, 2⟩]

theorem compare_bytes : compare = compareOps := by decide +kernel

def hitCopyOps : List Instr :=
  [⟨.mov .q (.reg .rsi) (.mem (fromReg .rsp 32#64)), 5⟩,
   ⟨.shift .shl .q (.reg .rsi) (.imm8 5#8), 4⟩,
   ⟨.bin .add .q (.reg .rsi) (.reg .rbp), 3⟩,
   ⟨.lea .q .rcx (fromReg .rsi 0#64), 3⟩,
   ⟨.lea .q .rdx (fromReg .rbx 0#64), 3⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rcx 0#64)), 3⟩,
   ⟨.mov .q (.mem (fromReg .rdx 0#64)) (.reg .rax), 3⟩,
   ⟨.lea .q .rcx (fromReg .rcx 8#64), 4⟩,
   ⟨.lea .q .rdx (fromReg .rdx 8#64), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rcx 0#64)), 3⟩,
   ⟨.mov .q (.mem (fromReg .rdx 0#64)) (.reg .rax), 3⟩,
   ⟨.lea .q .rcx (fromReg .rcx 8#64), 4⟩,
   ⟨.lea .q .rdx (fromReg .rdx 8#64), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rcx 0#64)), 3⟩,
   ⟨.mov .q (.mem (fromReg .rdx 0#64)) (.reg .rax), 3⟩,
   ⟨.lea .q .rcx (fromReg .rcx 8#64), 4⟩,
   ⟨.lea .q .rdx (fromReg .rdx 8#64), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rcx 0#64)), 3⟩,
   ⟨.mov .q (.mem (fromReg .rdx 0#64)) (.reg .rax), 3⟩,
   ⟨.lea .q .rcx (fromReg .rcx 8#64), 4⟩,
   ⟨.lea .q .rdx (fromReg .rdx 8#64), 4⟩]

theorem hitCopy_bytes : hitCopy = hitCopyOps := by decide +kernel

def hitExitOps : List Instr :=
  [⟨.jmp (.rel 413#64), 5⟩]

theorem hitExit_bytes : hitExit = hitExitOps := by decide +kernel

def scanNextOps : List Instr :=
  [⟨.mov .q (.reg .rcx) (.mem (fromReg .rsp 32#64)), 5⟩,
   ⟨.bin .add .q (.reg .rcx) (.imm 1#64), 4⟩,
   ⟨.mov .q (.mem (fromReg .rsp 32#64)) (.reg .rcx), 5⟩,
   ⟨.bin .cmp .q (.reg .rcx) (.imm 4096#64), 7⟩,
   ⟨.jcc .b (-200#64), 6⟩]

theorem scanNext_bytes : scanNext = scanNextOps := by decide +kernel

def rewindOps : List Instr :=
  [⟨.mov .q (.mem (fromReg .rsp 32#64)) (.imm 0#64), 9⟩]

theorem rewind_bytes : rewind = rewindOps := by decide +kernel

def subArgsOps : List Instr :=
  [⟨.mov .q (.reg .rdx) (.mem (fromReg .rsp 32#64)), 5⟩,
   ⟨.shift .shl .q (.reg .rdx) (.imm8 5#8), 4⟩,
   ⟨.lea .q .rsi { base := some .r13, index := some .rdx, scale := .s1, disp := 0#64, ripRel := false, seg := none, lock := false, ripWf := by decide }, 5⟩,
   ⟨.bin .add .q (.reg .rdx) (.reg .r14), 3⟩,
   ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩]

theorem subArgs_bytes : subArgs = subArgsOps := by decide +kernel

theorem subCall_bytes (adx : Bool) : subCall adx = [callAt 284 (subDelta adx)] := by cases adx <;> decide +kernel

def nextOps : List Instr :=
  [⟨.mov .q (.reg .rcx) (.mem (fromReg .rsp 32#64)), 5⟩,
   ⟨.bin .add .q (.reg .rcx) (.imm 1#64), 4⟩,
   ⟨.mov .q (.mem (fromReg .rsp 32#64)) (.reg .rcx), 5⟩,
   ⟨.bin .cmp .q (.reg .rcx) (.imm 4096#64), 7⟩,
   ⟨.jcc .b (-48#64), 2⟩]

theorem next_bytes : next = nextOps := by decide +kernel

def batchArgsOps : List Instr :=
  [⟨.mov .q (.reg .rdx) (.reg .r15), 3⟩,
   ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩,
   ⟨.lea .q .rsi { base := none, index := none, scale := .s1, disp := 12219#64, ripRel := true, seg := none, lock := false, ripWf := by decide }, 7⟩]

theorem batchArgs_bytes (adx : Bool) : batchArgs adx = batchArgsOps := by cases adx <;> decide +kernel

theorem batchCall_bytes (adx : Bool) : batchCall adx = [callAt 325 (batchDelta adx)] := by cases adx <;> decide +kernel

def clearOps : List Instr :=
  [⟨.lea .q .rcx (fromReg .rbx 0#64), 3⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.mov .q (.mem (fromReg .rcx 0#64)) (.reg .rax), 3⟩,
   ⟨.lea .q .rcx (fromReg .rcx 8#64), 4⟩,
   ⟨.mov .q (.mem (fromReg .rcx 0#64)) (.reg .rax), 3⟩,
   ⟨.lea .q .rcx (fromReg .rcx 8#64), 4⟩,
   ⟨.mov .q (.mem (fromReg .rcx 0#64)) (.reg .rax), 3⟩,
   ⟨.lea .q .rcx (fromReg .rcx 8#64), 4⟩,
   ⟨.mov .q (.mem (fromReg .rcx 0#64)) (.reg .rax), 3⟩,
   ⟨.lea .q .rcx (fromReg .rcx 8#64), 4⟩,
   ⟨.mov .q (.mem (fromReg .rsp 32#64)) (.imm 0#64), 9⟩]

theorem clear_bytes : clear = clearOps := by decide +kernel

def scaleArgsOps : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 32#64)), 5⟩,
   ⟨.shift .shl .q (.reg .rax) (.imm8 5#8), 4⟩,
   ⟨.lea .q .rdx (fromReg .rsp 0#64), 4⟩,
   ⟨.lea .q .rdi { base := some .rbp, index := some .rax, scale := .s1, disp := 0#64, ripRel := false, seg := none, lock := false, ripWf := by decide }, 5⟩,
   ⟨.lea .q .rsi { base := some .r13, index := some .rax, scale := .s1, disp := 0#64, ripRel := false, seg := none, lock := false, ripWf := by decide }, 5⟩]

theorem scaleArgs_bytes : scaleArgs = scaleArgsOps := by decide +kernel

theorem scaleCall_bytes (adx : Bool) : scaleCall adx = [callAt 395 (mulDelta adx)] := by cases adx <;> decide +kernel

def weightArgsOps : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 32#64)), 5⟩,
   ⟨.shift .shl .q (.reg .rax) (.imm8 5#8), 4⟩,
   ⟨.lea .q .rdi (fromReg .rsp 0#64), 4⟩,
   ⟨.lea .q .rsi { base := some .r15, index := some .rax, scale := .s1, disp := 0#64, ripRel := false, seg := none, lock := false, ripWf := by decide }, 4⟩,
   ⟨.lea .q .rdx (fromReg .rsp 40#64), 5⟩]

theorem weightArgs_bytes : weightArgs = weightArgsOps := by decide +kernel

theorem weightCall_bytes (adx : Bool) : weightCall adx = [callAt 422 (mulDelta adx)] := by cases adx <;> decide +kernel

def addArgsOps : List Instr :=
  [⟨.lea .q .rdi (fromReg .rbx 0#64), 3⟩,
   ⟨.lea .q .rsi (fromReg .rsp 40#64), 5⟩,
   ⟨.lea .q .rdx (fromReg .rsp 0#64), 4⟩]

theorem addArgs_bytes : addArgs = addArgsOps := by decide +kernel

theorem addCall_bytes (adx : Bool) : addCall adx = [callAt 439 (addDelta adx)] := by cases adx <;> decide +kernel

def copyOps : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 0#64)), 4⟩,
   ⟨.mov .q (.mem (fromReg .rbx 0#64)) (.reg .rax), 3⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 8#64)), 5⟩,
   ⟨.mov .q (.mem (fromReg .rbx 8#64)) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 16#64)), 5⟩,
   ⟨.mov .q (.mem (fromReg .rbx 16#64)) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 24#64)), 5⟩,
   ⟨.mov .q (.mem (fromReg .rbx 24#64)) (.reg .rax), 4⟩]

theorem copy_bytes : copy = copyOps := by decide +kernel

def advanceOps : List Instr :=
  [⟨.mov .q (.reg .rcx) (.mem (fromReg .rsp 32#64)), 5⟩,
   ⟨.bin .add .q (.reg .rcx) (.imm 1#64), 4⟩,
   ⟨.mov .q (.mem (fromReg .rsp 32#64)) (.reg .rcx), 5⟩,
   ⟨.bin .cmp .q (.reg .rcx) (.imm 4096#64), 7⟩,
   ⟨.jcc .b (-133#64), 6⟩]

theorem advance_bytes : advance = advanceOps := by decide +kernel

def exponentOps : List Instr :=
  [⟨.mov .q (.mem (fromReg .rsp 40#64)) (.imm 4096#64), 9⟩,
   ⟨.mov .q (.mem (fromReg .rsp 48#64)) (.imm 0#64), 9⟩,
   ⟨.mov .q (.mem (fromReg .rsp 56#64)) (.imm 0#64), 9⟩,
   ⟨.mov .q (.mem (fromReg .rsp 64#64)) (.imm 0#64), 9⟩]

theorem exponent_bytes : exponent = exponentOps := by decide +kernel

def powerArgsOps : List Instr :=
  [⟨.lea .q .rdi (fromReg .r12 0#64), 4⟩,
   ⟨.lea .q .rsi (fromReg .rsp 40#64), 5⟩,
   ⟨.lea .q .rdx (fromReg .rsp 0#64), 4⟩]

theorem powerArgs_bytes : powerArgs = powerArgsOps := by decide +kernel

theorem powerCall_bytes (adx : Bool) : powerCall adx = [callAt 554 (powerDelta adx)] := by cases adx <;> decide +kernel

def minusArgsOps : List Instr :=
  [⟨.lea .q .rdi (fromReg .rsp 0#64), 4⟩,
   ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩,
   ⟨.lea .q .rdx (fromReg .rsp 40#64), 5⟩]

theorem minusArgs_bytes : minusArgs = minusArgsOps := by decide +kernel

theorem minusCall_bytes (adx : Bool) : minusCall adx = [callAt 571 (subDelta adx)] := by cases adx <;> decide +kernel

def factorArgsOps : List Instr :=
  [⟨.lea .q .rdi (fromReg .rbx 0#64), 3⟩,
   ⟨.lea .q .rsi (fromReg .rsp 40#64), 5⟩,
   ⟨.lea .q .rdx (fromReg .rsp 0#64), 4⟩]

theorem factorArgs_bytes : factorArgs = factorArgsOps := by decide +kernel

theorem factorCall_bytes (adx : Bool) : factorCall adx = [callAt 588 (mulDelta adx)] := by cases adx <;> decide +kernel

def reciprocalOps : List Instr :=
  [⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.mov .q (.mem (fromReg .rsp 40#64)) (.reg .rax), 5⟩,
   ⟨.mov .q (.mem (fromReg .rsp 48#64)) (.reg .rax), 5⟩,
   ⟨.mov .q (.mem (fromReg .rsp 56#64)) (.reg .rax), 5⟩,
   ⟨.mov .d (.reg .rax) (.imm 1#64), 5⟩,
   ⟨.shift .shl .q (.reg .rax) (.imm8 52#8), 4⟩,
   ⟨.mov .q (.mem (fromReg .rsp 64#64)) (.reg .rax), 5⟩]

theorem reciprocal_bytes : reciprocal = reciprocalOps := by decide +kernel

def finishArgsOps : List Instr :=
  [⟨.lea .q .rdi (fromReg .rsp 0#64), 4⟩,
   ⟨.lea .q .rsi (fromReg .rsp 40#64), 5⟩,
   ⟨.lea .q .rdx (fromReg .rbx 0#64), 3⟩]

theorem finishArgs_bytes : finishArgs = finishArgsOps := by decide +kernel

theorem finishCall_bytes (adx : Bool) : finishCall adx = [callAt 636 (mulDelta adx)] := by cases adx <;> decide +kernel

def leaveOps : List Instr :=
  [⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.bin .add .q (.reg .rsp) (.imm 72#64), 4⟩,
   ⟨.pop .q (.reg .r15), 2⟩,
   ⟨.pop .q (.reg .r14), 2⟩,
   ⟨.pop .q (.reg .r13), 2⟩,
   ⟨.pop .q (.reg .r12), 2⟩,
   ⟨.pop .q (.reg .rbp), 1⟩,
   ⟨.pop .q (.reg .rbx), 1⟩,
   ⟨.ret, 1⟩]

theorem leave_bytes : leave = leaveOps := by decide +kernel

end Crypto.Kzg.Evaluate.X86_64
