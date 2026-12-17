import Proofs.KzgG1Lincomb.X86Fragments

namespace Crypto.Kzg.G1Lincomb.X86_64
open Crypto.Kzg.G1Lincomb.Image
open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (callAt)

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

def setupOps (adx : Bool) : List Instr :=
  [⟨.push .q (.reg .rbx), 1⟩,
   ⟨.push .q (.reg .rbp), 1⟩,
   ⟨.push .q (.reg .r12), 2⟩,
   ⟨.push .q (.reg .r13), 2⟩,
   ⟨.push .q (.reg .r14), 2⟩,
   ⟨.push .q (.reg .r15), 2⟩,
   ⟨.bin .sub .q (.reg .rsp) (.imm 40#64), 4⟩,
   ⟨.mov .q (.reg .rbx) (.reg .r8), 3⟩,
   ⟨.mov .q (.reg .rbp) (.reg .rdi), 3⟩,
   ⟨.mov .q (.reg .r12) (.mem (fromReg .rdx 0#64)), 3⟩,
   ⟨.lea .q .r13 (fromReg .rcx 8#64), 4⟩,
   ⟨.mov .q (.reg .r9) (.reg .r12), 3⟩,
   ⟨.shift .shl .q (.reg .r9) (.imm8 5#8), 4⟩,
   ⟨.lea .q .r14 { base := some .r13, index := some .r9, scale := .s1, disp := 0#64, ripRel := false, seg := none, lock := false, ripWf := by decide }, 5⟩,
   ⟨.bin .add .q (.reg .r9) (.imm 37160#64), 7⟩,
   ⟨.mov .q (.reg .r10) (.mem (fromReg .rcx 0#64)), 3⟩,
   ⟨.mov .d (.reg .rax) (.imm 1#64), 5⟩,
   ⟨.bin .cmp .q (.reg .r10) (.reg .r9), 3⟩,
   ⟨.jcc .b 564#64, 6⟩]

theorem setup_bytes (adx : Bool) : setup adx = setupOps adx := by cases adx <;> decide +kernel

def initStartOps : List Instr :=
  [⟨.mov .q (.mem (fromReg .rsp 0#64)) (.reg .rsi), 4⟩,
   ⟨.lea .q .r11 { base := none, index := none, scale := .s1, disp := 950#64, ripRel := true, seg := none, lock := false, ripWf := by decide }, 7⟩,
   ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩]

theorem initStart_bytes : initStart = initStartOps := by decide +kernel

def initWordOps : List Instr :=
  [⟨.mov .q (.reg .r10) (.mem { base := some .r11, index := some .r9, scale := .s1, disp := 0#64, ripRel := false, seg := none, lock := false, ripWf := by decide }), 4⟩,
   ⟨.mov .q (.mem { base := some .rbx, index := some .r9, scale := .s1, disp := 0#64, ripRel := false, seg := none, lock := false, ripWf := by decide }) (.reg .r10), 4⟩,
   ⟨.bin .add .q (.reg .r9) (.imm 8#64), 4⟩,
   ⟨.bin .cmp .q (.reg .r9) (.imm 144#64), 7⟩,
   ⟨.jcc .b (-21#64), 2⟩]

theorem initWord_bytes : initWord = initWordOps := by decide +kernel

def initGuardOps : List Instr :=
  [⟨.bin .test .q (.reg .r12) (.reg .r12), 3⟩,
   ⟨.jcc .e 518#64, 6⟩]

theorem initGuard_bytes : initGuard = initGuardOps := by decide +kernel

def convertStartOps : List Instr :=
  [⟨.bin .xor .d (.reg .r15) (.reg .r15), 3⟩]

theorem convertStart_bytes : convertStart = convertStartOps := by decide +kernel

def convertArgsOps : List Instr :=
  [⟨.mov .q (.reg .r9) (.reg .r15), 3⟩,
   ⟨.shift .shl .q (.reg .r9) (.imm8 5#8), 4⟩,
   ⟨.mov .q (.reg .rdi) (.mem (fromReg .rsp 0#64)), 4⟩,
   ⟨.bin .add .q (.reg .rdi) (.reg .r9), 3⟩,
   ⟨.lea .q .rsi { base := some .r13, index := some .r9, scale := .s1, disp := 0#64, ripRel := false, seg := none, lock := false, ripWf := by decide }, 5⟩]

theorem convertArgs_bytes : convertArgs = convertArgsOps := by decide +kernel

theorem canonicalCall_bytes (adx : Bool) : canonicalCall adx = [callAt 129 (canonicalDelta adx)] := by cases adx <;> decide +kernel

def convertNextOps : List Instr :=
  [⟨.bin .add .q (.reg .r15) (.imm 1#64), 4⟩,
   ⟨.bin .cmp .q (.reg .r15) (.reg .r12), 3⟩,
   ⟨.jcc .b (-33#64), 2⟩]

theorem convertNext_bytes : convertNext = convertNextOps := by decide +kernel

def scanStartOps : List Instr :=
  [⟨.mov .d (.reg .r8) (.imm 32#64), 6⟩]

theorem scanStart_bytes : scanStart = scanStartOps := by decide +kernel

def scanWindowOps : List Instr :=
  [⟨.bin .sub .q (.reg .r8) (.imm 1#64), 4⟩,
   ⟨.bin .xor .d (.reg .r15) (.reg .r15), 3⟩]

theorem scanWindow_bytes : scanWindow = scanWindowOps := by decide +kernel

def scanDigitOps : List Instr :=
  [⟨.mov .q (.reg .r9) (.reg .r15), 3⟩,
   ⟨.shift .shl .q (.reg .r9) (.imm8 5#8), 4⟩,
   ⟨.bin .add .q (.reg .r9) (.reg .r13), 3⟩,
   ⟨.movx .zero .d .b .r10 (.mem { base := some .r9, index := some .r8, scale := .s1, disp := 0#64, ripRel := false, seg := none, lock := false, ripWf := by decide }), 5⟩,
   ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩,
   ⟨.jcc .ne 19#64, 2⟩]

theorem scanDigit_bytes : scanDigit = scanDigitOps := by decide +kernel

def scanNextOps : List Instr :=
  [⟨.bin .add .q (.reg .r15) (.imm 1#64), 4⟩,
   ⟨.bin .cmp .q (.reg .r15) (.reg .r12), 3⟩,
   ⟨.jcc .b (-29#64), 2⟩]

theorem scanNext_bytes : scanNext = scanNextOps := by decide +kernel

def scanMoreOps : List Instr :=
  [⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩,
   ⟨.jcc .ne (-41#64), 2⟩]

theorem scanMore_bytes : scanMore = scanMoreOps := by decide +kernel

def scanEndOps : List Instr :=
  [⟨.jmp (.rel 430#64), 5⟩]

theorem scanEnd_bytes : scanEnd = scanEndOps := by decide +kernel

def clearStartOps : List Instr :=
  [⟨.mov .q (.mem (fromReg .rsp 8#64)) (.reg .r8), 5⟩,
   ⟨.mov .d (.reg .r15) (.imm 1#64), 6⟩,
   ⟨.lea .q .r11 { base := none, index := none, scale := .s1, disp := 811#64, ripRel := true, seg := none, lock := false, ripWf := by decide }, 7⟩]

theorem clearStart_bytes : clearStart = clearStartOps := by decide +kernel

def clearArgsOps : List Instr :=
  [⟨.mov .d (.reg .rdi) (.imm 144#64), 5⟩,
   ⟨.imulr .q .rdi (.reg .r15) none, 4⟩,
   ⟨.bin .add .q (.reg .rdi) (.reg .r14), 3⟩,
   ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩]

theorem clearArgs_bytes : clearArgs = clearArgsOps := by decide +kernel

def clearWordOps : List Instr :=
  [⟨.mov .q (.reg .r10) (.mem { base := some .r11, index := some .r9, scale := .s1, disp := 0#64, ripRel := false, seg := none, lock := false, ripWf := by decide }), 4⟩,
   ⟨.mov .q (.mem { base := some .rdi, index := some .r9, scale := .s1, disp := 0#64, ripRel := false, seg := none, lock := false, ripWf := by decide }) (.reg .r10), 4⟩,
   ⟨.bin .add .q (.reg .r9) (.imm 8#64), 4⟩,
   ⟨.bin .cmp .q (.reg .r9) (.imm 144#64), 7⟩,
   ⟨.jcc .b (-21#64), 2⟩]

theorem clearWord_bytes : clearWord = clearWordOps := by decide +kernel

def clearNextOps : List Instr :=
  [⟨.bin .add .q (.reg .r15) (.imm 1#64), 4⟩,
   ⟨.bin .cmp .q (.reg .r15) (.imm 258#64), 7⟩,
   ⟨.jcc .b (-49#64), 2⟩]

theorem clearNext_bytes : clearNext = clearNextOps := by decide +kernel

def bucketStartOps : List Instr :=
  [⟨.bin .xor .d (.reg .r15) (.reg .r15), 3⟩]

theorem bucketStart_bytes : bucketStart = bucketStartOps := by decide +kernel

def bucketDigitOps : List Instr :=
  [⟨.mov .q (.reg .r9) (.reg .r15), 3⟩,
   ⟨.shift .shl .q (.reg .r9) (.imm8 5#8), 4⟩,
   ⟨.bin .add .q (.reg .r9) (.reg .r13), 3⟩,
   ⟨.mov .q (.reg .r8) (.mem (fromReg .rsp 8#64)), 5⟩,
   ⟨.movx .zero .d .b .rdi (.mem { base := some .r9, index := some .r8, scale := .s1, disp := 0#64, ripRel := false, seg := none, lock := false, ripWf := by decide }), 5⟩,
   ⟨.bin .test .q (.reg .rdi) (.reg .rdi), 3⟩,
   ⟨.jcc .e 61#64, 2⟩]

theorem bucketDigit_bytes : bucketDigit = bucketDigitOps := by decide +kernel

def bucketArgsOps : List Instr :=
  [⟨.mov .d (.reg .rsi) (.imm 144#64), 5⟩,
   ⟨.imulr .q .rdi (.reg .rsi) none, 4⟩,
   ⟨.bin .add .q (.reg .rdi) (.reg .r14), 3⟩,
   ⟨.imulr .q .rsi (.reg .r15) none, 4⟩,
   ⟨.bin .add .q (.reg .rsi) (.reg .rbp), 3⟩,
   ⟨.mov .q (.mem (fromReg .rsp 16#64)) (.reg .rdi), 5⟩,
   ⟨.mov .q (.reg .rdx) (.reg .r14), 3⟩]

theorem bucketArgs_bytes : bucketArgs = bucketArgsOps := by decide +kernel

theorem bucketCall_bytes (adx : Bool) : bucketCall adx = [callAt 317 (addDelta adx)] := by cases adx <;> decide +kernel

def bucketCopyOps : List Instr :=
  [⟨.mov .q (.reg .rdi) (.mem (fromReg .rsp 16#64)), 5⟩,
   ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩]

theorem bucketCopy_bytes : bucketCopy = bucketCopyOps := by decide +kernel

def bucketWordOps : List Instr :=
  [⟨.mov .q (.reg .r10) (.mem { base := some .r14, index := some .r9, scale := .s1, disp := 0#64, ripRel := false, seg := none, lock := false, ripWf := by decide }), 4⟩,
   ⟨.mov .q (.mem { base := some .rdi, index := some .r9, scale := .s1, disp := 0#64, ripRel := false, seg := none, lock := false, ripWf := by decide }) (.reg .r10), 4⟩,
   ⟨.bin .add .q (.reg .r9) (.imm 8#64), 4⟩,
   ⟨.bin .cmp .q (.reg .r9) (.imm 144#64), 7⟩,
   ⟨.jcc .b (-21#64), 2⟩]

theorem bucketWord_bytes : bucketWord = bucketWordOps := by decide +kernel

def bucketNextOps : List Instr :=
  [⟨.bin .add .q (.reg .r15) (.imm 1#64), 4⟩,
   ⟨.bin .cmp .q (.reg .r15) (.reg .r12), 3⟩,
   ⟨.jcc .b (-95#64), 2⟩]

theorem bucketNext_bytes : bucketNext = bucketNextOps := by decide +kernel

def runningStartOps : List Instr :=
  [⟨.mov .d (.reg .r15) (.imm 255#64), 6⟩]

theorem runningStart_bytes : runningStart = runningStartOps := by decide +kernel

def runningArgsOps : List Instr :=
  [⟨.mov .d (.reg .rsi) (.imm 144#64), 5⟩,
   ⟨.imulr .q .rsi (.reg .r15) none, 4⟩,
   ⟨.bin .add .q (.reg .rsi) (.reg .r14), 3⟩,
   ⟨.lea .q .rdi (fromReg .r14 36864#64), 7⟩,
   ⟨.mov .q (.mem (fromReg .rsp 16#64)) (.reg .rdi), 5⟩,
   ⟨.mov .q (.reg .rdx) (.reg .r14), 3⟩]

theorem runningArgs_bytes : runningArgs = runningArgsOps := by decide +kernel

theorem runningCall_bytes (adx : Bool) : runningCall adx = [callAt 393 (addDelta adx)] := by cases adx <;> decide +kernel

def runningCopyOps : List Instr :=
  [⟨.mov .q (.reg .rdi) (.mem (fromReg .rsp 16#64)), 5⟩,
   ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩]

theorem runningCopy_bytes : runningCopy = runningCopyOps := by decide +kernel

def runningWordOps : List Instr :=
  [⟨.mov .q (.reg .r10) (.mem { base := some .r14, index := some .r9, scale := .s1, disp := 0#64, ripRel := false, seg := none, lock := false, ripWf := by decide }), 4⟩,
   ⟨.mov .q (.mem { base := some .rdi, index := some .r9, scale := .s1, disp := 0#64, ripRel := false, seg := none, lock := false, ripWf := by decide }) (.reg .r10), 4⟩,
   ⟨.bin .add .q (.reg .r9) (.imm 8#64), 4⟩,
   ⟨.bin .cmp .q (.reg .r9) (.imm 144#64), 7⟩,
   ⟨.jcc .b (-21#64), 2⟩]

theorem runningWord_bytes : runningWord = runningWordOps := by decide +kernel

def partialArgsOps : List Instr :=
  [⟨.lea .q .rdi (fromReg .r14 37008#64), 7⟩,
   ⟨.lea .q .rsi (fromReg .r14 36864#64), 7⟩,
   ⟨.mov .q (.mem (fromReg .rsp 16#64)) (.reg .rdi), 5⟩,
   ⟨.mov .q (.reg .rdx) (.reg .r14), 3⟩]

theorem partialArgs_bytes : partialArgs = partialArgsOps := by decide +kernel

theorem partialCall_bytes (adx : Bool) : partialCall adx = [callAt 449 (addDelta adx)] := by cases adx <;> decide +kernel

def partialCopyOps : List Instr :=
  [⟨.mov .q (.reg .rdi) (.mem (fromReg .rsp 16#64)), 5⟩,
   ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩]

theorem partialCopy_bytes : partialCopy = partialCopyOps := by decide +kernel

def partialWordOps : List Instr :=
  [⟨.mov .q (.reg .r10) (.mem { base := some .r14, index := some .r9, scale := .s1, disp := 0#64, ripRel := false, seg := none, lock := false, ripWf := by decide }), 4⟩,
   ⟨.mov .q (.mem { base := some .rdi, index := some .r9, scale := .s1, disp := 0#64, ripRel := false, seg := none, lock := false, ripWf := by decide }) (.reg .r10), 4⟩,
   ⟨.bin .add .q (.reg .r9) (.imm 8#64), 4⟩,
   ⟨.bin .cmp .q (.reg .r9) (.imm 144#64), 7⟩,
   ⟨.jcc .b (-21#64), 2⟩]

theorem partialWord_bytes : partialWord = partialWordOps := by decide +kernel

def runningNextOps : List Instr :=
  [⟨.bin .sub .q (.reg .r15) (.imm 1#64), 4⟩,
   ⟨.jcc .ne (-123#64), 2⟩]

theorem runningNext_bytes : runningNext = runningNextOps := by decide +kernel

def totalArgsOps : List Instr :=
  [⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩,
   ⟨.lea .q .rsi (fromReg .r14 37008#64), 7⟩,
   ⟨.mov .q (.mem (fromReg .rsp 16#64)) (.reg .rdi), 5⟩,
   ⟨.mov .q (.reg .rdx) (.reg .r14), 3⟩]

theorem totalArgs_bytes : totalArgs = totalArgsOps := by decide +kernel

theorem totalCall_bytes (adx : Bool) : totalCall adx = [callAt 507 (addDelta adx)] := by cases adx <;> decide +kernel

def totalCopyOps : List Instr :=
  [⟨.mov .q (.reg .rdi) (.mem (fromReg .rsp 16#64)), 5⟩,
   ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩]

theorem totalCopy_bytes : totalCopy = totalCopyOps := by decide +kernel

def totalWordOps : List Instr :=
  [⟨.mov .q (.reg .r10) (.mem { base := some .r14, index := some .r9, scale := .s1, disp := 0#64, ripRel := false, seg := none, lock := false, ripWf := by decide }), 4⟩,
   ⟨.mov .q (.mem { base := some .rdi, index := some .r9, scale := .s1, disp := 0#64, ripRel := false, seg := none, lock := false, ripWf := by decide }) (.reg .r10), 4⟩,
   ⟨.bin .add .q (.reg .r9) (.imm 8#64), 4⟩,
   ⟨.bin .cmp .q (.reg .r9) (.imm 144#64), 7⟩,
   ⟨.jcc .b (-21#64), 2⟩]

theorem totalWord_bytes : totalWord = totalWordOps := by decide +kernel

def totalGuardOps : List Instr :=
  [⟨.mov .q (.reg .r8) (.mem (fromReg .rsp 8#64)), 5⟩,
   ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩,
   ⟨.jcc .e 74#64, 2⟩]

theorem totalGuard_bytes : totalGuard = totalGuardOps := by decide +kernel

def twiceStartOps : List Instr :=
  [⟨.mov .d (.reg .r15) (.imm 8#64), 6⟩]

theorem twiceStart_bytes : twiceStart = twiceStartOps := by decide +kernel

def twiceArgsOps : List Instr :=
  [⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩,
   ⟨.mov .q (.reg .rsi) (.reg .rbx), 3⟩,
   ⟨.mov .q (.mem (fromReg .rsp 16#64)) (.reg .rdi), 5⟩,
   ⟨.mov .q (.reg .rdx) (.reg .r14), 3⟩]

theorem twiceArgs_bytes : twiceArgs = twiceArgsOps := by decide +kernel

theorem twiceCall_bytes (adx : Bool) : twiceCall adx = [callAt 571 (addDelta adx)] := by cases adx <;> decide +kernel

def twiceCopyOps : List Instr :=
  [⟨.mov .q (.reg .rdi) (.mem (fromReg .rsp 16#64)), 5⟩,
   ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩]

theorem twiceCopy_bytes : twiceCopy = twiceCopyOps := by decide +kernel

def twiceWordOps : List Instr :=
  [⟨.mov .q (.reg .r10) (.mem { base := some .r14, index := some .r9, scale := .s1, disp := 0#64, ripRel := false, seg := none, lock := false, ripWf := by decide }), 4⟩,
   ⟨.mov .q (.mem { base := some .rdi, index := some .r9, scale := .s1, disp := 0#64, ripRel := false, seg := none, lock := false, ripWf := by decide }) (.reg .r10), 4⟩,
   ⟨.bin .add .q (.reg .r9) (.imm 8#64), 4⟩,
   ⟨.bin .cmp .q (.reg .r9) (.imm 144#64), 7⟩,
   ⟨.jcc .b (-21#64), 2⟩]

theorem twiceWord_bytes : twiceWord = twiceWordOps := by decide +kernel

def twiceNextOps : List Instr :=
  [⟨.bin .sub .q (.reg .r15) (.imm 1#64), 4⟩,
   ⟨.jcc .ne (-54#64), 2⟩]

theorem twiceNext_bytes : twiceNext = twiceNextOps := by decide +kernel

def restartOps : List Instr :=
  [⟨.mov .q (.reg .r8) (.mem (fromReg .rsp 8#64)), 5⟩,
   ⟨.bin .sub .q (.reg .r8) (.imm 1#64), 4⟩,
   ⟨.jmp (.rel (-430#64)), 5⟩]

theorem restart_bytes : restart = restartOps := by decide +kernel

def successOps : List Instr :=
  [⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩]

theorem success_bytes : success = successOps := by decide +kernel

def leaveOps : List Instr :=
  [⟨.bin .add .q (.reg .rsp) (.imm 40#64), 4⟩,
   ⟨.pop .q (.reg .r15), 2⟩,
   ⟨.pop .q (.reg .r14), 2⟩,
   ⟨.pop .q (.reg .r13), 2⟩,
   ⟨.pop .q (.reg .r12), 2⟩,
   ⟨.pop .q (.reg .rbp), 1⟩,
   ⟨.pop .q (.reg .rbx), 1⟩,
   ⟨.ret, 1⟩]

theorem leave_bytes : leave = leaveOps := by decide +kernel

end Crypto.Kzg.G1Lincomb.X86_64
