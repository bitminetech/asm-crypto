import Proofs.KzgFft.X86Fragments

namespace Crypto.Kzg.Fft.X86_64
open Crypto.Kzg.Fft.Image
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
   ⟨.bin .sub .q (.reg .rsp) (.imm 88#64), 4⟩,
   ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩,
   ⟨.mov .q (.reg .rbp) (.mem (fromReg .rsi 0#64)), 3⟩,
   ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩,
   ⟨.mov .q (.reg .r13) (.mem (fromReg .rcx 0#64)), 3⟩,
   ⟨.lea .q .rdx { base := none, index := none, scale := .s1, disp := BitVec.ofInt 64 (strideDelta adx - 33), ripRel := true, seg := none, lock := false, ripWf := by decide }, 7⟩]

theorem setup_bytes (adx : Bool) : setup adx = setupOps adx := by cases adx <;> decide +kernel

theorem reversalCall_bytes (adx : Bool) : reversalCall adx = [callAt 33 (reversalDelta adx)] := by cases adx <;> decide +kernel

def startOps : List Instr :=
  [⟨.bin .xor .d (.reg .r14) (.reg .r14), 3⟩,
   ⟨.mov .q (.reg .r15) (.reg .rbp), 3⟩,
   ⟨.shift .shr .q (.reg .r15) (.imm8 1#8), 3⟩]

theorem start_bytes : start = startOps := by decide +kernel

def stageGuardOps : List Instr :=
  [⟨.bin .test .q (.reg .r15) (.reg .r15), 3⟩,
   ⟨.jcc .e 242#64, 6⟩]

theorem stageGuard_bytes : stageGuard = stageGuardOps := by decide +kernel

def resetOps : List Instr :=
  [⟨.mov .q (.mem (fromReg .rsp 32#64)) (.imm 0#64), 9⟩]

theorem reset_bytes : reset = resetOps := by decide +kernel

def indicesOps : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 32#64)), 5⟩,
   ⟨.mov .q (.reg .rcx) (.reg .r14), 3⟩,
   ⟨.mov .q (.reg .r9) (.reg .rax), 3⟩,
   ⟨.shift .shr .q (.reg .r9) .cl, 3⟩,
   ⟨.mov .d (.reg .r8) (.imm 1#64), 6⟩,
   ⟨.shift .shl .q (.reg .r8) .cl, 3⟩,
   ⟨.lea .q .r10 { base := some .r8, index := none, scale := .s1, disp := (-1#64), ripRel := false, seg := none, lock := false, ripWf := by decide }, 4⟩,
   ⟨.bin .and .q (.reg .r10) (.reg .rax), 3⟩,
   ⟨.bin .add .d (.reg .rcx) (.imm 1#64), 3⟩,
   ⟨.shift .shl .q (.reg .r9) .cl, 3⟩,
   ⟨.bin .add .q (.reg .r9) (.reg .r10), 3⟩,
   ⟨.lea .q .r11 { base := some .r9, index := some .r8, scale := .s1, disp := 0#64, ripRel := false, seg := none, lock := false, ripWf := by decide }, 4⟩,
   ⟨.shift .shl .q (.reg .r9) (.imm8 5#8), 4⟩,
   ⟨.bin .add .q (.reg .r9) (.reg .rbx), 3⟩,
   ⟨.mov .q (.mem (fromReg .rsp 40#64)) (.reg .r9), 5⟩,
   ⟨.shift .shl .q (.reg .r11) (.imm8 5#8), 4⟩,
   ⟨.bin .add .q (.reg .r11) (.reg .rbx), 3⟩,
   ⟨.mov .q (.mem (fromReg .rsp 48#64)) (.reg .r11), 5⟩,
   ⟨.mov .q (.reg .rax) (.reg .r15), 3⟩,
   ⟨.imulr .q .rax (.reg .r10) none, 4⟩]

theorem indices_bytes : indices = indicesOps := by decide +kernel

def directionOps : List Instr :=
  [⟨.bin .test .q (.reg .r13) (.reg .r13), 3⟩,
   ⟨.jcc .e 13#64, 2⟩]

theorem direction_bytes : direction = directionOps := by decide +kernel

def invertIndexOps : List Instr :=
  [⟨.mov .q (.reg .rcx) (.reg .rbp), 3⟩,
   ⟨.bin .sub .q (.reg .rcx) (.reg .rax), 3⟩,
   ⟨.lea .q .rax { base := some .rbp, index := none, scale := .s1, disp := (-1#64), ripRel := false, seg := none, lock := false, ripWf := by decide }, 4⟩,
   ⟨.bin .and .q (.reg .rax) (.reg .rcx), 3⟩]

theorem invertIndex_bytes : invertIndex = invertIndexOps := by decide +kernel

def productArgsOps : List Instr :=
  [⟨.shift .shl .q (.reg .rax) (.imm8 5#8), 4⟩,
   ⟨.lea .q .rsi { base := some .r12, index := some .rax, scale := .s1, disp := 0#64, ripRel := false, seg := none, lock := false, ripWf := by decide }, 4⟩,
   ⟨.lea .q .rdx (fromReg .rsp 0#64), 4⟩,
   ⟨.mov .q (.reg .rdi) (.mem (fromReg .rsp 48#64)), 5⟩]

theorem productArgs_bytes : productArgs = productArgsOps := by decide +kernel

theorem productCall_bytes (adx : Bool) : productCall adx = [callAt 174 (mulDelta adx)] := by cases adx <;> decide +kernel

def diffArgsOps : List Instr :=
  [⟨.mov .q (.reg .rdi) (.mem (fromReg .rsp 40#64)), 5⟩,
   ⟨.lea .q .rsi (fromReg .rsp 0#64), 4⟩,
   ⟨.mov .q (.reg .rdx) (.mem (fromReg .rsp 48#64)), 5⟩]

theorem diffArgs_bytes : diffArgs = diffArgsOps := by decide +kernel

theorem diffCall_bytes (adx : Bool) : diffCall adx = [callAt 193 (subDelta adx)] := by cases adx <;> decide +kernel

def sumArgsOps : List Instr :=
  [⟨.mov .q (.reg .rdi) (.mem (fromReg .rsp 40#64)), 5⟩,
   ⟨.lea .q .rsi (fromReg .rsp 0#64), 4⟩,
   ⟨.lea .q .rdx (fromReg .rsp 56#64), 5⟩]

theorem sumArgs_bytes : sumArgs = sumArgsOps := by decide +kernel

theorem sumCall_bytes (adx : Bool) : sumCall adx = [callAt 212 (addDelta adx)] := by cases adx <;> decide +kernel

def copyOps : List Instr :=
  [⟨.mov .q (.reg .rdi) (.mem (fromReg .rsp 40#64)), 5⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 56#64)), 5⟩,
   ⟨.mov .q (.mem (fromReg .rdi 0#64)) (.reg .rax), 3⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 64#64)), 5⟩,
   ⟨.mov .q (.mem (fromReg .rdi 8#64)) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 72#64)), 5⟩,
   ⟨.mov .q (.mem (fromReg .rdi 16#64)) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 80#64)), 5⟩,
   ⟨.mov .q (.mem (fromReg .rdi 24#64)) (.reg .rax), 4⟩]

theorem copy_bytes : copy = copyOps := by decide +kernel

def pairNextOps : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 32#64)), 5⟩,
   ⟨.bin .add .q (.reg .rax) (.imm 1#64), 4⟩,
   ⟨.mov .q (.mem (fromReg .rsp 32#64)) (.reg .rax), 5⟩,
   ⟨.mov .q (.reg .rcx) (.reg .rbp), 3⟩,
   ⟨.shift .shr .q (.reg .rcx) (.imm8 1#8), 3⟩,
   ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩,
   ⟨.jcc .b (-221#64), 6⟩]

theorem pairNext_bytes : pairNext = pairNextOps := by decide +kernel

def stageNextOps : List Instr :=
  [⟨.bin .add .q (.reg .r14) (.imm 1#64), 4⟩,
   ⟨.shift .shr .q (.reg .r15) (.imm8 1#8), 3⟩,
   ⟨.jmp (.rel (-251#64)), 5⟩]

theorem stageNext_bytes : stageNext = stageNextOps := by decide +kernel

def inverseGuardOps : List Instr :=
  [⟨.bin .test .q (.reg .r13) (.reg .r13), 3⟩,
   ⟨.jcc .e 135#64, 6⟩]

theorem inverseGuard_bytes : inverseGuard = inverseGuardOps := by decide +kernel

def halfWriteOps : List Instr :=
  [⟨.mov .d (.reg .rcx) (.imm 63#64), 5⟩,
   ⟨.bin .sub .q (.reg .rcx) (.reg .r14), 3⟩,
   ⟨.mov .d (.reg .rax) (.imm 1#64), 5⟩,
   ⟨.shift .shl .q (.reg .rax) .cl, 3⟩,
   ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩,
   ⟨.mov .q (.mem (fromReg .rsp 0#64)) (.reg .rdx), 4⟩,
   ⟨.mov .q (.mem (fromReg .rsp 8#64)) (.reg .rdx), 5⟩,
   ⟨.mov .q (.mem (fromReg .rsp 16#64)) (.reg .rdx), 5⟩,
   ⟨.mov .q (.mem (fromReg .rsp 24#64)) (.reg .rax), 5⟩]

theorem halfWrite_bytes : halfWrite = halfWriteOps := by decide +kernel

def doubleArgsOps : List Instr :=
  [⟨.lea .q .rdi (fromReg .rsp 0#64), 4⟩,
   ⟨.lea .q .rsi (fromReg .rsp 0#64), 4⟩,
   ⟨.lea .q .rdx (fromReg .rsp 56#64), 5⟩]

theorem doubleArgs_bytes : doubleArgs = doubleArgsOps := by decide +kernel

theorem doubleCall_bytes (adx : Bool) : doubleCall adx = [callAt 357 (addDelta adx)] := by cases adx <;> decide +kernel

def scaleStartOps : List Instr :=
  [⟨.bin .xor .d (.reg .r14) (.reg .r14), 3⟩]

theorem scaleStart_bytes : scaleStart = scaleStartOps := by decide +kernel

def scaleArgsOps : List Instr :=
  [⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩,
   ⟨.shift .shl .q (.reg .rdi) (.imm8 5#8), 4⟩,
   ⟨.bin .add .q (.reg .rdi) (.reg .rbx), 3⟩,
   ⟨.lea .q .rsi (fromReg .rsp 56#64), 5⟩,
   ⟨.lea .q .rdx (fromReg .rsp 0#64), 4⟩]

theorem scaleArgs_bytes : scaleArgs = scaleArgsOps := by decide +kernel

theorem scaleCall_bytes (adx : Bool) : scaleCall adx = [callAt 384 (mulDelta adx)] := by cases adx <;> decide +kernel

def scaleCopyOps : List Instr :=
  [⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩,
   ⟨.shift .shl .q (.reg .rdi) (.imm8 5#8), 4⟩,
   ⟨.bin .add .q (.reg .rdi) (.reg .rbx), 3⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 0#64)), 4⟩,
   ⟨.mov .q (.mem (fromReg .rdi 0#64)) (.reg .rax), 3⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 8#64)), 5⟩,
   ⟨.mov .q (.mem (fromReg .rdi 8#64)) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 16#64)), 5⟩,
   ⟨.mov .q (.mem (fromReg .rdi 16#64)) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 24#64)), 5⟩,
   ⟨.mov .q (.mem (fromReg .rdi 24#64)) (.reg .rax), 4⟩]

theorem scaleCopy_bytes : scaleCopy = scaleCopyOps := by decide +kernel

def scaleNextOps : List Instr :=
  [⟨.bin .add .q (.reg .r14) (.imm 1#64), 4⟩,
   ⟨.bin .cmp .q (.reg .r14) (.reg .rbp), 3⟩,
   ⟨.jcc .b (-77#64), 2⟩]

theorem scaleNext_bytes : scaleNext = scaleNextOps := by decide +kernel

def leaveOps : List Instr :=
  [⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.bin .add .q (.reg .rsp) (.imm 88#64), 4⟩,
   ⟨.pop .q (.reg .r15), 2⟩,
   ⟨.pop .q (.reg .r14), 2⟩,
   ⟨.pop .q (.reg .r13), 2⟩,
   ⟨.pop .q (.reg .r12), 2⟩,
   ⟨.pop .q (.reg .rbp), 1⟩,
   ⟨.pop .q (.reg .rbx), 1⟩,
   ⟨.ret, 1⟩]

theorem leave_bytes : leave = leaveOps := by decide +kernel

end Crypto.Kzg.Fft.X86_64
