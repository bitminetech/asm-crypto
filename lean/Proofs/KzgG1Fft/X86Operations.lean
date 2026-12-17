import Proofs.KzgG1Fft.X86Fragments

namespace Crypto.Kzg.G1Fft.X86_64
open Crypto.Kzg.G1Fft.Image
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
   ⟨.bin .sub .q (.reg .rsp) (.imm 344#64), 7⟩,
   ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩,
   ⟨.mov .q (.reg .rbp) (.mem (fromReg .rsi 0#64)), 3⟩,
   ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩,
   ⟨.lea .q .rdx { base := none, index := none, scale := .s1, disp := BitVec.ofInt 64 (strideDelta adx - 33), ripRel := true, seg := none, lock := false, ripWf := by decide }, 7⟩]

theorem setup_bytes (adx : Bool) : setup adx = setupOps adx := by cases adx <;> decide +kernel

theorem reversalCall_bytes (adx : Bool) : reversalCall adx = [callAt 33 (reversalDelta adx)] := by cases adx <;> decide +kernel

def startOps : List Instr :=
  [⟨.mov .d (.reg .r14) (.imm 1#64), 6⟩,
   ⟨.shift .shr .q (.reg .rbp) (.imm8 1#8), 3⟩,
   ⟨.mov .q (.reg .r15) (.reg .rbp), 3⟩]

theorem start_bytes : start = startOps := by decide +kernel

def stageGuardOps : List Instr :=
  [⟨.bin .test .q (.reg .r15) (.reg .r15), 3⟩,
   ⟨.jcc .e 217#64, 6⟩]

theorem stageGuard_bytes : stageGuard = stageGuardOps := by decide +kernel

def resetOps : List Instr :=
  [⟨.bin .xor .d (.reg .r13) (.reg .r13), 3⟩]

theorem reset_bytes : reset = resetOps := by decide +kernel

def indicesOps : List Instr :=
  [⟨.lea .q .r10 { base := some .r14, index := none, scale := .s1, disp := (-1#64), ripRel := false, seg := none, lock := false, ripWf := by decide }, 4⟩,
   ⟨.bin .and .q (.reg .r10) (.reg .r13), 3⟩,
   ⟨.lea .q .r9 { base := some .r13, index := some .r13, scale := .s1, disp := 0#64, ripRel := false, seg := none, lock := false, ripWf := by decide }, 5⟩,
   ⟨.bin .sub .q (.reg .r9) (.reg .r10), 3⟩,
   ⟨.lea .q .r11 { base := some .r9, index := some .r14, scale := .s1, disp := 0#64, ripRel := false, seg := none, lock := false, ripWf := by decide }, 4⟩,
   ⟨.mov .d (.reg .rcx) (.imm 144#64), 5⟩,
   ⟨.imulr .q .r9 (.reg .rcx) none, 4⟩,
   ⟨.bin .add .q (.reg .r9) (.reg .rbx), 3⟩,
   ⟨.mov .q (.mem (fromReg .rsp 0#64)) (.reg .r9), 4⟩,
   ⟨.imulr .q .r11 (.reg .rcx) none, 4⟩,
   ⟨.bin .add .q (.reg .r11) (.reg .rbx), 3⟩,
   ⟨.mov .q (.mem (fromReg .rsp 8#64)) (.reg .r11), 5⟩,
   ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩,
   ⟨.imulr .q .rdi (.reg .r10) none, 4⟩,
   ⟨.shift .shl .q (.reg .rdi) (.imm8 5#8), 4⟩,
   ⟨.bin .add .q (.reg .rdi) (.reg .r12), 3⟩,
   ⟨.lea .q .rsi (fromReg .rsp 304#64), 8⟩]

theorem indices_bytes : indices = indicesOps := by decide +kernel

theorem canonicalCall_bytes (adx : Bool) : canonicalCall adx = [callAt 131 (canonicalDelta adx)] := by cases adx <;> decide +kernel

def productArgsOps : List Instr :=
  [⟨.mov .q (.reg .rdi) (.mem (fromReg .rsp 8#64)), 5⟩,
   ⟨.lea .q .rsi (fromReg .rsp 304#64), 8⟩,
   ⟨.lea .q .rdx (fromReg .rsp 16#64), 5⟩]

theorem productArgs_bytes : productArgs = productArgsOps := by decide +kernel

theorem productCall_bytes (adx : Bool) : productCall adx = [callAt 154 (mulDelta adx)] := by cases adx <;> decide +kernel

def negArgsOps : List Instr :=
  [⟨.lea .q .rdi (fromReg .rsp 16#64), 5⟩,
   ⟨.lea .q .rsi (fromReg .rsp 160#64), 8⟩]

theorem negArgs_bytes : negArgs = negArgsOps := by decide +kernel

theorem negCall_bytes (adx : Bool) : negCall adx = [callAt 172 (negDelta adx)] := by cases adx <;> decide +kernel

def diffArgsOps : List Instr :=
  [⟨.mov .q (.reg .rdi) (.mem (fromReg .rsp 0#64)), 4⟩,
   ⟨.lea .q .rsi (fromReg .rsp 160#64), 8⟩,
   ⟨.mov .q (.reg .rdx) (.mem (fromReg .rsp 8#64)), 5⟩]

theorem diffArgs_bytes : diffArgs = diffArgsOps := by decide +kernel

theorem diffCall_bytes (adx : Bool) : diffCall adx = [callAt 194 (addDelta adx)] := by cases adx <;> decide +kernel

def sumArgsOps : List Instr :=
  [⟨.mov .q (.reg .rdi) (.mem (fromReg .rsp 0#64)), 4⟩,
   ⟨.lea .q .rsi (fromReg .rsp 16#64), 5⟩,
   ⟨.lea .q .rdx (fromReg .rsp 160#64), 8⟩]

theorem sumArgs_bytes : sumArgs = sumArgsOps := by decide +kernel

theorem sumCall_bytes (adx : Bool) : sumCall adx = [callAt 216 (addDelta adx)] := by cases adx <;> decide +kernel

def copyStartOps : List Instr :=
  [⟨.mov .q (.reg .rdx) (.mem (fromReg .rsp 0#64)), 4⟩,
   ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩]

theorem copyStart_bytes : copyStart = copyStartOps := by decide +kernel

def copyOps : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem { base := some .rsp, index := some .rcx, scale := .s1, disp := 160#64, ripRel := false, seg := none, lock := false, ripWf := by decide }), 8⟩,
   ⟨.mov .q (.mem { base := some .rdx, index := some .rcx, scale := .s1, disp := 0#64, ripRel := false, seg := none, lock := false, ripWf := by decide }) (.reg .rax), 4⟩,
   ⟨.bin .add .q (.reg .rcx) (.imm 8#64), 4⟩,
   ⟨.bin .cmp .q (.reg .rcx) (.imm 144#64), 7⟩,
   ⟨.jcc .b (-25#64), 2⟩]

theorem copy_bytes : copy = copyOps := by decide +kernel

def pairNextOps : List Instr :=
  [⟨.bin .add .q (.reg .r13) (.imm 1#64), 4⟩,
   ⟨.bin .cmp .q (.reg .r13) (.reg .rbp), 3⟩,
   ⟨.jcc .b (-203#64), 6⟩]

theorem pairNext_bytes : pairNext = pairNextOps := by decide +kernel

def stageNextOps : List Instr :=
  [⟨.bin .add .q (.reg .r14) (.reg .r14), 3⟩,
   ⟨.shift .shr .q (.reg .r15) (.imm8 1#8), 3⟩,
   ⟨.jmp (.rel (-226#64)), 5⟩]

theorem stageNext_bytes : stageNext = stageNextOps := by decide +kernel

def leaveOps : List Instr :=
  [⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.bin .add .q (.reg .rsp) (.imm 344#64), 7⟩,
   ⟨.pop .q (.reg .r15), 2⟩,
   ⟨.pop .q (.reg .r14), 2⟩,
   ⟨.pop .q (.reg .r13), 2⟩,
   ⟨.pop .q (.reg .r12), 2⟩,
   ⟨.pop .q (.reg .rbp), 1⟩,
   ⟨.pop .q (.reg .rbx), 1⟩,
   ⟨.ret, 1⟩]

theorem leave_bytes : leave = leaveOps := by decide +kernel

end Crypto.Kzg.G1Fft.X86_64
