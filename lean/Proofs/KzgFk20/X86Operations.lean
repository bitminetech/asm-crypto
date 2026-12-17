import Proofs.KzgFk20.X86Fragments

namespace Crypto.Kzg.Fk20.X86_64
open Crypto.Kzg.Fk20.Image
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
   ⟨.bin .sub .q (.reg .rsp) (.imm 8#64), 4⟩,
   ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩,
   ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩,
   ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩,
   ⟨.mov .q (.reg .r13) (.reg .rcx), 3⟩,
   ⟨.mov .q (.reg .r14) (.reg .r8), 3⟩,
   ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩,
   ⟨.lea .q .rsi (fromReg .r12 0#64), 4⟩,
   ⟨.lea .q .rdx (fromReg .rsi 262144#64), 7⟩,
   ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩]

theorem setup_bytes (adx : Bool) : setup adx = setupOps adx := by cases adx <;> decide +kernel

theorem extendedCall_bytes (adx : Bool) : extendedCall adx = [callAt 46 (extendedDelta adx)] := by cases adx <;> decide +kernel

def shiftStartOps : List Instr :=
  [⟨.mov .d (.reg .r15) (.imm 1#64), 6⟩]

theorem shiftStart_bytes : shiftStart = shiftStartOps := by decide +kernel

def linearArgsOps : List Instr :=
  [⟨.lea .q .rdi { base := some .r15, index := none, scale := .s1, disp := (-1#64), ripRel := false, seg := none, lock := false, ripWf := by decide }, 4⟩,
   ⟨.imulr .q .rdi (.reg .rdi) (some 144#64), 7⟩,
   ⟨.lea .q .rdi { base := some .r12, index := some .rdi, scale := .s1, disp := 524288#64, ripRel := false, seg := none, lock := false, ripWf := by decide }, 8⟩,
   ⟨.lea .q .rsi (fromReg .rbx 589824#64), 7⟩,
   ⟨.mov .q (.reg .rdx) (.reg .r15), 3⟩,
   ⟨.shift .shl .q (.reg .rdx) (.imm8 11#8), 4⟩,
   ⟨.bin .add .q (.reg .rdx) (.reg .rbp), 3⟩,
   ⟨.mov .q (.reg .rcx) (.reg .r15), 3⟩,
   ⟨.shift .shl .q (.reg .rcx) (.imm8 6#8), 4⟩,
   ⟨.un .neg .q (.reg .rcx), 3⟩,
   ⟨.bin .add .q (.reg .rcx) (.imm 4096#64), 7⟩,
   ⟨.lea .q .r8 (fromReg .r12 548864#64), 8⟩,
   ⟨.mov .q (.mem (fromReg .r8 0#64)) (.reg .rcx), 3⟩,
   ⟨.shift .shl .q (.reg .rcx) (.imm8 5#8), 4⟩,
   ⟨.bin .add .q (.reg .rcx) (.imm 37160#64), 7⟩,
   ⟨.mov .q (.mem (fromReg .r8 8#64)) (.reg .rcx), 4⟩,
   ⟨.mov .q (.reg .r9) (.reg .rdi), 3⟩,
   ⟨.mov .q (.reg .rdi) (.reg .rsi), 3⟩,
   ⟨.mov .q (.reg .rsi) (.reg .rdx), 3⟩,
   ⟨.mov .q (.reg .rdx) (.reg .r8), 3⟩,
   ⟨.lea .q .rcx (fromReg .r8 8#64), 4⟩,
   ⟨.mov .q (.reg .r8) (.reg .r9), 3⟩]

theorem linearArgs_bytes : linearArgs = linearArgsOps := by decide +kernel

theorem linearCall_bytes (adx : Bool) : linearCall adx = [callAt 155 (lincombDelta adx)] := by cases adx <;> decide +kernel

def linearNextOps : List Instr :=
  [⟨.bin .add .q (.reg .r15) (.imm 1#64), 4⟩,
   ⟨.bin .cmp .q (.reg .r15) (.imm 64#64), 4⟩,
   ⟨.jcc .b (-113#64), 2⟩]

theorem linearNext_bytes : linearNext = linearNextOps := by decide +kernel

def padStartOps : List Instr :=
  [⟨.mov .d (.reg .r15) (.imm 63#64), 6⟩]

theorem padStart_bytes : padStart = padStartOps := by decide +kernel

def padOps : List Instr :=
  [⟨.imulr .q .rsi (.reg .r15) (some 144#64), 7⟩,
   ⟨.lea .q .rsi { base := some .r12, index := some .rsi, scale := .s1, disp := 524288#64, ripRel := false, seg := none, lock := false, ripWf := by decide }, 8⟩,
   ⟨.lea .q .rcx { base := none, index := none, scale := .s1, disp := 5538#64, ripRel := true, seg := none, lock := false, ripWf := by decide }, 7⟩,
   ⟨.lea .q .rdx (fromReg .rsi 0#64), 3⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rcx 0#64)), 3⟩,
   ⟨.mov .q (.mem (fromReg .rdx 0#64)) (.reg .rax), 3⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rcx 8#64)), 4⟩,
   ⟨.mov .q (.mem (fromReg .rdx 8#64)) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rcx 16#64)), 4⟩,
   ⟨.mov .q (.mem (fromReg .rdx 16#64)) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rcx 24#64)), 4⟩,
   ⟨.mov .q (.mem (fromReg .rdx 24#64)) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rcx 32#64)), 4⟩,
   ⟨.mov .q (.mem (fromReg .rdx 32#64)) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rcx 40#64)), 4⟩,
   ⟨.mov .q (.mem (fromReg .rdx 40#64)) (.reg .rax), 4⟩,
   ⟨.lea .q .rcx { base := none, index := none, scale := .s1, disp := 5482#64, ripRel := true, seg := none, lock := false, ripWf := by decide }, 7⟩,
   ⟨.lea .q .rdx (fromReg .rsi 48#64), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rcx 0#64)), 3⟩,
   ⟨.mov .q (.mem (fromReg .rdx 0#64)) (.reg .rax), 3⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rcx 8#64)), 4⟩,
   ⟨.mov .q (.mem (fromReg .rdx 8#64)) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rcx 16#64)), 4⟩,
   ⟨.mov .q (.mem (fromReg .rdx 16#64)) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rcx 24#64)), 4⟩,
   ⟨.mov .q (.mem (fromReg .rdx 24#64)) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rcx 32#64)), 4⟩,
   ⟨.mov .q (.mem (fromReg .rdx 32#64)) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rcx 40#64)), 4⟩,
   ⟨.mov .q (.mem (fromReg .rdx 40#64)) (.reg .rax), 4⟩,
   ⟨.lea .q .rcx (fromReg .rsi 96#64), 4⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.mov .q (.mem (fromReg .rcx 0#64)) (.reg .rax), 3⟩,
   ⟨.lea .q .rcx (fromReg .rcx 8#64), 4⟩,
   ⟨.mov .q (.mem (fromReg .rcx 0#64)) (.reg .rax), 3⟩,
   ⟨.lea .q .rcx (fromReg .rcx 8#64), 4⟩,
   ⟨.mov .q (.mem (fromReg .rcx 0#64)) (.reg .rax), 3⟩,
   ⟨.lea .q .rcx (fromReg .rcx 8#64), 4⟩,
   ⟨.mov .q (.mem (fromReg .rcx 0#64)) (.reg .rax), 3⟩,
   ⟨.lea .q .rcx (fromReg .rcx 8#64), 4⟩,
   ⟨.mov .q (.mem (fromReg .rcx 0#64)) (.reg .rax), 3⟩,
   ⟨.lea .q .rcx (fromReg .rcx 8#64), 4⟩,
   ⟨.mov .q (.mem (fromReg .rcx 0#64)) (.reg .rax), 3⟩,
   ⟨.lea .q .rcx (fromReg .rcx 8#64), 4⟩]

theorem pad_bytes : pad = padOps := by decide +kernel

def padNextOps : List Instr :=
  [⟨.bin .add .q (.reg .r15) (.imm 1#64), 4⟩,
   ⟨.bin .cmp .q (.reg .r15) (.imm 128#64), 7⟩,
   ⟨.jcc .b (-193#64), 6⟩]

theorem padNext_bytes : padNext = padNextOps := by decide +kernel

def rootsArgsOps (adx : Bool) : List Instr :=
  [⟨.lea .q .rdi (fromReg .r12 542720#64), 8⟩,
   ⟨.mov .q (.reg .rsi) (.reg .rdi), 3⟩,
   ⟨.lea .q .rdi { base := none, index := none, scale := .s1, disp := 5173#64, ripRel := true, seg := none, lock := false, ripWf := by decide }, 7⟩]

theorem rootsArgs_bytes (adx : Bool) : rootsArgs adx = rootsArgsOps adx := by cases adx <;> decide +kernel

theorem rootsCall_bytes (adx : Bool) : rootsCall adx = [callAt 387 (rootsDelta adx)] := by cases adx <;> decide +kernel

def fftArgsOps (adx : Bool) : List Instr :=
  [⟨.lea .q .rdi (fromReg .r12 524288#64), 8⟩,
   ⟨.lea .q .rsi { base := none, index := none, scale := .s1, disp := BitVec.ofInt 64 (countDelta adx - 407), ripRel := true, seg := none, lock := false, ripWf := by decide }, 7⟩,
   ⟨.lea .q .rdx (fromReg .r12 542720#64), 8⟩]

theorem fftArgs_bytes (adx : Bool) : fftArgs adx = fftArgsOps adx := by cases adx <;> decide +kernel

theorem fftCall_bytes (adx : Bool) : fftCall adx = [callAt 415 (fftDelta adx)] := by cases adx <;> decide +kernel

def reversalArgsOps (adx : Bool) : List Instr :=
  [⟨.lea .q .rdi (fromReg .r12 524288#64), 8⟩,
   ⟨.lea .q .rsi { base := none, index := none, scale := .s1, disp := BitVec.ofInt 64 (countDelta adx - 435), ripRel := true, seg := none, lock := false, ripWf := by decide }, 7⟩,
   ⟨.lea .q .rdx { base := none, index := none, scale := .s1, disp := BitVec.ofInt 64 (strideDelta adx - 442), ripRel := true, seg := none, lock := false, ripWf := by decide }, 7⟩]

theorem reversalArgs_bytes (adx : Bool) : reversalArgs adx = reversalArgsOps adx := by cases adx <;> decide +kernel

theorem reversalCall_bytes (adx : Bool) : reversalCall adx = [callAt 442 (reversalDelta adx)] := by cases adx <;> decide +kernel

def proofStartOps : List Instr :=
  [⟨.bin .xor .d (.reg .r15) (.reg .r15), 3⟩]

theorem proofStart_bytes : proofStart = proofStartOps := by decide +kernel

def compressArgsOps : List Instr :=
  [⟨.imulr .q .rdi (.reg .r15) (some 144#64), 7⟩,
   ⟨.lea .q .rdi { base := some .r12, index := some .rdi, scale := .s1, disp := 524288#64, ripRel := false, seg := none, lock := false, ripWf := by decide }, 8⟩,
   ⟨.imulr .q .rsi (.reg .r15) (some 48#64), 4⟩,
   ⟨.bin .add .q (.reg .rsi) (.reg .r14), 3⟩]

theorem compressArgs_bytes : compressArgs = compressArgsOps := by decide +kernel

theorem compressCall_bytes (adx : Bool) : compressCall adx = [callAt 472 (compressDelta adx)] := by cases adx <;> decide +kernel

def compressNextOps : List Instr :=
  [⟨.bin .add .q (.reg .r15) (.imm 1#64), 4⟩,
   ⟨.bin .cmp .q (.reg .r15) (.imm 128#64), 7⟩,
   ⟨.jcc .b (-40#64), 2⟩]

theorem compressNext_bytes : compressNext = compressNextOps := by decide +kernel

def leaveOps : List Instr :=
  [⟨.bin .add .q (.reg .rsp) (.imm 8#64), 4⟩,
   ⟨.pop .q (.reg .r15), 2⟩,
   ⟨.pop .q (.reg .r14), 2⟩,
   ⟨.pop .q (.reg .r13), 2⟩,
   ⟨.pop .q (.reg .r12), 2⟩,
   ⟨.pop .q (.reg .rbp), 1⟩,
   ⟨.pop .q (.reg .rbx), 1⟩,
   ⟨.ret, 1⟩]

theorem leave_bytes : leave = leaveOps := by decide +kernel

end Crypto.Kzg.Fk20.X86_64
