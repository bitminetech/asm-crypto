import Proofs.KzgQuotientInDomain.X86Fragments

namespace Crypto.Kzg.QuotientInDomain.X86_64
open Crypto.Kzg.QuotientInDomain.Image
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
   ⟨.mov .q (.reg .rbx) (.reg .r8), 3⟩,
   ⟨.mov .q (.reg .rbp) (.reg .rdi), 3⟩,
   ⟨.mov .q (.reg .r12) (.reg .rsi), 3⟩,
   ⟨.mov .q (.reg .r13) (.reg .rdx), 3⟩,
   ⟨.mov .q (.reg .r14) (.reg .rcx), 3⟩,
   ⟨.lea .q .r15 (fromReg .r14 131072#64), 7⟩,
   ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩]

theorem setup_bytes : setup = setupOps := by decide +kernel

theorem domainCall_bytes (adx : Bool) : domainCall adx = [callAt 39 (domainDelta adx)] := by cases adx <;> decide +kernel

def startOps : List Instr :=
  [⟨.mov .q (.mem (fromReg .rsp 32#64)) (.imm 0#64), 9⟩]

theorem start_bytes : start = startOps := by decide +kernel

def subArgsOps : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 32#64)), 5⟩,
   ⟨.shift .shl .q (.reg .rax) (.imm8 5#8), 4⟩,
   ⟨.lea .q .rsi { base := some .r14, index := some .rax, scale := .s1, disp := 0#64, ripRel := false, seg := none, lock := false, ripWf := by decide }, 4⟩,
   ⟨.lea .q .rdx (fromReg .rsp 0#64), 4⟩,
   ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩]

theorem subArgs_bytes : subArgs = subArgsOps := by decide +kernel

theorem subCall_bytes (adx : Bool) : subCall adx = [callAt 73 (subDelta adx)] := by cases adx <;> decide +kernel

def mulArgsOps : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 32#64)), 5⟩,
   ⟨.shift .shl .q (.reg .rax) (.imm8 5#8), 4⟩,
   ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩,
   ⟨.lea .q .rsi (fromReg .rsp 0#64), 4⟩,
   ⟨.lea .q .rdx { base := some .r15, index := some .rax, scale := .s1, disp := 0#64, ripRel := false, seg := none, lock := false, ripWf := by decide }, 4⟩]

theorem mulArgs_bytes : mulArgs = mulArgsOps := by decide +kernel

theorem mulCall_bytes (adx : Bool) : mulCall adx = [callAt 98 (mulDelta adx)] := by cases adx <;> decide +kernel

def nextOps : List Instr :=
  [⟨.mov .q (.reg .rcx) (.mem (fromReg .rsp 32#64)), 5⟩,
   ⟨.bin .add .q (.reg .rcx) (.imm 1#64), 4⟩,
   ⟨.mov .q (.mem (fromReg .rsp 32#64)) (.reg .rcx), 5⟩,
   ⟨.bin .cmp .q (.reg .rcx) (.imm 4096#64), 7⟩,
   ⟨.jcc .b (-73#64), 2⟩]

theorem next_bytes : next = nextOps := by decide +kernel

def batchArgsOps : List Instr :=
  [⟨.lea .q .rdx (fromReg .r14 262144#64), 7⟩,
   ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩,
   ⟨.lea .q .rsi { base := none, index := none, scale := .s1, disp := 11713#64, ripRel := true, seg := none, lock := false, ripWf := by decide }, 7⟩]

theorem batchArgs_bytes (adx : Bool) : batchArgs adx = batchArgsOps := by cases adx <;> decide +kernel

theorem batchCall_bytes (adx : Bool) : batchCall adx = [callAt 143 (batchDelta adx)] := by cases adx <;> decide +kernel

def clearOps : List Instr :=
  [⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.mov .q (.mem (fromReg .rbx 0#64)) (.reg .rax), 3⟩,
   ⟨.mov .q (.mem (fromReg .rbx 8#64)) (.reg .rax), 4⟩,
   ⟨.mov .q (.mem (fromReg .rbx 16#64)) (.reg .rax), 4⟩,
   ⟨.mov .q (.mem (fromReg .rbx 24#64)) (.reg .rax), 4⟩,
   ⟨.mov .q (.mem (fromReg .rsp 32#64)) (.imm 0#64), 9⟩]

theorem clear_bytes : clear = clearOps := by decide +kernel

def diffArgsOps : List Instr :=
  [⟨.mov .q (.reg .rdi) (.mem (fromReg .rsp 32#64)), 5⟩,
   ⟨.shift .shl .q (.reg .rdi) (.imm8 5#8), 4⟩,
   ⟨.bin .add .q (.reg .rdi) (.reg .r12), 3⟩,
   ⟨.lea .q .rdx (fromReg .rsp 0#64), 4⟩,
   ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩]

theorem diffArgs_bytes : diffArgs = diffArgsOps := by decide +kernel

theorem diffCall_bytes (adx : Bool) : diffCall adx = [callAt 193 (subDelta adx)] := by cases adx <;> decide +kernel

def scaleArgsOps : List Instr :=
  [⟨.mov .q (.reg .rsi) (.mem (fromReg .rsp 32#64)), 5⟩,
   ⟨.shift .shl .q (.reg .rsi) (.imm8 5#8), 4⟩,
   ⟨.bin .add .q (.reg .rsi) (.reg .r14), 3⟩,
   ⟨.lea .q .rdi (fromReg .rsp 0#64), 4⟩,
   ⟨.lea .q .rdx (fromReg .rsp 40#64), 5⟩]

theorem scaleArgs_bytes : scaleArgs = scaleArgsOps := by decide +kernel

theorem scaleCall_bytes (adx : Bool) : scaleCall adx = [callAt 219 (mulDelta adx)] := by cases adx <;> decide +kernel

def weightArgsOps : List Instr :=
  [⟨.mov .q (.reg .rsi) (.mem (fromReg .rsp 32#64)), 5⟩,
   ⟨.shift .shl .q (.reg .rsi) (.imm8 5#8), 4⟩,
   ⟨.lea .q .rsi { base := some .r14, index := some .rsi, scale := .s1, disp := 262144#64, ripRel := false, seg := none, lock := false, ripWf := by decide }, 8⟩,
   ⟨.lea .q .rdi (fromReg .rsp 40#64), 5⟩,
   ⟨.lea .q .rdx (fromReg .rsp 0#64), 4⟩]

theorem weightArgs_bytes : weightArgs = weightArgsOps := by decide +kernel

theorem weightCall_bytes (adx : Bool) : weightCall adx = [callAt 250 (mulDelta adx)] := by cases adx <;> decide +kernel

def addArgsOps : List Instr :=
  [⟨.lea .q .rdi (fromReg .rbx 0#64), 3⟩,
   ⟨.lea .q .rsi (fromReg .rsp 0#64), 4⟩,
   ⟨.lea .q .rdx (fromReg .rsp 40#64), 5⟩]

theorem addArgs_bytes : addArgs = addArgsOps := by decide +kernel

theorem addCall_bytes (adx : Bool) : addCall adx = [callAt 267 (addDelta adx)] := by cases adx <;> decide +kernel

def copyOps : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 40#64)), 5⟩,
   ⟨.mov .q (.mem (fromReg .rbx 0#64)) (.reg .rax), 3⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 48#64)), 5⟩,
   ⟨.mov .q (.mem (fromReg .rbx 8#64)) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 56#64)), 5⟩,
   ⟨.mov .q (.mem (fromReg .rbx 16#64)) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 64#64)), 5⟩,
   ⟨.mov .q (.mem (fromReg .rbx 24#64)) (.reg .rax), 4⟩]

theorem copy_bytes : copy = copyOps := by decide +kernel

def advanceOps : List Instr :=
  [⟨.mov .q (.reg .rcx) (.mem (fromReg .rsp 32#64)), 5⟩,
   ⟨.bin .add .q (.reg .rcx) (.imm 1#64), 4⟩,
   ⟨.mov .q (.mem (fromReg .rsp 32#64)) (.reg .rcx), 5⟩,
   ⟨.bin .cmp .q (.reg .rcx) (.imm 4096#64), 7⟩,
   ⟨.jcc .b (-160#64), 6⟩]

theorem advance_bytes : advance = advanceOps := by decide +kernel

def finishOps : List Instr :=
  [⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.bin .add .q (.reg .rsp) (.imm 72#64), 4⟩,
   ⟨.pop .q (.reg .r15), 2⟩,
   ⟨.pop .q (.reg .r14), 2⟩,
   ⟨.pop .q (.reg .r13), 2⟩,
   ⟨.pop .q (.reg .r12), 2⟩,
   ⟨.pop .q (.reg .rbp), 1⟩,
   ⟨.pop .q (.reg .rbx), 1⟩,
   ⟨.ret, 1⟩]

theorem finish_bytes : finish = finishOps := by decide +kernel

end Crypto.Kzg.QuotientInDomain.X86_64
