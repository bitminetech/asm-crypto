import Proofs.KzgProofImpl.X86Fragments

namespace Crypto.Kzg.ProofImpl.X86_64
open Crypto.Kzg.ProofImpl.Image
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
   ⟨.bin .sub .q (.reg .rsp) (.imm 8#64), 4⟩,
   ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩,
   ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩,
   ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩,
   ⟨.mov .q (.reg .r13) (.reg .rcx), 3⟩,
   ⟨.mov .q (.reg .r14) (.reg .r8), 3⟩,
   ⟨.mov .q (.reg .r15) (.reg .r9), 3⟩,
   ⟨.mov .q (.reg .rcx) (.reg .r15), 3⟩,
   ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩,
   ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩,
   ⟨.lea .q .rdx (fromReg .r13 655360#64), 7⟩,
   ⟨.mov .q (.mem (fromReg .rdx 0#64)) (.imm 393216#64), 7⟩]

theorem setup_bytes : setup = setupOps := by decide +kernel

theorem evaluateCall_bytes (adx : Bool) : evaluateCall adx = [callAt 55 (evaluateDelta adx)] := by cases adx <;> decide +kernel

def domainArgsOps : List Instr :=
  [⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩]

theorem domainArgs_bytes : domainArgs = domainArgsOps := by decide +kernel

theorem domainCall_bytes (adx : Bool) : domainCall adx = [callAt 63 (domainDelta adx)] := by cases adx <;> decide +kernel

def startOps : List Instr :=
  [⟨.mov .q (.mem (fromReg .rsp 0#64)) (.imm 0#64), 8⟩]

theorem start_bytes : start = startOps := by decide +kernel

def shiftArgsOps : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 0#64)), 4⟩,
   ⟨.shift .shl .q (.reg .rax) (.imm8 5#8), 4⟩,
   ⟨.lea .q .rdi { base := some .rbp, index := some .rax, scale := .s1, disp := 0#64, ripRel := false, seg := none, lock := false, ripWf := by decide }, 5⟩,
   ⟨.mov .q (.reg .rsi) (.reg .r15), 3⟩,
   ⟨.lea .q .rdx { base := some .r13, index := some .rax, scale := .s1, disp := 131072#64, ripRel := false, seg := none, lock := false, ripWf := by decide }, 8⟩]

theorem shiftArgs_bytes : shiftArgs = shiftArgsOps := by decide +kernel

theorem shiftCall_bytes (adx : Bool) : shiftCall adx = [callAt 100 (subDelta adx)] := by cases adx <;> decide +kernel

def denArgsOps : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 0#64)), 4⟩,
   ⟨.shift .shl .q (.reg .rax) (.imm8 5#8), 4⟩,
   ⟨.lea .q .rdi { base := some .r13, index := some .rax, scale := .s1, disp := 0#64, ripRel := false, seg := none, lock := false, ripWf := by decide }, 5⟩,
   ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩,
   ⟨.lea .q .rdx { base := some .r13, index := some .rax, scale := .s1, disp := 262144#64, ripRel := false, seg := none, lock := false, ripWf := by decide }, 8⟩]

theorem denArgs_bytes : denArgs = denArgsOps := by decide +kernel

theorem denCall_bytes (adx : Bool) : denCall adx = [callAt 129 (subDelta adx)] := by cases adx <;> decide +kernel

def nextOps : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 0#64)), 4⟩,
   ⟨.bin .add .q (.reg .rax) (.imm 1#64), 4⟩,
   ⟨.mov .q (.mem (fromReg .rsp 0#64)) (.reg .rax), 4⟩,
   ⟨.bin .cmp .q (.reg .rax) (.imm 4096#64), 6⟩,
   ⟨.jcc .b (-78#64), 2⟩]

theorem next_bytes : next = nextOps := by decide +kernel

def batchArgsOps : List Instr :=
  [⟨.lea .q .rdx (fromReg .r13 393216#64), 7⟩,
   ⟨.lea .q .rdi (fromReg .r13 262144#64), 7⟩,
   ⟨.lea .q .rsi { base := none, index := none, scale := .s1, disp := 11265#64, ripRel := true, seg := none, lock := false, ripWf := by decide }, 7⟩]

theorem batchArgs_bytes (adx : Bool) : batchArgs adx = batchArgsOps := by cases adx <;> decide +kernel

theorem batchCall_bytes (adx : Bool) : batchCall adx = [callAt 175 (batchDelta adx)] := by cases adx <;> decide +kernel

def rewindOps : List Instr :=
  [⟨.mov .q (.mem (fromReg .rsp 0#64)) (.imm 0#64), 8⟩]

theorem rewind_bytes : rewind = rewindOps := by decide +kernel

def probeOps : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 0#64)), 4⟩,
   ⟨.shift .shl .q (.reg .rax) (.imm8 5#8), 4⟩,
   ⟨.lea .q .rsi { base := some .r13, index := some .rax, scale := .s1, disp := 262144#64, ripRel := false, seg := none, lock := false, ripWf := by decide }, 8⟩,
   ⟨.lea .q .rcx (fromReg .rsi 0#64), 3⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.bin .or .q (.reg .rax) (.mem (fromReg .rcx 0#64)), 3⟩,
   ⟨.lea .q .rcx (fromReg .rcx 8#64), 4⟩,
   ⟨.bin .or .q (.reg .rax) (.mem (fromReg .rcx 0#64)), 3⟩,
   ⟨.lea .q .rcx (fromReg .rcx 8#64), 4⟩,
   ⟨.bin .or .q (.reg .rax) (.mem (fromReg .rcx 0#64)), 3⟩,
   ⟨.lea .q .rcx (fromReg .rcx 8#64), 4⟩,
   ⟨.bin .or .q (.reg .rax) (.mem (fromReg .rcx 0#64)), 3⟩,
   ⟨.lea .q .rcx (fromReg .rcx 8#64), 4⟩,
   ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩,
   ⟨.jcc .ne 48#64, 2⟩]

theorem probe_bytes : probe = probeOps := by decide +kernel

def hitArgsOps : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 0#64)), 4⟩,
   ⟨.shift .shl .q (.reg .rax) (.imm8 5#8), 4⟩,
   ⟨.lea .q .r8 { base := some .r13, index := some .rax, scale := .s1, disp := 524288#64, ripRel := false, seg := none, lock := false, ripWf := by decide }, 8⟩,
   ⟨.lea .q .rdi { base := some .r13, index := some .rax, scale := .s1, disp := 0#64, ripRel := false, seg := none, lock := false, ripWf := by decide }, 5⟩,
   ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩,
   ⟨.mov .q (.reg .rdx) (.reg .r15), 3⟩,
   ⟨.lea .q .rcx (fromReg .r13 655360#64), 7⟩,
   ⟨.mov .q (.mem (fromReg .rcx 0#64)) (.imm 393216#64), 7⟩]

theorem hitArgs_bytes : hitArgs = hitArgsOps := by decide +kernel

theorem hitCall_bytes (adx : Bool) : hitCall adx = [callAt 283 (quotientDelta adx)] := by cases adx <;> decide +kernel

def skipOps : List Instr :=
  [⟨.jmp (.rel 37#64), 2⟩]

theorem skip_bytes : skip = skipOps := by decide +kernel

def scaleArgsOps : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 0#64)), 4⟩,
   ⟨.shift .shl .q (.reg .rax) (.imm8 5#8), 4⟩,
   ⟨.lea .q .rdx { base := some .r13, index := some .rax, scale := .s1, disp := 524288#64, ripRel := false, seg := none, lock := false, ripWf := by decide }, 8⟩,
   ⟨.lea .q .rdi { base := some .r13, index := some .rax, scale := .s1, disp := 131072#64, ripRel := false, seg := none, lock := false, ripWf := by decide }, 8⟩,
   ⟨.lea .q .rsi { base := some .r13, index := some .rax, scale := .s1, disp := 393216#64, ripRel := false, seg := none, lock := false, ripWf := by decide }, 8⟩]

theorem scaleArgs_bytes : scaleArgs = scaleArgsOps := by decide +kernel

theorem scaleCall_bytes (adx : Bool) : scaleCall adx = [callAt 322 (mulDelta adx)] := by cases adx <;> decide +kernel

def advanceOps : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 0#64)), 4⟩,
   ⟨.bin .add .q (.reg .rax) (.imm 1#64), 4⟩,
   ⟨.mov .q (.mem (fromReg .rsp 0#64)) (.reg .rax), 4⟩,
   ⟨.bin .cmp .q (.reg .rax) (.imm 4096#64), 6⟩,
   ⟨.jcc .b (-163#64), 6⟩]

theorem advance_bytes : advance = advanceOps := by decide +kernel

def linearArgsOps : List Instr :=
  [⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩,
   ⟨.lea .q .rsi (fromReg .rbx 0#64), 3⟩,
   ⟨.lea .q .rdx (fromReg .r13 524288#64), 7⟩,
   ⟨.mov .d (.reg .rcx) (.imm 4096#64), 5⟩,
   ⟨.lea .q .r8 (fromReg .r13 655360#64), 7⟩,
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

theorem linearCall_bytes (adx : Bool) : linearCall adx = [callAt 413 (lincombDelta adx)] := by cases adx <;> decide +kernel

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

end Crypto.Kzg.ProofImpl.X86_64
