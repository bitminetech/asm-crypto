import Proofs.Poly1305.X86AeadGatePath

namespace Crypto.Poly1305.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)

def aeadSaveCounter : Instr := ⟨.mov .d (.mem (fromReg .rsp 128#64)) (.imm 0#64), 11⟩

def aeadBlockArgs : List Instr :=
  [move .rdi .rbx, aeadSaveCounter, leaWord .rsi .rsp 128#64 8,
   move .rdx .rbp, leaWord .rcx .rsp 0#64 4]

def aeadInitArgs : List Instr := [leaWord .rsi .rsp 64#64 5, leaWord .rdi .rsp 0#64 4]

def aeadXorCounter : Instr := ⟨.mov .d (.mem (fromReg .rsp 128#64)) (.imm 1#64), 11⟩

def sealCipherArgs : List Instr :=
  [move .rdi .rbx, move .rsi .rbp, aeadXorCounter, leaWord .rdx .rsp 128#64 8,
   loadWord .rcx .r12 8#64 5, addReg .rcx .r12, saveWord .rsp 136#64 .r15 8, leaWord .r8 .rsp 136#64 8,
   leaWord .r9 .r14 24#64 4]

def openCipherArgs : List Instr :=
  [move .rdi .rbx, move .rsi .rbp, aeadXorCounter, leaWord .rdx .rsp 128#64 8,
   loadWord .rcx .rsp 160#64 8, saveWord .rsp 136#64 .r15 8, leaWord .r8 .rsp 136#64 8,
   leaWord .r9 .r14 24#64 4]

def sealCipherRecord : List Instr := [leaWord .rax .r14 24#64 4, saveWord .rsp 160#64 .rax 8]
def openCipherRecord : List Instr := [loadWord .rax .r12 8#64 5, addReg .rax .r12, saveWord .rsp 160#64 .rax 8]

def aeadControlArgs : List Instr :=
  [saveWord .rsp 0#64 .rdx 4, storeImmediate .rsp 8#64 1#64 9, leaWord .rdx .rsp 0#64 4]

def aeadAadArgs : List Instr :=
  [leaWord .rdi .rsp 64#64 5, loadWord .rsi .r13 8#64 4, addReg .rsi .r13,
   loadWord .rdx .r13 16#64 4] ++ aeadControlArgs

def aeadDataArgs : List Instr :=
  [leaWord .rdi .rsp 64#64 5, loadWord .rsi .rsp 160#64 8, move .rdx .r15] ++ aeadControlArgs

def aeadLengthsArgs : List Instr :=
  [loadWord .rax .r13 16#64 4, saveWord .rsp 128#64 .rax 8,
   move .rax .r15, saveWord .rsp 136#64 .rax 8, leaWord .rdi .rsp 64#64 5,
   leaWord .rsi .rsp 128#64 8, storeImmediate .rsp 0#64 16#64 8,
   storeImmediate .rsp 8#64 1#64 9, leaWord .rdx .rsp 0#64 4]

def aeadEmitArgs : List Instr := [leaWord .rdi .rsp 64#64 5, leaWord .rsi .rsp 144#64 8]

def sealOutput : List Instr :=
  [⟨.lea .q .rcx {base := some .r14, index := some .r15, disp := 24#64}, 5⟩,
   loadWord .rax .rsp 144#64 8, saveWord .rcx 0#64 .rax 3,
   loadWord .rax .rsp 152#64 8, saveWord .rcx 8#64 .rax 4,
   storeImmediate .r14 8#64 24#64 8, leaWord .rax .r15 16#64 4,
   saveWord .r14 16#64 .rax 4, immediate .rax 0#64]

def openOutput : List Instr :=
  [storeImmediate .r14 8#64 24#64 8, saveWord .r14 16#64 .r15 4, immediate .rax 0#64]

def verifyTag : List Instr :=
  [loadWord .rcx .rsp 160#64 8, addReg .rcx .r15, loadWord .rax .rsp 144#64 8,
   ⟨.bin .xor .q (.reg .rax) (.mem (fromReg .rcx 0#64)), 3⟩, loadWord .rdx .rsp 152#64 8,
   ⟨.bin .xor .q (.reg .rdx) (.mem (fromReg .rcx 8#64)), 4⟩, ⟨.bin .or .q (.reg .rax) (.reg .rdx), 3⟩,
   immediate .rax 6#64, ⟨.jcc .ne 75#64, 2⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 18000000 in
theorem fragments_checked :
    checkFragment encryptInstructions 0x40 aeadBlockArgs = true ∧
    checkFragment decryptInstructions 0x4f aeadBlockArgs = true ∧
    checkFragment encryptInstructions 0x62 aeadInitArgs = true ∧
    checkFragment decryptInstructions 0x71 aeadInitArgs = true ∧
    checkFragment encryptInstructions 0x70 sealCipherArgs = true ∧
    checkFragment decryptInstructions 0x157 openCipherArgs = true ∧
    checkFragment encryptInstructions 0xaa sealCipherRecord = true ∧
    checkFragment decryptInstructions 0x7f openCipherRecord = true ∧
    checkFragment encryptInstructions 0xb6 aeadAadArgs = true ∧
    checkFragment decryptInstructions 0x8f aeadAadArgs = true ∧
    checkFragment encryptInstructions 0xdc aeadDataArgs = true ∧
    checkFragment decryptInstructions 0xb5 aeadDataArgs = true ∧
    checkFragment encryptInstructions 0x102 aeadLengthsArgs = true ∧
    checkFragment decryptInstructions 0xdb aeadLengthsArgs = true ∧
    checkFragment encryptInstructions 0x140 aeadEmitArgs = true ∧
    checkFragment decryptInstructions 0x119 aeadEmitArgs = true ∧
    checkFragment encryptInstructions 0x152 sealOutput = true ∧
    checkFragment decryptInstructions 0x191 openOutput = true ∧
    checkFragment decryptInstructions 0x12b verifyTag = true := by decide +kernel


theorem aead_init_args_effect (s : Cpu) (live : s.ms = none) :
    let out := execute aeadInitArgs s
    out.rip = s.rip + 9#64 ∧ out.mem = s.mem ∧ out.ms = none ∧
    out.regs = (s.regs.set .rsi (s.regs.get .rsp + 64#64)).set .rdi (s.regs.get .rsp) := by
  simp only [aeadInitArgs, execute, List.foldl_cons, List.foldl_nil]
  rw [lea_word_effect _ _ _ _ _ live, lea_word_effect _ _ _ _ _ (by exact live)]
  simp [Regs.get_set_ne, BitVec.add_assoc, live]

private theorem counter_zero (s : Cpu) (live : s.ms = none) :
    step aeadSaveCounter s = {s with
      mem := s.mem.writeSize .d (s.regs.get .rsp + 128#64) 0#64
      rip := s.rip + 11#64} := by
  have running : s.stopped = false := by simp [Cpu.stopped, live]
  simp [aeadSaveCounter, step, running, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.writeMem, Cpu.setRip, Cpu.getReg, Ea.addr, Ea.offset, fromReg, Value.trunc, BitVec.add_comm]

theorem aead_block_args_effect (s : Cpu) (live : s.ms = none) :
    let out := execute aeadBlockArgs s
    out.rip = s.rip + 29#64 ∧ out.mem = s.mem.writeSize .d (s.regs.get .rsp + 128#64) 0#64 ∧
    out.ms = none ∧
    out.regs = (((s.regs.set .rdi (s.regs.get .rbx)).set .rsi (s.regs.get .rsp + 128#64)).set
      .rdx (s.regs.get .rbp)).set .rcx (s.regs.get .rsp) := by
  simp only [aeadBlockArgs, execute, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) [move_effect, counter_zero, lea_word_effect, live,
    Regs.get_set_ne, BitVec.add_assoc]

end Crypto.Poly1305.X86_64
