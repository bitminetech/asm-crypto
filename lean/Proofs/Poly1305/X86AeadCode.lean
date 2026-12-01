import Proofs.Poly1305.X86AeadGatePath

namespace Crypto.Poly1305.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)

def leaWord (dst base : GPR) (offset : Word) (len : Nat) : Instr :=
  ⟨.lea .q dst (fromReg base offset), len⟩

def saveWord (base : GPR) (offset : Word) (src : GPR) (len : Nat) : Instr :=
  ⟨.mov .q (.mem (fromReg base offset)) (.reg src), len⟩

def storeImmediate (base : GPR) (offset imm : Word) (len : Nat) : Instr :=
  ⟨.mov .q (.mem (fromReg base offset)) (.imm imm), len⟩

def aeadBlockArgs : List Instr :=
  [move .rdi .rbx, ⟨.bin .xor .d (.reg .rsi) (.reg .rsi), 2⟩,
   move .rdx .rbp, leaWord .rcx .rsp 0#64 4]

def aeadInitArgs : List Instr := [leaWord .rdi .rsp 64#64 5, leaWord .rsi .rsp 0#64 4]

def sealCipherArgs : List Instr :=
  [move .rdi .rbx, move .rsi .rbp, immediate .rdx 1#64,
   loadWord .rcx .r12 8#64 5, addReg .rcx .r12, leaWord .r8 .r14 24#64 4, move .r9 .r15]

def openCipherArgs : List Instr :=
  [move .rdi .rbx, move .rsi .rbp, immediate .rdx 1#64,
   loadWord .rcx .rsp 160#64 8, leaWord .r8 .r14 24#64 4, move .r9 .r15]

def sealCipherRecord : List Instr := [leaWord .rax .r14 24#64 4, saveWord .rsp 160#64 .rax 8]
def openCipherRecord : List Instr := [loadWord .rax .r12 8#64 5, addReg .rax .r12, saveWord .rsp 160#64 .rax 8]

def aeadAadArgs : List Instr :=
  [leaWord .rdi .rsp 64#64 5, loadWord .rsi .r13 8#64 4, addReg .rsi .r13,
   loadWord .rdx .r13 16#64 4, immediate .rcx 1#64]

def aeadDataArgs : List Instr :=
  [leaWord .rdi .rsp 64#64 5, loadWord .rsi .rsp 160#64 8, move .rdx .r15, immediate .rcx 1#64]

def aeadLengthsArgs : List Instr :=
  [loadWord .rax .r13 16#64 4, saveWord .rsp 128#64 .rax 8,
   move .rax .r15, saveWord .rsp 136#64 .rax 8, leaWord .rdi .rsp 64#64 5,
   leaWord .rsi .rsp 128#64 8, immediate .rdx 16#64, immediate .rcx 1#64]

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
   immediate .rax 6#64, ⟨.jcc .ne 48#64, 2⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 18000000 in
theorem fragments_checked :
    checkFragment encryptInstructions 0x40 aeadBlockArgs = true ∧
    checkFragment decryptInstructions 0x4f aeadBlockArgs = true ∧
    checkFragment encryptInstructions 0x51 aeadInitArgs = true ∧
    checkFragment decryptInstructions 0x60 aeadInitArgs = true ∧
    checkFragment encryptInstructions 0x5f sealCipherArgs = true ∧
    checkFragment decryptInstructions 0x123 openCipherArgs = true ∧
    checkFragment encryptInstructions 0x7e sealCipherRecord = true ∧
    checkFragment decryptInstructions 0x6e openCipherRecord = true ∧
    checkFragment encryptInstructions 0x8a aeadAadArgs = true ∧
    checkFragment decryptInstructions 0x7e aeadAadArgs = true ∧
    checkFragment encryptInstructions 0xa4 aeadDataArgs = true ∧
    checkFragment decryptInstructions 0x98 aeadDataArgs = true ∧
    checkFragment encryptInstructions 0xbe aeadLengthsArgs = true ∧
    checkFragment decryptInstructions 0xb2 aeadLengthsArgs = true ∧
    checkFragment encryptInstructions 0xf1 aeadEmitArgs = true ∧
    checkFragment decryptInstructions 0xe5 aeadEmitArgs = true ∧
    checkFragment encryptInstructions 0x103 sealOutput = true ∧
    checkFragment decryptInstructions 0x142 openOutput = true ∧
    checkFragment decryptInstructions 0xf7 verifyTag = true := by decide +kernel

theorem lea_word_effect (s : Cpu) (dst base : GPR) (offset : Word) (len : Nat) (live : s.ms = none) :
    step (leaWord dst base offset len) s =
      {s with regs := s.regs.set dst (s.regs.get base + offset), rip := s.rip + BitVec.ofNat 64 len} := by
  rw [leaWord, step_lea _ _ _ live]
  all_goals simp [fromReg, Ea.offset, Value.writeView_q, BitVec.add_comm]

theorem aead_init_args_effect (s : Cpu) (live : s.ms = none) :
    let out := execute aeadInitArgs s
    out.rip = s.rip + 9#64 ∧ out.mem = s.mem ∧ out.ms = none ∧
    out.regs = (s.regs.set .rdi (s.regs.get .rsp + 64#64)).set .rsi (s.regs.get .rsp) := by
  simp only [aeadInitArgs, execute, List.foldl_cons, List.foldl_nil]
  rw [lea_word_effect _ _ _ _ _ live, lea_word_effect _ _ _ _ _ (by exact live)]
  simp [Regs.get_set_ne, BitVec.add_assoc, live]

private theorem counter_zero (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rsi) (.reg .rsi), 2⟩ s = { s with
      regs := s.regs.set .rsi 0#64
      rip := s.rip + 2#64
      flags := Flags.logic .d 0#64 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1} } := by
  rw [step_xor_reg_reg _ _ _ live]
  simp [Value.trunc, Value.writeView, Size.mask]

theorem aead_block_args_effect (s : Cpu) (live : s.ms = none) :
    let out := execute aeadBlockArgs s
    out.rip = s.rip + 12#64 ∧ out.mem = s.mem ∧ out.ms = none ∧
    out.regs = (((s.regs.set .rdi (s.regs.get .rbx)).set .rsi 0#64).set .rdx (s.regs.get .rbp)).set
      .rcx (s.regs.get .rsp) := by
  simp only [aeadBlockArgs, execute, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) [move_effect, counter_zero, lea_word_effect, live,
    Regs.get_set_ne, BitVec.add_assoc]

end Crypto.Poly1305.X86_64
