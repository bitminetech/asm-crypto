import Proofs.BlsKeyCacheFill.X86Transfer

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 6500000

namespace Crypto.BlsKeyCacheFill.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect)

theorem validateArgs_bytes : validateArgs =
    [Crypto.Poly1305.X86_64.move .rdi .r14, leaWord .rsi .rsp 0 4] := by decide +kernel

theorem validateArgs_effect (s : Cpu) (live : s.ms = none) :
    let t := execute validateArgs s
    t.regs.get .rdi = s.regs.get .r14 ∧
    t.regs.get .rsi = s.regs.get .rsp ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.mem = s.mem ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.rip = s.rip + 7#64 ∧ t.ms = none := by
  simp (config := {decide := true}) [validateArgs_bytes, Crypto.Poly1305.X86_64.move_effect, execute, lea_word_effect, live,
    Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]

def keyHead := [Crypto.Poly1305.X86_64.move .r8 .rax,leaWord .rcx .r14 0 3,leaWord .rdx .r15 8 4]
def pointHead := [leaWord .rcx .rsp 0 4,leaWord .rdx .r15 56 4]
def gate : List Instr := [⟨.bin .test .q (.reg .r8) (.reg .r8),3⟩,⟨.jcc .ne 185,6⟩]
def storeStatus (v : Val) : List Instr := [⟨.mov .q (.mem (fromReg .r15 0)) (.imm v),7⟩]
def setValid : List Instr := storeStatus 1 ++ [⟨.jmp (.rel 7),2⟩]

theorem store_bytes :
    copyKey = keyHead ++ (List.replicate 6 copyWord).flatten ++ gate ∧
    validEntry = pointHead ++ (List.replicate 12 copyWord).flatten ++ setValid ∧
    invalidEntry = storeStatus 2 ∧
    iterate = [⟨.un .inc .q (.reg .rbp),3⟩,⟨.jmp (.rel (-433)),5⟩] := by decide +kernel

end Crypto.BlsKeyCacheFill.X86_64
