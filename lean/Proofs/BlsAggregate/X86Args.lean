import Proofs.BlsAggregate.X86Capture

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 6500000

namespace Crypto.BlsAggregate.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect)

theorem parseArgs_bytes : parseArgs =
    [Crypto.Poly1305.X86_64.move .rdi .r12, leaWord .rsi .rsp 288 8] := by decide +kernel

theorem parseArgs_effect (s : Cpu) (live : s.ms = none) :
    let t := execute parseArgs s
    t.regs.get .rdi = s.regs.get .r12 ∧
    t.regs.get .rsi = s.regs.get .rsp + 288#64 ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.mem = s.mem ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.rip = s.rip + 11#64 ∧ t.ms = none := by
  simp (config := {decide := true}) [parseArgs_bytes, Crypto.Poly1305.X86_64.move_effect, execute, lea_word_effect, live,
    Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]

theorem addArgs_bytes : addArgs =
    [leaWord .rdi .r14 0 3, leaWord .rsi .rsp 288 8, leaWord .rdx .r15 0 3] := by decide +kernel

theorem addArgs_effect (s : Cpu) (live : s.ms = none) :
    let t := execute addArgs s
    t.regs.get .rdi = s.regs.get .r14 ∧
    t.regs.get .rsi = s.regs.get .rsp + 288#64 ∧
    t.regs.get .rdx = s.regs.get .r15 ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.mem = s.mem ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.rip = s.rip + 14#64 ∧ t.ms = none := by
  simp (config := {decide := true}) [addArgs_bytes, execute, lea_word_effect, live,
    Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]

theorem compressArgs_bytes : compressArgs =
    [leaWord .rdi .r14 0 3, leaWord .rsi .rbp 0 4] := by decide +kernel

theorem compressArgs_effect (s : Cpu) (live : s.ms = none) :
    let t := execute compressArgs s
    t.regs.get .rdi = s.regs.get .r14 ∧
    t.regs.get .rsi = s.regs.get .rbp ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.mem = s.mem ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.rip = s.rip + 7#64 ∧ t.ms = none := by
  simp (config := {decide := true}) [compressArgs_bytes, execute, lea_word_effect, live,
    Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]

#print axioms parseArgs_bytes
#print axioms parseArgs_effect
#print axioms addArgs_bytes
#print axioms addArgs_effect
#print axioms compressArgs_bytes
#print axioms compressArgs_effect

end Crypto.BlsAggregate.X86_64
