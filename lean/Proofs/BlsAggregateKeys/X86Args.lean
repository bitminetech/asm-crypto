import Proofs.BlsAggregateKeys.X86Gate

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 6500000

namespace Crypto.BlsAggregateKeys.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect)

theorem validateArgs_bytes : validateArgs =
    [Crypto.Poly1305.X86_64.move .rdi .r12, leaWord .rsi .rsp 144 8] := by decide +kernel

theorem validateArgs_effect (s : Cpu) (live : s.ms = none) :
    let t := execute validateArgs s
    t.regs.get .rdi = s.regs.get .r12 ∧
    t.regs.get .rsi = s.regs.get .rsp + 144#64 ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.mem = s.mem ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.rip = s.rip + 11#64 ∧ t.ms = none := by
  simp (config := {decide := true}) [validateArgs_bytes, Crypto.Poly1305.X86_64.move_effect, execute, lea_word_effect, live,
    Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]

theorem addArgs_bytes : addArgs =
    [leaWord .rdi .rsp 0 4, leaWord .rsi .rsp 144 8, leaWord .rdx .rsp 288 8] := by decide +kernel

theorem addArgs_effect (s : Cpu) (live : s.ms = none) :
    let t := execute addArgs s
    t.regs.get .rdi = s.regs.get .rsp ∧
    t.regs.get .rsi = s.regs.get .rsp + 144#64 ∧
    t.regs.get .rdx = s.regs.get .rsp + 288#64 ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.mem = s.mem ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.rip = s.rip + 20#64 ∧ t.ms = none := by
  simp (config := {decide := true}) [addArgs_bytes, execute, lea_word_effect, live,
    Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]

end Crypto.BlsAggregateKeys.X86_64
