import Proofs.BlsAggregate.X86Status

namespace Crypto.BlsAggregate.X86_64

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

open X86
open Crypto.ChaCha20.X86_64 (execute)

theorem exchange_bytes : exchange = [swap] := by decide +kernel

theorem exchange_effect (s : Cpu) (live : s.ms = none) :
    let t := execute exchange s
    t.regs.get .rbp = s.regs.get .rbp ∧ t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧ t.regs.get .r14 = s.regs.get .r15 ∧
    t.regs.get .r15 = s.regs.get .r14 ∧ t.regs.get .rsp = s.regs.get .rsp ∧
    t.mem = s.mem ∧ t.ms = none ∧ t.rip = s.rip + 3#64 := by
  simp (config := {decide := true}) [exchange_bytes,execute,swap_effect,live,
    Regs.get_set_same,Regs.get_set_ne]

theorem exchange_events (s : Cpu) : parentTrace exchange s = [(s.rip,swap,[])] := by
  rw [exchange_bytes];rfl

#print axioms exchange_bytes
#print axioms exchange_effect
#print axioms exchange_events

end Crypto.BlsAggregate.X86_64
