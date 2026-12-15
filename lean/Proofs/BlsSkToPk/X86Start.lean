import Proofs.BlsSkToPk.X86Setup

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 6500000

namespace Crypto.BlsSkToPk.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord)

theorem generator_start (s : Cpu) (live : s.ms = none) :
    let t := execute generatorSetup s
    t.regs.get .rcx = s.rip + 39276#64 ∧ t.regs.get .rdx = s.regs.get .rsp + 32#64 ∧
    t.mem = s.mem ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.rip = s.rip + 16#64 ∧
    t.ms = none ∧ t.regs.get .rbp = s.regs.get .rbp := by
  simp (config := {decide := true}) [generator_setup_bytes, leaWord, execute, step, Op.lockIllegal,
    Operand.locked, Cpu.stopped, live, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Value.writeView_q,
    Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, fromReg, Scale.toVal] <;> bv_omega

theorem one_start (s : Cpu) (live : s.ms = none) :
    let t := execute oneSetup s
    t.regs.get .rcx = s.rip + 38660#64 ∧ t.regs.get .rdx = s.regs.get .rsp + 128#64 ∧
    t.mem = s.mem ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.rip = s.rip + 15#64 ∧
    t.ms = none ∧ t.regs.get .rbp = s.regs.get .rbp := by
  simp (config := {decide := true}) [one_setup_bytes, leaWord, execute, step, Op.lockIllegal,
    Operand.locked, Cpu.stopped, live, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Value.writeView_q,
    Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, fromReg, Scale.toVal] <;> bv_omega

end Crypto.BlsSkToPk.X86_64
