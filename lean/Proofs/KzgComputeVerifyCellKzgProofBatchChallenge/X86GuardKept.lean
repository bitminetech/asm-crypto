import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Capacity

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)

structure GuardKept (s u : Cpu) : Prop where
  memory : u.mem = s.mem
  stack : u.regs.get .rsp = s.regs.get .rsp
  live : u.ms = none
  commitments : u.regs.get .rbx = s.regs.get .rbx
  commitmentIndices : u.regs.get .rbp = s.regs.get .rbp
  cellIndices : u.regs.get .r12 = s.regs.get .r12
  cells : u.regs.get .r13 = s.regs.get .r13
  proofs : u.regs.get .r14 = s.regs.get .r14
  dest : u.regs.get .r15 = s.regs.get .r15

theorem guard_kept (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 453#64) = true) :
    GuardKept s (guardRun s) := by
  rw [guardRun,enter_bytes,capacity_bytes]
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [enterOps,capacityOps,List.drop_succ_cons,List.drop_zero,List.cons_append,List.nil_append,
    execute,List.foldl_cons,List.foldl_nil]
  rw [step_jcc _ _ (by simp (config := {decide := true}) [step,Cpu.stopped,live,
      Cpu.setFlags,Cpu.setRip,Cpu.setReg,Cpu.writeOperand,Flags.shiftCount])
    (fun _ => by simpa (config := {decide := true}) [step,Cpu.stopped,live,Op.lockIllegal,
      Cpu.setFlags,Cpu.setRip,Cpu.setReg,Cpu.writeOperand,wellFormed2,Operand.isMem,Flags.shiftCount,
      BitVec.add_assoc] using target)]
  constructor <;> simp (config := {decide := true}) [step,Cpu.stopped,live,
    Cpu.readOperand,Cpu.getReg,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,
    Flags.shiftCount,Value.writeView,full,
    Regs.get_set_same,Regs.get_set_ne,BitVec.add_assoc,Flags.addResult,Ea.addr,Ea.offset,
    fromReg,Cpu.readMem,Value.trunc,Size.mask]

#print axioms guard_kept
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
