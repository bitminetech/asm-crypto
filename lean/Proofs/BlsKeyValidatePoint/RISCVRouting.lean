import Proofs.BlsKeyValidatePoint.RISCVParserCall

set_option maxRecDepth 22000
set_option maxHeartbeats 3000000

namespace Crypto.BlsKeyValidatePoint.RISCV64

open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree ScalarBoard ScheduledCode RAMWindow)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.P256.ModAdd.RISCV64.Linked (Loaded checkFragment)
open Crypto.BlsKeyValidatePoint.Image (riscvInstructions)
open Crypto.BlsFp12Conjugate (slice)
open Crypto.BlsG1Uncompress.RISCV64 (insn)
open Crypto.BlsFp6Mul.RISCV64 (move)

attribute [local irreducible] riscvInstructions

structure SubgroupEntered (base : Addr) (initial u reached : CPU) : Prop where
  pc : reached.pc = subgroupBase base
  link : reached.reg 1#5 = base + 76#64
  stack : reached.reg 2#5 = u.reg 2#5
  point : reached.reg 10#5 = (pointSlot initial).base
  flag : reached.reg 11#5 = (flagSlot initial).base
  output : reached.reg 18#5 = u.reg 18#5

theorem parser_branch {base : Addr} {s : CPU} (pc : s.pc = base + 38#64) :
    (runDecoded [parserGuard] s).pc = base + (if s.reg 10#5 = 0#64 then 40#64 else 138#64) ∧
    (runDecoded [parserGuard] s).regs = s.regs ∧ (runDecoded [parserGuard] s).mem = s.mem := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  by_cases eq : s.reg 10#5 = 0#64 <;>
    simp [parserGuard, insn, Crypto.Poly1305.RISCV64.scalar, runDecoded, Op.step,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken, zero, Crypto.RISCV64.CPU.advance,
      pc, eq, BitVec.add_assoc]

theorem subgroup_launch {base : Addr} {initial s : CPU} (pc : s.pc = base + 68#64)
    (sp : s.reg 2#5 = initial.reg 2#5 - 272#64) :
    SubgroupEntered base initial s (runDecoded subgroupLaunch s) ∧
      (runDecoded subgroupLaunch s).mem = s.mem := by
  let prep := runDecoded subgroupArgs s
  have args : prep.pc = base + 72#64 ∧
      prep.reg 2#5 = s.reg 2#5 ∧ prep.reg 10#5 = s.reg 2#5 ∧
      prep.reg 11#5 = s.reg 2#5 + 144#64 ∧ prep.reg 18#5 = s.reg 18#5 ∧ prep.mem = s.mem := by
    simp (config := {decide := true}) [prep, subgroupArgs, move, insn, Crypto.Poly1305.RISCV64.scalar, runDecoded, Op.step,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_advance, Crypto.RISCV64.pc_advance,
      Crypto.RISCV64.reg_put, Crypto.RISCV64.pc_put, Crypto.RISCV64.memory_advance, Crypto.RISCV64.memory_put,
      show s.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero s, pc, BitVec.add_assoc]
  have call := BlsG1InSubgroup.RISCV64.call_effect prep base (-11392) 72 args.1
  have unchanged : (runDecoded [subgroupCall] prep).reg 18#5 = prep.reg 18#5 := by
    apply Crypto.AES128CTR.RISCV64.run_keeps_register
    decide +kernel
  rw [subgroupLaunch, Crypto.AES128CTR.RISCV64.run_append]
  refine ⟨⟨call.1, call.2.1, call.2.2.1.trans args.2.1, ?_, ?_,
    unchanged.trans args.2.2.2.2.1⟩, call.2.2.2.2.2.2.trans args.2.2.2.2.2⟩
  · refine call.2.2.2.1.trans (args.2.2.1.trans ?_)
    rw [sp]
    unfold pointSlot slice fullStack
    dsimp only
    bv_omega
  · refine call.2.2.2.2.1.trans (args.2.2.2.1.trans ?_)
    rw [sp]
    unfold flagSlot slice fullStack
    dsimp only
    bv_omega

theorem subgroup_branch {base : Addr} {s : CPU} (pc : s.pc = base + 76#64) :
    let flag := s.mem.read64 (s.reg 2#5 + 144#64)
    let u := runDecoded [subgroupFlag, subgroupGuard] s
    u.pc = base + (if flag = 0#64 then 138#64 else 82#64) ∧
      u.reg 2#5 = s.reg 2#5 ∧ u.reg 18#5 = s.reg 18#5 ∧ u.mem = s.mem := by
  simp (config := {decide := true}) [subgroupFlag, subgroupGuard, insn, Crypto.Poly1305.RISCV64.scalar, runDecoded, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken, Crypto.RISCV64.Width.load,
    Crypto.RISCV64.reg_zero, Crypto.RISCV64.reg_put, Crypto.RISCV64.CPU.advance, pc]
  all_goals split <;> simp_all [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, BitVec.add_assoc]

#print axioms parser_branch
#print axioms subgroup_launch
#print axioms subgroup_branch

end Crypto.BlsKeyValidatePoint.RISCV64
