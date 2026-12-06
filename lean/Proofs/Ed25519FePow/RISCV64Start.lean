import Proofs.Ed25519FePow.RISCV64Contract
import Proofs.RISCV64.Generated.SailEd25519FePowEntryDecode

namespace Crypto.Ed25519.FePow.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase borrowedSegmentFromPermissions powerSetAccumulator snapshotCode)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64

private theorem snapshot_pc (s : CPU) : (execute (snapshotCode 10#5 0 4) s).pc = s.pc + 24#64 := by
  change s.pc + 4#64 + 2#64 + 4#64 + 2#64 + 4#64 + 2#64 + 4#64 + 2#64 = _
  simp only [BitVec.add_assoc]
  rfl

private theorem seed_control (s : CPU) :
    (execute powerSetAccumulator s).pc = s.pc + 14#64 ∧
      (execute powerSetAccumulator s).reg 9#5 = 254#64 := by
  simp (config := {decide := true}) [powerSetAccumulator, execute, Op.step, Crypto.SHA512Block.RISCV64.scalar,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    Crypto.RISCV64.Width.store, CPU.reg, CPU.put, CPU.advance, CPU.write, BitVec.add_assoc]

private theorem arguments_control (s : CPU) :
    let next := execute powerArguments s
    next.pc = s.pc + 4#64 ∧ next.reg 8#5 = s.reg 12#5 ∧ next.reg 18#5 = s.reg 11#5 := by
  simp (config := {decide := true}) [powerArguments, execute, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.reg, CPU.put,
    CPU.advance, BitVec.add_assoc]

theorem entry_position (s : CPU) :
    (powerEntered s).pc = s.pc + 70#64 ∧ (powerEntered s).reg 9#5 = 254#64 := by
  let saved := powerSaved s
  let moved := powerSnapshotStart s
  let copied := execute (snapshotCode 10#5 0 4) moved
  rw [setup_shape]
  have snap := seed_control copied
  refine ⟨?_, snap.2⟩
  rw [snap.1, snapshot_pc, show moved.pc = _ from (arguments_control saved).1,
    show saved.pc = _ from (caller_enter_execution s 64).2.1]
  simp only [BitVec.add_assoc]
  rfl

theorem entry_operands (s : CPU) :
    (powerEntered s).reg 2#5 = reservedStack s 64 ∧
      (powerEntered s).reg 8#5 = s.reg 12#5 ∧ (powerEntered s).reg 18#5 = s.reg 11#5 := by
  let saved := powerSaved s
  let moved := powerSnapshotStart s
  let copied := execute (snapshotCode 10#5 0 4) moved
  have regs (r : Crypto.RISCV64.Reg) : saved.reg r = (s.put 2#5 (reservedStack s 64)).reg r := by
    unfold saved powerSaved CPU.reg
    rw [(caller_enter_execution s 64).1]
  have sp : moved.reg 2#5 = reservedStack s 64 := by
    rw [show moved.reg 2#5 = saved.reg 2#5 from execute_keeps_register powerArguments saved _ (by decide +kernel), regs]
    simp
  have dst : moved.reg 8#5 = s.reg 12#5 := by
    rw [show moved.reg 8#5 = _ from (arguments_control saved).2.1, regs]
    simp [CPU.reg, CPU.put]
  have table : moved.reg 18#5 = s.reg 11#5 := by
    rw [show moved.reg 18#5 = _ from (arguments_control saved).2.2, regs]
    simp [CPU.reg, CPU.put]
  rw [setup_shape]
  have keep (r : Crypto.RISCV64.Reg)
      (copy : (snapshotCode 10#5 0 4).all (fun op => !(op.target == some r)) = true)
      (seed : powerSetAccumulator.all (fun op => !(op.target == some r)) = true) :
      (execute powerSetAccumulator copied).reg r = moved.reg r :=
    (execute_keeps_register powerSetAccumulator copied r seed).trans
      (execute_keeps_register (snapshotCode 10#5 0 4) moved r copy)
  exact ⟨(keep 2#5 (by decide +kernel) (by decide +kernel)).trans sp,
    (keep 8#5 (by decide +kernel) (by decide +kernel)).trans dst,
    (keep 18#5 (by decide +kernel) (by decide +kernel)).trans table⟩

theorem entry_run {base : Addr} (call : Invocation base) :
    BorrowedPhase (scope base call.cpu).protected call.cpu (powerEntered call.cpu) := by
  apply borrowedSegmentFromPermissions (entry_from_memory call.entryMemory)
    (by decide +kernel) (by decide +kernel) _ call.permissions
  intro m n profile index
  apply ed25519fepowentryDecodeAtStarts m profile
  rw [← Option.some.inj ed25519fepowentryDecodeStartsComplete]
  exact List.mem_range.mpr index

theorem loop_start {base : Addr} (call : Invocation base)
    (run : BorrowedPhase (scope base call.cpu).protected call.cpu (powerEntered call.cpu)) :
    LoopStart base (reservedStack call.cpu 64) (call.cpu.reg 11#5) (powerEntered call.cpu) := by
  let s := call.cpu
  have pos := entry_position s
  have operands := entry_operands s
  obtain ⟨_, trace⟩ := run
  have sp : (stackRegion s).base + 64#64 = reservedStack s 64 := stack_pointer s 64 176 (by decide)
  have work : (stackRegion s).base = reservedStack s 64 - 64#64 := by
    rw [← sp, BitVec.add_sub_cancel]
  have acc : (stackRegion s).base + 96#64 = reservedStack s 64 + 32#64 := by
    rw [← sp, BitVec.add_assoc]
    rfl
  have scratch := call.stack.slice 0 64 (by decide) (by decide) (by decide)
  have input := call.stack.slice 64 32 (by decide) (by decide) (by decide)
  have accumulator := call.stack.slice 96 32 (by decide) (by decide) (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, work] at scratch
  rw [sp] at input
  rw [acc] at accumulator
  exact ⟨⟨call.text.native trace, call.multiplier.native trace, call.even,
      scratch.copy trace.permissions trace.keepsRead, accumulator.copy trace.permissions trace.keepsRead,
      input.copy trace.permissions trace.keepsRead, fun j =>
        ⟨(call.exponentWords j).ram, (call.exponentWords j).aligned,
          trace.keepsRead _ _ (call.exponentWords j).read⟩⟩,
    pos.1.trans (congrArg (· + 70#64) call.entry), operands.1, operands.2.2, pos.2⟩

end Crypto.Ed25519.FePow.RISCV64
