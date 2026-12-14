import Proofs.Secp256k1ModPow.ARMEnterReady

namespace Crypto.Secp256k1.ModPow.ARM64
open Crypto.P256.ModPow (referenceValue encodeMont initial)

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

namespace Invocation

variable {base : Word} (c : Invocation base)

def loopStart : Arm64.State := initializeState (opened c.cpu)

def loopEnd : Arm64.State := runRounds 256 c.loopStart

theorem entered_exact : runDecoded enter c.cpu = c.loopStart := by
  unfold loopStart initializeState opened copyBase copyInitial
  rw [enter_shape]
  simp only [run_append]

theorem initialized : InitResult (opened c.cpu) c.loopStart := initial_ready _ c.open_operands

theorem loop_begin_pc : c.loopStart.pc = base + 96#64 := by
  rw [c.initialized.initialized.pc, c.open_frame.pc, c.pc, BitVec.add_assoc]
  rfl

theorem loop_result : RoundsResult c.loopStart c.loopEnd := by
  have pre := c.initialized
  have coprime := pre.ready.modulo.coprime_radix
  have exponentBound : exponentValue c.loopStart < 2 ^ 256 := (readLimbs c.loopStart.mem (c.loopStart.readReg64 .x20)).value_lt
  have first := initial (tableValue c.loopStart) (baseValue c.loopStart) (exponentValue c.loopStart) exponentBound
  have seed : accValue c.loopStart = referenceValue (tableValue c.loopStart) (baseValue c.loopStart)
      (exponentValue c.loopStart / 2 ^ 256) := by
    rw [first, pre.accumulator, pre.table]
  exact rounds_effect 256 c.loopStart (by decide) (by decide) pre.ready coprime pre.initialized.index seed

theorem loop_end_pc : c.loopEnd.pc = base + 184#64 := by
  rw [c.loop_result.pc, c.loop_begin_pc, BitVec.add_assoc]
  rfl

theorem loop_value : accValue c.loopEnd = referenceValue (modulusValue c.cpu) (originalBase c.cpu) (exponentInput c.cpu) := by
  rw [c.loop_result.value, c.initialized.table, c.initialized.base, c.initialized.exponent,
    c.original_table_after_save, c.original_base_after_save, c.original_exp_after_save]

theorem loop_stack : c.loopEnd.sp = c.cpu.sp - 192#64 :=
  c.loop_result.stack.trans (c.initialized.initialized.stack.trans c.open_frame.stack)

theorem loop_status : c.loopEnd.status = .Running :=
  c.loop_result.status.trans (c.initialized.initialized.status.trans (c.open_frame.status.trans c.alive))

theorem loop_dest : c.loopEnd.readReg64 .x19 = c.cpu.readReg64 .x3 :=
  c.loop_result.result.trans (c.initialized.initialized.result.trans c.open_frame.result)

end Invocation

end Crypto.Secp256k1.ModPow.ARM64
