import Proofs.P256PointDouble.ARMTrace
import Proofs.P256PointDouble.ARMPlatform
import Proofs.P256PointDouble.ARMBorrowed
import Proofs.P256PointDouble.X86Bounds
import Proofs.P256PointDouble.RISCVBounds
import Proofs.P256PointDouble.RISCVFieldCalls
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.P256.PointDouble.all_reads_initialized,
    ``Crypto.P256.PointDouble.coefficient_residue,
    ``Crypto.P256.PointDouble.add_residue,
    ``Crypto.P256.PointDouble.sub_residue,
    ``Crypto.P256.PointDouble.mul_residue,
    ``Crypto.P256.PointDouble.scheduled_residue,
    ``Crypto.P256.PointDouble.ARM64.calls_linked,
    ``Crypto.P256.PointDouble.ARM64.arguments_linked,
    ``Crypto.P256.PointDouble.ARM64.fixed_control,
    ``Crypto.P256.PointDouble.ARM64.frame_checked,
    ``Crypto.P256.PointDouble.ARM64.setup_effect,
    ``Crypto.P256.PointDouble.ARM64.linked_field_call,
    ``Crypto.P256.PointDouble.ARM64.copied,
    ``Crypto.P256.PointDouble.ARM64.linked_schedule,
    ``Crypto.P256.PointDouble.ARM64.open_frame,
    ``Crypto.P256.PointDouble.ARM64.input_replay,
    ``Crypto.P256.PointDouble.ARM64.execute_arithmetic,
    ``Crypto.P256.PointDouble.ARM64.execute_and_store,
    ``Crypto.P256.PointDouble.ARM64.call_sequence_outside,
    ``Crypto.P256.PointDouble.ARM64.close_frame,
    ``Crypto.P256.PointDouble.ARM64.execute_invocation,
    ``Crypto.P256.PointDouble.ARM64.call_abi,
    ``Crypto.P256.PointDouble.ARM64.execute_borrowed,
    ``Crypto.P256.PointDouble.ARM64.execute_scheduled,
    ``Crypto.P256.PointDouble.ARM64.execute_pair,
    ``Crypto.P256.PointDouble.X86_64.calls_linked,
    ``Crypto.P256.PointDouble.X86_64.arguments_linked,
    ``Crypto.P256.PointDouble.X86_64.prepare,
    ``Crypto.P256.PointDouble.X86_64.entered_effect,
    ``Crypto.P256.PointDouble.X86_64.jump_fetch,
    ``Crypto.P256.PointDouble.X86_64.linked_field_call,
    ``Crypto.P256.PointDouble.X86_64.fixed_control,
    ``Crypto.P256.PointDouble.X86_64.field_step,
    ``Crypto.P256.PointDouble.X86_64.linked_schedule,
    ``Crypto.P256.PointDouble.X86_64.argument_replay,
    ``Crypto.P256.PointDouble.X86_64.call_linked,
    ``Crypto.P256.PointDouble.X86_64.execute_arithmetic,
    ``Crypto.P256.PointDouble.X86_64.wrapper_checked,
    ``Crypto.P256.PointDouble.X86_64.open_frame_effect,
    ``Crypto.P256.PointDouble.X86_64.execute_with_frame_grants,
    ``Crypto.P256.PointDouble.X86_64.execute_borrowed,
    ``Crypto.P256.PointDouble.X86_64.execute_scheduled,
    ``Crypto.P256.PointDouble.X86_64.arithmetic_trace_public,
    ``Crypto.P256.PointDouble.X86_64.restore_slots,
    ``Crypto.P256.PointDouble.X86_64.derive_point_grants,
    ``Crypto.P256.PointDouble.X86_64.execute_from_input,
    ``Crypto.P256.PointDouble.X86_64.execute_invocation,
    ``Crypto.P256.PointDouble.X86_64.execute_pair,
    ``Crypto.P256.PointDouble.X86_64.execute_borrowed_invocation,
    ``Crypto.P256.PointDouble.X86_64.execute_scheduled_invocation,
    ``Crypto.P256.PointDouble.X86_64.invocation_bound,
    ``Crypto.P256.PointDouble.RISCV64.calls_linked,
    ``Crypto.P256.PointDouble.RISCV64.arguments_linked,
    ``Crypto.P256.PointDouble.RISCV64.prepare,
    ``Crypto.P256.PointDouble.RISCV64.entered_replay,
    ``Crypto.P256.PointDouble.RISCV64.linked_field_call,
    ``Crypto.P256.PointDouble.RISCV64.fixed_control,
    ``Crypto.P256.PointDouble.RISCV64.retire_instruction,
    ``Crypto.P256.PointDouble.RISCV64.scheduled_parent_sail,
    ``Crypto.P256.PointDouble.RISCV64.field_step,
    ``Crypto.P256.PointDouble.RISCV64.resources_after,
    ``Crypto.P256.PointDouble.RISCV64.linked_schedule,
    ``Crypto.P256.PointDouble.RISCV64.execute_arithmetic,
    ``Crypto.P256.PointDouble.RISCV64.open_frame_effect,
    ``Crypto.P256.PointDouble.RISCV64.loaded_coordinates,
    ``Crypto.P256.PointDouble.RISCV64.execute_with_frame_grants,
    ``Crypto.P256.PointDouble.RISCV64.Routine.verified,
    ``Crypto.P256.PointDouble.RISCV64.execute_linked_with_frame_grants,
    ``Crypto.P256.PointDouble.RISCV64.Native.scheduled,
    ``Crypto.P256.PointDouble.RISCV64.execute_sail_with_frame_grants,
    ``Crypto.P256.PointDouble.RISCV64.CallSequence.keeps_outside,
    ``Crypto.P256.PointDouble.RISCV64.opened_input_unchanged,
    ``Crypto.P256.PointDouble.RISCV64.slots_restored,
    ``Crypto.P256.PointDouble.RISCV64.arithmetic_trace_public,
    ``Crypto.P256.PointDouble.RISCV64.arithmetic_replay_trace,
    ``Crypto.P256.PointDouble.RISCV64.execute_invocation,
    ``Crypto.P256.PointDouble.RISCV64.execute_pair,
    ``Crypto.P256.PointDouble.RISCV64.execute_borrowed,
    ``Crypto.P256.PointDouble.RISCV64.execute_sail,
    ``Crypto.P256.PointDouble.RISCV64.invocation_bound]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
