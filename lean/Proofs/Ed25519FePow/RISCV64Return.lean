import Proofs.Ed25519FePow.RISCV64Exit
import Proofs.Ed25519PublicKey.RISCV64PointReturnABI
import Proofs.Ed25519PublicKey.ARM64PointSlotGeometry

namespace Crypto.Ed25519.FePow.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.ARM64.Imported (address_delta caller_region_contains_offset caller_outside_delta)
open Crypto.Ed25519.PublicKey.ARM64 (shifted_delta)
open Crypto.Ed25519.PublicKey.RISCV64 (PointCoreABI SavedCallerReturn callReturn_abi fieldAt
  powerLoop_outside powerOutputCode powerReturnCode output_prefix powerSetAccumulator_words powerSetAccumulator
  powerLoop powerOutputStorage snapshotCode snapshotBase snapshot_effect_bounded BorrowedPhase)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.Poly1305.RISCV64
open EthLib.Base.ByteOrder (ofLE)

private theorem saved_address (s : CPU) (i : Fin 13) (j : Fin 8) :
    savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val =
      reservedStack s 64 + BitVec.ofNat 64 (64 + 8 * i.val + j.val) := by
  have save : savedBase s = reservedStack s 64 + 64#64 := by
    change s.reg 2#5 - 112#64 = _
    rw [← stack_pointer s 128 112 (by decide)]
    have address : (stackRegion s).base + 64#64 = reservedStack s 64 := stack_pointer s 64 176 (by decide)
    rw [← address, BitVec.add_assoc]
    rfl
  rw [save, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc]
  rw [BitVec.add_assoc (64#64)]

private theorem save_gaps (s : CPU) (i : Fin 13) (j : Fin 8) :
    let p := savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    32 ≤ (p - reservedStack s 64).toNat ∧ 32 ≤ (p - (reservedStack s 64 + 32#64)).toNat ∧
      64 ≤ (p - (reservedStack s 64 - 64#64)).toNat := by
  have offsets : ∀ i : Fin 13, ∀ j : Fin 8,
      32 ≤ (BitVec.ofNat 64 (64 + 8 * i.val + j.val)).toNat ∧
      32 ≤ (BitVec.ofNat 64 (64 + 8 * i.val + j.val) - 32#64).toNat ∧
      64 ≤ (BitVec.ofNat 64 (64 + 8 * i.val + j.val) - (-64#64)).toNat := by decide +kernel
  dsimp only
  rw [saved_address s i j, address_delta, BitVec.sub_eq_add_neg (reservedStack s 64) 64#64,
    shifted_delta, shifted_delta]
  exact offsets i j

attribute [local irreducible] powerLoop powerComputed powerEntered

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem entered_saved_cell {base : Addr} (call : Invocation base) (i : Fin 13) (j : Fin 8) :
    let s := call.cpu
    let p := savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    (powerEntered s).mem.cells p = (powerSaved s).mem.cells p := by
  let s := call.cpu
  let start := powerSnapshotStart s
  let copied := execute (snapshotCode 10#5 0 4) start
  let p := savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
  have gap := save_gaps s i j
  have snapshot := snapshot_effect_bounded start 10#5 (by decide) 0 4 (input_separation call).locals
  have copiedSP : copied.reg 2#5 = reservedStack s 64 :=
    (snapshot.preserved 2#5 (by decide)).trans (snapshot_stack s)
  have localSP : snapshotBase start 0 = reservedStack s 64 := by simp [snapshotBase, start, snapshot_stack]
  have b : copied.mem.cells p = start.mem.cells p := by
    rw [show copied.mem = _ from snapshot.memory, localSP]
    exact writeWords_outside _ _ _ _ _ gap.1
  have c : (execute powerSetAccumulator copied).mem.cells p = copied.mem.cells p := by
    rw [powerSetAccumulator_words, copiedSP]
    exact writeWords_outside _ _ _ _ _ gap.2.1
  have shape : (powerEntered s).mem.cells p = (execute powerSetAccumulator copied).mem.cells p :=
    congrArg (fun state : CPU => state.mem.cells p) (setup_shape s)
  have memory : start.mem = (powerSaved s).mem := arguments_memory (powerSaved s)
  exact shape.trans (c.trans (b.trans (congrArg (fun m : Arm64.Memory => m.cells p) memory)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem return_slots {base : Addr} (call : Invocation base) (run : Powered call) :
    SavedCallerReturn call.cpu (powerCopied (powerComputed call.cpu)) := by
  let s := call.cpu
  let last := powerComputed s
  let copied := execute powerOutputCode last
  have access := accumulator_copy_apart call run
  have rounds := (round_inputs call).round
  have geometry := entry_operands s
  have savedCell (i : Fin 13) (j : Fin 8) :
      let p := savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
      (powerCopied last).mem.cells p = (powerSaved s).mem.cells p := by
    let p := savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    have gap := save_gaps s i j
    have before := entered_saved_cell call i j
    have loop : last.mem.cells p = (powerEntered s).mem.cells p := by
      have shape : last = powerLoop (powerEntered s) 255 := by unfold last powerComputed; rfl
      have kept := powerLoop_outside (powerEntered s) 255 p rounds
        (by rw [geometry.1]; exact gap.2.1) (by rw [geometry.1]; exact gap.2.2)
      exact (congrArg (fun state : CPU => state.mem.cells p) shape).trans kept
    have stack : (stackRegion s).Contains p := by
      unfold p
      rw [show savedBase s = (stackRegion s).base + 128#64 from (stack_pointer s 128 112 (by decide)).symm,
        BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ call.stack.ram.noWrap _ (by
        change 128 + (8 * i.val + j.val) < 240
        have := i.isLt
        have := j.isLt
        omega)
    have outside : 32 ≤ (p - last.reg 8#5).toNat := by
      rw [run.destination]
      exact caller_outside_delta (outputRegion s) call.outputRAM.noWrap p
        (fun hit => call.stackOutput p ⟨stack, hit⟩)
    have shape : powerCopied last = execute [successStatus] copied := by
      simp only [powerCopied, execute_append, copied]
    have memory : (powerCopied last).mem = copied.mem := (congrArg CPU.mem shape).trans (successCode copied).1
    change (powerCopied last).mem.cells p = _
    rw [memory, show copied.mem = _ from (output_prefix last access 4 (by decide)).1]
    have kept := writeWords_outside last.mem (last.reg 8#5) (powerOutputStorage last) 4 p outside
    exact kept.trans (loop.trans before)
  refine ⟨call.returnEven, ?_⟩
  intro i
  have preserved : (powerCopied last).mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) =
      (powerSaved s).mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) :=
    read64_eq_of_cells _ (savedCell i)
  exact preserved.trans (caller_enter_saved s 64 i)

structure CompleteRun {base : Addr} (call : Invocation base) where
  abi : PointCoreABI call.cpu (powerReturned (powerComputed call.cpu))
  value : RepresentsPower (fieldAt call.cpu (call.cpu.reg 10#5)) (fieldAt call.cpu (call.cpu.reg 11#5))
    (fieldAt (powerReturned (powerComputed call.cpu)) (call.cpu.reg 12#5))
  status : (powerReturned (powerComputed call.cpu)).reg 10#5 = 0#64
  trace : BorrowedPhase (scope base call.cpu).protected call.cpu (powerReturned (powerComputed call.cpu))

set_option maxRecDepth 8192 in
noncomputable def complete_run {base : Addr} (call : Invocation base) : CompleteRun call := by
  let s := call.cpu
  let run := run_power call
  let last := powerComputed s
  let copied := execute powerOutputCode last
  have access := accumulator_copy_apart call run
  have copyShape : powerCopied last = execute [successStatus] copied := by simp [powerCopied, execute_append, copied]
  have stack : (powerCopied last).reg 2#5 = reservedStack s 64 := by
    rw [copyShape]
    exact (execute_keeps_register [successStatus] _ _ (by decide +kernel)).trans
      (((output_prefix last access 4 (by decide)).2 2#5 (by decide)).trans run.stack)
  have abi := callReturn_abi s (powerCopied last) 64 stack (return_slots call run)
  have result := returned_reference s call.exponentFits (round_inputs call) access run.destination
  exact ⟨abi, result.1, result.2, run.path.trans (exit_run call run)⟩

end Crypto.Ed25519.FePow.RISCV64
