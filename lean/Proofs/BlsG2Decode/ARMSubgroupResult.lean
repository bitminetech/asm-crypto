import Proofs.BlsG2Decode.ARMImage
import Proofs.BlsG2InSubgroup.ARMComplete
import Proofs.BlsG2InSubgroup.ARMOriginal
import Proofs.BlsFp12Mul.ARMViewReplay

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG2Decode.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.BlsG2InSubgroup (bit test)
open Crypto.BlsG2InSubgroup.ARM64 (Resources Complete Same clipped scopeAt inputPoint
  loc flagRegion stepsBound native_pair)
open Crypto.BlsG2Mul.ARM64 (read_view)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_sp restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.BlsG2MulNegX.ARM64 (Platform)

structure SubgroupFinished (entry out : State) : Prop where
  reply : out.mem.read64 (entry.readReg64 .x1) =
    bit (test (BlsG2Double.decode (BlsG2Double.readPoint entry.mem (entry.readReg64 .x0))))
  status : out.readReg64 .x0 = 0#64
  returned : out.pc = entry.readReg64 .lr
  stack : out.sp = entry.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = entry.readReg64 (savedRegister i.val)
  platform : Platform entry out
  frame : ∀ p, ¬ (flagRegion entry).Contains p → ¬ (BlsG2InSubgroup.ARM64.stack entry).Contains p →
    out.mem.cells p = entry.mem.cells p

theorem restore_subgroup {base : Address} (call : Resources (subgroupBase base))
    {small : State} {events : List InstructionObservation}
    (result : Complete (clipped call) small events) :
    ∃ out, LinkedExecution (imageAt base) call.cpu events out ∧ SubgroupFinished call.cpu out := by
  have initial : (clipped call).cpu = view (scopeAt (subgroupBase base) call.cpu) call.cpu := rfl
  obtain ⟨out, path, endpoint, frame⟩ := restore_linked_path result.path call.cpu initial
  have value : out.mem.read64 (call.cpu.readReg64 .x1) = bit (test (inputPoint call.cpu)) := by
    have expected := result.value
    rw [endpoint, initial] at expected
    simpa only [inputPoint, loc, read_view, view_mem, view_reg, view_sp, restricted_read64] using expected
  rw [endpoint] at result
  exact ⟨out, embed_subgroup path, ⟨value, result.status, result.caller.returns, result.caller.stack,
    result.caller.live, result.caller.saved,
    ⟨result.platform.regs, result.platform.vectors, result.platform.fpsr, result.platform.threadPointer⟩,
    fun p flag stack =>
      frame p (fun both => both.elim stack flag)⟩⟩

theorem paired_subgroup_full {base : Address} (left right : Resources (subgroupBase base))
    (same : Same left.cpu right.cpu) :
    ∃ outA outB events, events.length ≤ stepsBound ∧
      LinkedExecution (imageAt base) left.cpu events outA ∧
      LinkedExecution (imageAt base) right.cpu events outB ∧
      SubgroupFinished left.cpu outA ∧ SubgroupFinished right.cpu outB := by
  have publics : Same (clipped left).cpu (clipped right).cpu :=
    ⟨same.stack, same.src, same.flag, same.link⟩
  obtain ⟨_, _, es, count, a, b⟩ := native_pair _ _ publics
  obtain ⟨u, pathA, resultA⟩ := restore_subgroup left a
  obtain ⟨v, pathB, resultB⟩ := restore_subgroup right b
  exact ⟨u, v, es, count, pathA, pathB, resultA, resultB⟩

#print axioms restore_subgroup
#print axioms paired_subgroup_full

end Crypto.BlsG2Decode.ARM64
