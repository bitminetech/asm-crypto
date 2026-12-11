import Proofs.BlsG1Decode.ARMImage
import Proofs.BlsG1InSubgroup.ARMEqual

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Decode.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg restore_linked_path)
open Crypto.BlsG1Mul.ARM64.Standard (view_point)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsG1Add.ARM64 (boolWord)
open Crypto.HMACSHA256.ARM64 (savedRegister)

abbrev SubgroupInvocation := BlsG1InSubgroup.ARM64.Call

structure SubgroupFinished (entry out : State) : Prop where
  reply : out.mem.read64 (entry.readReg64 .x1) =
    boolWord (BlsG1InSubgroup.reference (BlsG1Double.readPoint entry.mem (entry.readReg64 .x0)))
  status : out.readReg64 .x0 = 0#64
  returned : out.pc = entry.readReg64 .lr
  stack : out.sp = entry.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = entry.readReg64 (savedRegister i.val)
  frame : ∀ p, ¬ (BlsG1InSubgroup.ARM64.resultRegion entry).Contains p →
    ¬ (BlsG1InSubgroup.ARM64.fullStack entry).Contains p → out.mem.cells p = entry.mem.cells p

private theorem restore_subgroup {base : Address} (c : SubgroupInvocation (subgroupBase base))
    {small : State} {events}
    (native : LinkedExecution (BlsG1InSubgroup.ARM64.wrapperImageAt (subgroupBase base))
      c.localCPU events small)
    (result : BlsG1InSubgroup.ARM64.SerialResult c.localCPU small) :
    ∃ out, LinkedExecution (imageAt base) c.cpu events out ∧ SubgroupFinished c.cpu out := by
  obtain ⟨full, path, restricted, frame⟩ := restore_linked_path native c.cpu rfl
  rw [restricted] at result
  have reply := result.reply
  change (view (BlsG1InSubgroup.ARM64.scopeAt (subgroupBase base) c.cpu) full).mem.read64
      (c.cpu.readReg64 .x1) =
    boolWord (BlsG1InSubgroup.reference (BlsG1Double.readPoint c.localCPU.mem (c.cpu.readReg64 .x0))) at reply
  rw [view_mem, restricted_read64] at reply
  rw [show c.localCPU.mem = (view (BlsG1InSubgroup.ARM64.scopeAt (subgroupBase base) c.cpu) c.cpu).mem
    from rfl, view_point] at reply
  exact ⟨full, embed_subgroup path, ⟨reply, result.status, result.pc, result.stack, result.live,
    result.saved, fun p noResult noStack => frame p (fun held => held.elim noResult noStack)⟩⟩

theorem paired_subgroup {base : Address} (a b : SubgroupInvocation (subgroupBase base))
    (same : BlsG1InSubgroup.ARM64.SamePublic a.cpu b.cpu) :
    ∃ outA outB events, events.length = BlsG1InSubgroup.ARM64.reboundCount ∧
      LinkedExecution (imageAt base) a.cpu events outA ∧
      LinkedExecution (imageAt base) b.cpu events outB ∧
      SubgroupFinished a.cpu outA ∧ SubgroupFinished b.cpu outB := by
  obtain ⟨_, _, events, count, pathA, pathB, resultA, resultB⟩ :=
    BlsG1InSubgroup.ARM64.rebound_serial a.invocation b.invocation
      same.stack same.input same.output same.link
  obtain ⟨outA, runA, finishedA⟩ := restore_subgroup a pathA resultA
  obtain ⟨outB, runB, finishedB⟩ := restore_subgroup b pathB resultB
  exact ⟨outA, outB, events, count, runA, runB, finishedA, finishedB⟩

end Crypto.BlsG1Decode.ARM64
