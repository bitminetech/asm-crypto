import Proofs.BlsKeyValidatePoint.ARMImage
import Proofs.BlsG1InSubgroup.ARMEqual

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsKeyValidatePoint.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG1Add.ARM64 (boolWord)
open Crypto.HMACSHA256.ARM64 (savedRegister)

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

theorem paired_subgroup_full {base : Address} {a b : State}
    (left : BlsG1InSubgroup.ARM64.InitialResources (subgroupBase base) a)
    (right : BlsG1InSubgroup.ARM64.InitialResources (subgroupBase base) b)
    (same : BlsG1InSubgroup.ARM64.SamePublic a b) :
    ∃ outA outB events, events.length = BlsG1InSubgroup.ARM64.reboundCount ∧
      LinkedExecution (imageAt base) a events outA ∧
      LinkedExecution (imageAt base) b events outB ∧
      SubgroupFinished a outA ∧ SubgroupFinished b outB := by
  obtain ⟨u, v, events, count, pathA, pathB, resultA, resultB⟩ :=
    BlsG1InSubgroup.ARM64.rebound_serial left right same.stack same.input same.output same.link
  have result {initial out : State} (r : BlsG1InSubgroup.ARM64.SerialResult initial out) :
      SubgroupFinished initial out :=
    ⟨r.reply, r.status, r.pc, r.stack, r.live, r.saved, fun p noResult noStack => r.frame p noStack noResult⟩
  exact ⟨u, v, events, count, embed_subgroup pathA, embed_subgroup pathB, result resultA, result resultB⟩

end Crypto.BlsKeyValidatePoint.ARM64
