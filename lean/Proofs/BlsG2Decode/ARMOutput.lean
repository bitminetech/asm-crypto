import Proofs.BlsG2Decode.ARMPlatform
import Proofs.BlsG2Decode.ARMReturn
import Proofs.BlsG2Decode.ARMStack
import Proofs.BlsG2Uncompress.ARMOutput
import Proofs.BlsG2Uncompress.PointMemory

set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

namespace Crypto.BlsG2Decode.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG2Uncompress.ARM64 (pointCopyEvents point_observations copy_point)
open Crypto.BlsG2Add.ARM64 (CopyReady CopyDone)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.HMACSHA256 (regionSlice_inside regionSlice_valid)

def outputPoint (s : State) : Region := ⟨s.readReg64 .x1, 288⟩

structure CopyPrepared (initial current : State) : Prop where
  placed : current.sp = initial.sp - 400#64
  destination : current.readReg64 .x20 = (outputPoint initial).base
  stackValid : (stack initial).Valid
  outputValid : (outputPoint initial).Valid
  separated : (outputPoint initial).Disjoint (stack initial)
  readStack : ∀ p, (stack initial).Contains p → current.mem.canRead p 1 = true
  writeOutput : ∀ p, (outputPoint initial).Contains p → current.mem.canWrite p 1 = true

private theorem copy_ready {initial current : State} (facts : CopyPrepared initial current) :
    CopyReady current current.sp (current.readReg64 .x20) 18 := by
  have source : copiedRegion current.sp (2 * 18) = pointSlot initial := by
    rw [facts.placed]
    exact congrArg (fun p => Region.mk p 288) (Core.arm.point_base initial.sp).symm
  have dest : copiedRegion (current.readReg64 .x20) (2 * 18) = outputPoint initial := by
    unfold copiedRegion outputPoint
    rw [facts.destination]
    rfl
  have validSource : (pointSlot initial).Valid :=
    Core.arm.slot_valid initial.sp facts.stackValid .point
  have inSource p (hit : (pointSlot initial).Contains p) : (stack initial).Contains p :=
    Core.arm.inside initial.sp facts.stackValid .point p hit
  refine ⟨source ▸ validSource, dest ▸ facts.outputValid, ?_, ?_, ?_⟩
  · rw [source, dest]
    exact fun p hit => facts.separated p ⟨hit.1, inSource p hit.2⟩
  · intro i
    have read := caller_region_read current.mem (pointSlot initial) validSource
      (fun p hit => facts.readStack p (inSource p hit)) (8 * i.val) 8 (by
        change 8 * i.val + 8 ≤ 288
        have limit := i.isLt
        omega)
    rw [← source] at read
    exact read
  · intro i
    have write := caller_region_write current.mem (outputPoint initial) facts.outputValid
      facts.writeOutput (8 * i.val) 8 (by
        change 8 * i.val + 8 ≤ 288
        have limit := i.isLt
        omega)
    rwa [← facts.destination] at write

structure PointStored (initial before after : State) : Prop where
  output : BlsG2Double.readPoint after.mem (outputPoint initial).base =
    BlsG2Double.readPoint before.mem before.sp
  platform : BlsG2MulNegX.ARM64.Platform before after
  outside : ∀ p, ¬ (outputPoint initial).Contains p → after.mem.cells p = before.mem.cells p
  pc : after.pc = before.pc + 152#64
  stack : after.sp = before.sp
  live : after.status = .Running

theorem copy_output {base : Address} {initial s : State}
    (facts : CopyPrepared initial s) (pc : s.pc = base + 72#64) (live : s.status = .Running)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) :
    ∃ out, LinkedExecution (imageAt base) s (pointCopyEvents s.pc s.sp (outputPoint initial).base) out ∧
      PointStored initial s out := by
  have ready := copy_ready facts
  have shape : BlsG2Uncompress.ARM64.slice 0x218 0x2b0 = pointCopy := BlsG2Uncompress.ARM64.point_copy_shape
  have copied : CopyDone s (runDecoded pointCopy s) s.sp (s.readReg64 .x20) 18 152 :=
    shape ▸ copy_point s ready
  have path := segment fragments.2.2.2.2.2.2.2.1 pc loaded (copied.live.trans live)
  have observations : decodedEvents pointCopy s = pointCopyEvents s.pc s.sp (outputPoint initial).base := by
    rw [← shape, point_observations s ready, facts.destination]
  rw [observations] at path
  refine ⟨_, path, ⟨?_, copy_platform s, ?_, copied.pc, copied.stack, copied.live.trans live⟩⟩
  · rw [← facts.destination, copied.memory, BlsG2Uncompress.copy_point_value]
  · intro p away
    apply copied.outside p
    simpa only [copiedRegion, facts.destination] using away

#print axioms copy_output

end Crypto.BlsG2Decode.ARM64
