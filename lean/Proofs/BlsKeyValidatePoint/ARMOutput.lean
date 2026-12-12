import Proofs.BlsKeyValidatePoint.ARMReturn
import Proofs.BlsKeyValidatePoint.ARMStack
import Proofs.BlsG1Uncompress.ARMFiniteStore

set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

namespace Crypto.BlsKeyValidatePoint.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG1Uncompress.ARM64 (pointCopy pointCopyEvents point_copy_shape point_observations copy_point copied_words48)
open Crypto.BlsG2Add.ARM64 (CopyReady CopyDone)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.HMACSHA256 (regionSlice_inside regionSlice_valid)

def outputPoint (s : State) : Region := ⟨s.readReg64 .x1, 144⟩

structure CopyPrepared (initial current : State) : Prop where
  placed : current.sp = initial.sp - 256#64
  destination : current.readReg64 .x20 = (outputPoint initial).base
  stackValid : (stack initial).Valid
  outputValid : (outputPoint initial).Valid
  separated : (outputPoint initial).Disjoint (stack initial)
  readStack : ∀ p, (stack initial).Contains p → current.mem.canRead p 1 = true
  writeOutput : ∀ p, (outputPoint initial).Contains p → current.mem.canWrite p 1 = true

private theorem copy_ready {initial current : State} (facts : CopyPrepared initial current) :
    CopyReady current current.sp (current.readReg64 .x20) 9 := by
  have source : copiedRegion current.sp (2 * 9) = pointSlot initial := by
    unfold copiedRegion pointSlot stack Crypto.HMACSHA256.regionSlice
    congr 1
    rw [facts.placed]
    bv_omega
  have dest : copiedRegion (current.readReg64 .x20) (2 * 9) = outputPoint initial := by
    unfold copiedRegion outputPoint
    rw [facts.destination]
    rfl
  have validSource : (pointSlot initial).Valid :=
    regionSlice_valid _ _ _ facts.stackValid (by change 2384 + 144 ≤ 2640; decide)
  have inSource p (hit : (pointSlot initial).Contains p) : (stack initial).Contains p :=
    regionSlice_inside _ _ _ facts.stackValid (by change 2384 + 144 ≤ 2640; decide) p hit
  refine ⟨source ▸ validSource, dest ▸ facts.outputValid, ?_, ?_, ?_⟩
  · rw [source, dest]
    exact fun p hit => facts.separated p ⟨hit.1, inSource p hit.2⟩
  · intro i
    have read := caller_region_read current.mem (pointSlot initial) validSource
      (fun p hit => facts.readStack p (inSource p hit)) (8 * i.val) 8 (by
        change 8 * i.val + 8 ≤ 144
        have limit := i.isLt
        omega)
    rw [← source] at read
    exact read
  · intro i
    have write := caller_region_write current.mem (outputPoint initial) facts.outputValid
      facts.writeOutput (8 * i.val) 8 (by
        change 8 * i.val + 8 ≤ 144
        have limit := i.isLt
        omega)
    rwa [← facts.destination] at write

structure PointStored (initial before after : State) : Prop where
  output : BlsG1Double.readPoint after.mem (outputPoint initial).base =
    BlsG1Double.readPoint before.mem before.sp
  outside : ∀ p, ¬ (outputPoint initial).Contains p → after.mem.cells p = before.mem.cells p
  pc : after.pc = before.pc + 80#64
  stack : after.sp = before.sp
  live : after.status = .Running

theorem copy_output {base : Address} {initial s : State}
    (facts : CopyPrepared initial s) (pc : s.pc = base + 124#64) (live : s.status = .Running)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) :
    ∃ out, LinkedExecution (imageAt base) s (pointCopyEvents s.pc s.sp (outputPoint initial).base) out ∧
      PointStored initial s out := by
  have ready := copy_ready facts
  have copied : CopyDone s (runDecoded pointCopy s) s.sp (s.readReg64 .x20) 9 80 :=
    point_copy_shape ▸ copy_point s ready
  have path := segment fragments.2.2.2.2.2.2.2.1 pc loaded (copied.live.trans live)
  have observations : decodedEvents pointCopy s = pointCopyEvents s.pc s.sp (outputPoint initial).base := by
    rw [← point_copy_shape, point_observations s ready, facts.destination]
  rw [observations] at path
  refine ⟨_, path, ⟨?_, ?_, copied.pc, copied.stack, copied.live.trans live⟩⟩
  · have x := copied_words48 s.mem (s.readReg64 .x20) s.sp 18 0 (by decide) (by decide)
    have y := copied_words48 s.mem (s.readReg64 .x20) s.sp 18 6 (by decide) (by decide)
    have z := copied_words48 s.mem (s.readReg64 .x20) s.sp 18 12 (by decide) (by decide)
    simp only [Nat.mul_zero, BitVec.add_zero] at x
    simp only [BlsG1Double.readPoint, ← facts.destination, copied.memory, x, y, z]
  · intro p away
    apply copied.outside p
    simpa only [copiedRegion, facts.destination] using away

end Crypto.BlsKeyValidatePoint.ARM64
