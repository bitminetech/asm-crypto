import Proofs.Secp256k1PointDouble.ARMOutput
import Proofs.Secp256k1PointDouble.ARMInput

namespace Crypto.Secp256k1.PointDouble.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

set_option maxRecDepth 16000
set_option maxHeartbeats 7500000

def workspace (s : State) : Region := ⟨s.sp, 288⟩

private theorem local_destination (s : State) (i : CallIndex) :
    slotRegion s (operation i).dst = regionSlice (workspace s) (32 * (operation i).dst.val) 32 ∧
      32 * (operation i).dst.val + 32 ≤ (workspace s).bytes := by
  have shape : ∀ j : CallIndex,
      (operation j).dst.val ≠ 9 ∧
      (BitVec.ofNat 12 (32 * (operation j).dst.val)).zeroExtend 64 =
        BitVec.ofNat 64 (32 * (operation j).dst.val) ∧
      32 * (operation j).dst.val + 32 ≤ 288 := by decide +kernel
  have v := shape i
  exact ⟨by simp [slotRegion, argumentAddress, workspace, regionSlice, v.1, v.2.1], v.2.2⟩

theorem call_outside {base : BitVec 64} {i : CallIndex} {s t : State} {words : Words}
    (stack : (workspace s).Valid) (geometry : SlotGeometry s) (result : Returned base i s t words)
    (p : BitVec 64) (outside : ¬(workspace s).Contains p) : t.mem.cells p = s.mem.cells p := by
  have slotOutside : ¬(slotRegion s (operation i).dst).Contains p := by
    intro inside
    apply outside
    have facts := local_destination s i
    rw [facts.1] at inside
    exact regionSlice_inside _ _ _ stack facts.2 p inside
  have distance := caller_outside_delta _ (geometry.valid _) p slotOutside
  rw [result.memory]
  exact writeWords_outside _ _ _ 4 _ distance

theorem call_sequence_outside {base : BitVec 64} {indices : List CallIndex} {s t : State} {events}
    (run : CallSequence base indices s events t) (stack : (workspace s).Valid)
    (p : BitVec 64) (outside : ¬(workspace s).Contains p) : t.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | cons geometry _ _ effect _ ih =>
    have area : workspace _ = workspace _ := congrArg (fun sp => Region.mk sp 288) effect.stack
    have current := call_outside stack geometry effect p outside
    exact (ih (area.symm ▸ stack) (area.symm ▸ outside)).trans current

end Crypto.Secp256k1.PointDouble.ARM64
