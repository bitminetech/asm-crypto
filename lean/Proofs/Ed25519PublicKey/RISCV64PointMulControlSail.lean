import Proofs.Ed25519PublicKey.RISCV64BorrowedSegments
import Proofs.Ed25519PublicKey.RISCV64PointScalarBranch
import Proofs.Ed25519PublicKey.RISCV64NativePhase
import Proofs.Ed25519PublicKey.SailEd25519PointMulDoubleCallDecode
import Proofs.Ed25519PublicKey.SailEd25519PointMulAddCallDecode
import Proofs.Ed25519PublicKey.SailEd25519PointMulDecrementDecode
import Proofs.SHA512Block.RISCV64SeedSailPhases

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (SeedPhase SegmentAccess)

def doubleEntry (s : CPU) := execute pointDoubleCall s
def addEntry (s : CPU) := execute pointAddCall s

theorem double_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < pointDoubleCallImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk pointDoubleCallImage m n := by
  apply ed25519pointmuldoublecallDecodeAtStarts m profile
  rw [← Option.some.inj ed25519pointmuldoublecallDecodeStartsComplete]
  exact List.mem_range.mpr bound

theorem addition_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < pointAddCallImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk pointAddCallImage m n := by
  apply ed25519pointmuladdcallDecodeAtStarts m profile
  rw [← Option.some.inj ed25519pointmuladdcallDecodeStartsComplete]
  exact List.mem_range.mpr bound

private theorem decrement_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < scalarDecrementImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk scalarDecrementImage m n := by
  apply ed25519pointmuldecrementDecodeAtStarts m profile
  rw [← Option.some.inj ed25519pointmuldecrementDecodeStartsComplete]
  exact List.mem_range.mpr bound

theorem doubleCall_sail (s : CPU) (place : SegmentAccess pointDoubleCallImage pointDoubleCall s (doubleEntry s)) :
    NativePhase s (doubleEntry s) :=
  NativePhase.seed (SeedPhase.segment place (by decide +kernel) (by decide +kernel) double_decode)

theorem addCall_sail (s : CPU) (place : SegmentAccess pointAddCallImage pointAddCall s (addEntry s)) :
    NativePhase s (addEntry s) :=
  NativePhase.seed (SeedPhase.segment place (by decide +kernel) (by decide +kernel) addition_decode)

structure ScalarLatchPlacement (s : CPU) where
  decrement : SegmentAccess scalarDecrementImage scalarDecrementCode s (scalarDecremented s)
  aligned : (scalarDecremented s).pc.toNat % 2 = 0
  fetch : FetchPlacement (scalarDecremented s).mem (scalarDecremented s).pc
  loaded : ∀ j < scalarBranchParcel.size,
    (scalarDecremented s).mem.read8 ((scalarDecremented s).pc + BitVec.ofNat 64 j) = scalarBranchParcel[j]!.toBitVec

theorem scalarLatch_sail (s : CPU) (place : ScalarLatchPlacement s) : NativePhase s (afterScalarLatch s) := by
  have first := SeedPhase.segment place.decrement (by decide +kernel) (by decide +kernel) decrement_decode
  let lastStart := scalarDecremented s
  have last : SeedPhase lastStart (afterScalarLatch s) := by
    change SeedPhase lastStart ((Crypto.AES128CTR.RISCV64.Op.branchNonnegative 18#5 (-82#64)).step lastStart)
    intro m board state
    obtain ⟨out, path, ok, sys⟩ := scalarBranch_sail lastStart place.aligned place.fetch board state place.loaded
    exact ⟨_, out, path, ok, sys⟩
  exact NativePhase.seed (first.trans last)

theorem doubleCall_borrowed (s : CPU) (place : SegmentAccess pointDoubleCallImage pointDoubleCall s (doubleEntry s))
    {scope : Crypto.Baseline.BorrowScope} (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (doubleEntry s) :=
  borrowedSegmentFromPermissions place (by decide +kernel) (by decide +kernel) double_decode rights

theorem addCall_borrowed (s : CPU) (place : SegmentAccess pointAddCallImage pointAddCall s (addEntry s))
    {scope : Crypto.Baseline.BorrowScope} (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (addEntry s) :=
  borrowedSegmentFromPermissions place (by decide +kernel) (by decide +kernel) addition_decode rights

theorem scalarLatch_borrowed (s : CPU) (place : ScalarLatchPlacement s)
    {scope : Crypto.Baseline.BorrowScope} (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (afterScalarLatch s) := by
  have first : BorrowedPhase scope.protected s (scalarDecremented s) :=
    borrowedSegmentFromPermissions place.decrement (by decide +kernel) (by decide +kernel) decrement_decode rights
  exact first.trans ⟨_, scalarBranch_borrowed _ place.fetch place.loaded (rights.preserved first.permissions)⟩

theorem scalarLatch_borrowedPublic (s : CPU) (place : ScalarLatchPlacement s)
    {scope : Crypto.Baseline.BorrowScope} (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
    BorrowedSailTrace scope.protected s [[.fetch s.pc 2], [.fetch (s.pc + 2#64) 4]]
      (afterScalarLatch s) := by
  have dec := place.decrement
  have held (j : Nat) (bound : j < byteLength scalarDecrementImage + 2) :
      scope.protected (s.pc + BitVec.ofNat 64 j) :=
    rights.exec _ ((allPerm_true_iff _ _ _ _).mp dec.placement.executable _ bound)
  have checked : checkFragment scalarDecrementImage 0 scalarDecrementCode = true := by decide +kernel
  obtain ⟨observed, replay⟩ := fragment_replay checked (by simp) dec.imageBytes dec.executable dec.grants
  have front := BorrowedSailTrace.fromPolyReplay replay dec.imageBytes dec.executable dec.placement held rights
    (dec.dataRAM observed replay) (by decide +kernel) decrement_decode
  have observations : observed = [[.fetch s.pc 2]] := by
    cases replay with
    | step _ _ tail =>
      cases tail
      rfl
  rw [observations] at front
  have back := scalarBranch_borrowed (scalarDecremented s) place.fetch place.loaded (rights.preserved front.permissions)
  change BorrowedSailTrace scope.protected _ [[.fetch (s.pc + 2#64) 4]] (afterScalarLatch s) at back
  exact front.append back

end Crypto.Ed25519.PublicKey.RISCV64
