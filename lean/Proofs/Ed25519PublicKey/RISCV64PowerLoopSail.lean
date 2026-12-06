import Proofs.Ed25519PublicKey.RISCV64PowerShift
import Proofs.Ed25519PublicKey.RISCV64PowerBranch
import Proofs.Ed25519PublicKey.RISCV64FieldSail
import Proofs.Ed25519PublicKey.SailEd25519PowerSquareCallDecode
import Proofs.Ed25519PublicKey.SailEd25519PowerProductCallDecode
import Proofs.Ed25519PublicKey.SailEd25519PowerProbeLoadDecode
import Proofs.Ed25519PublicKey.SailEd25519PowerProbeTailDecode
import Proofs.Ed25519PublicKey.SailEd25519PowerDecrementDecode

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (SegmentAccess SeedPhase)

theorem powerSquare_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < powerSquareCallImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk powerSquareCallImage m n := by
  apply ed25519powersquarecallDecodeAtStarts m profile
  rw [← Option.some.inj ed25519powersquarecallDecodeStartsComplete]
  exact List.mem_range.mpr bound

theorem powerProduct_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < powerProductCallImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk powerProductCallImage m n := by
  apply ed25519powerproductcallDecodeAtStarts m profile
  rw [← Option.some.inj ed25519powerproductcallDecodeStartsComplete]
  exact List.mem_range.mpr bound

private theorem load_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < powerProbeLoadImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk powerProbeLoadImage m n := by
  apply ed25519powerprobeloadDecodeAtStarts m profile
  rw [← Option.some.inj ed25519powerprobeloadDecodeStartsComplete]
  exact List.mem_range.mpr bound

private theorem tail_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < powerProbeTailImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk powerProbeTailImage m n := by
  apply ed25519powerprobetailDecodeAtStarts m profile
  rw [← Option.some.inj ed25519powerprobetailDecodeStartsComplete]
  exact List.mem_range.mpr bound

theorem powerDecrement_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < powerDecrementImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk powerDecrementImage m n := by
  apply ed25519powerdecrementDecodeAtStarts m profile
  rw [← Option.some.inj ed25519powerdecrementDecodeStartsComplete]
  exact List.mem_range.mpr bound

def powerSquareEntry (s : CPU) := execute squareCall s
def powerSquared (s : CPU) := execute (FieldOperation.mul.program) (powerSquareEntry s)
def powerLoaded (s : CPU) := execute powerProbeLoadCode s
def powerShifted (s : CPU) := powerShiftOp.step (powerLoaded s)
def powerProductEntry (s : CPU) := execute productCall s
def powerProduct (s : CPU) := execute FieldOperation.mul.program (powerProductEntry s)
def powerProbeResult (s : CPU) := exponentProbe (powerSquared s)
def powerSelected (s : CPU) := if exponentBit (powerSquared s) then powerProduct (powerProbeResult s) else powerProbeResult s
def powerDecremented (s : CPU) := execute powerDecrementCode s
def powerIteration (s : CPU) := exponentAdvance (powerSelected s)

structure PowerProbePlacement (s : CPU) where
  load : SegmentAccess powerProbeLoadImage powerProbeLoadCode s (powerLoaded s)
  shift : FetchPlacement (powerLoaded s).mem (powerLoaded s).pc
  word : ∀ i < powerShiftImage.size,
    (powerLoaded s).mem.read8 ((powerLoaded s).pc + BitVec.ofNat 64 i) = powerShiftImage[i]!.toBitVec
  rest : SegmentAccess powerProbeTailImage powerProbeTailCode (powerShifted s) (exponentProbe s)

private theorem probe_replays (s : CPU) (place : PowerProbePlacement s) : NativePhase s (exponentProbe s) := by
  have front := SeedPhase.segment place.load (by decide +kernel) (by decide +kernel) load_decode
  have shift : NativePhase (powerLoaded s) (powerShifted s) := by
    intro m board view
    obtain ⟨out, path, ok, sys⟩ := powerShift_sail (powerLoaded s) place.shift place.word board view
    exact ⟨_, out, point_toNativePath path, ok, sys⟩
  have tail := SeedPhase.segment place.rest (by decide +kernel) (by decide +kernel) tail_decode
  exact (NativePhase.seed front).trans (shift.trans (NativePhase.seed tail))

structure PowerLatchPlacement (s : CPU) where
  decrement : SegmentAccess powerDecrementImage powerDecrementCode s (powerDecremented s)
  aligned : (powerDecremented s).pc.toNat % 2 = 0
  fetch : FetchPlacement (powerDecremented s).mem (powerDecremented s).pc
  word : ∀ i < powerBranchParcel.size,
    (powerDecremented s).mem.read8 ((powerDecremented s).pc + BitVec.ofNat 64 i) = powerBranchParcel[i]!.toBitVec

private theorem latch_replays (s : CPU) (place : PowerLatchPlacement s) : NativePhase s (exponentAdvance s) := by
  have front := SeedPhase.segment place.decrement (by decide +kernel) (by decide +kernel) powerDecrement_decode
  let mid := powerDecremented s
  have branch : SeedPhase mid (exponentAdvance s) := by
    change SeedPhase mid ((Crypto.AES128CTR.RISCV64.Op.branchNonnegative 9#5 (-46#64)).step mid)
    intro m board view
    obtain ⟨out, path, ok, sys⟩ := powerBranch_sail mid place.aligned place.fetch board view place.word
    exact ⟨_, out, path, ok, sys⟩
  exact NativePhase.seed (front.trans branch)

structure PowerIterationPlacement (s : CPU) where
  squareCall : SegmentAccess powerSquareCallImage squareCall s (powerSquareEntry s)
  square : SegmentAccess FieldOperation.mul.image FieldOperation.mul.program (powerSquareEntry s) (powerSquared s)
  probe : PowerProbePlacement (powerSquared s)
  productCall : exponentBit (powerSquared s) = true →
    SegmentAccess powerProductCallImage productCall (powerProbeResult s) (powerProductEntry (powerProbeResult s))
  product : exponentBit (powerSquared s) = true →
    SegmentAccess FieldOperation.mul.image FieldOperation.mul.program (powerProductEntry (powerProbeResult s))
      (powerProduct (powerProbeResult s))
  latch : PowerLatchPlacement (powerSelected s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem powerIteration_sail (s : CPU) (place : PowerIterationPlacement s) : NativePhase s (powerIteration s) := by
  have first := SeedPhase.segment place.squareCall (by decide +kernel) (by decide +kernel) powerSquare_decode
  have square := field_sail .mul (powerSquareEntry s) place.square
  have probe := probe_replays (powerSquared s) place.probe
  have selected : NativePhase (powerProbeResult s) (powerSelected s) := by
    unfold powerSelected
    by_cases bit : exponentBit (powerSquared s) = true
    · rw [if_pos bit]
      have args := SeedPhase.segment (place.productCall bit) (by decide +kernel) (by decide +kernel) powerProduct_decode
      exact (NativePhase.seed args).trans (field_sail .mul _ (place.product bit))
    · rw [if_neg bit]
      exact NativePhase.seed (SeedPhase.refl _)
  exact (NativePhase.seed first).trans (square.trans (probe.trans (selected.trans (latch_replays _ place.latch))))

def powerLoop (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => powerIteration (powerLoop s n)

theorem powerLoop_sail (s : CPU) (n : Nat) (places : ∀ i < n, PowerIterationPlacement (powerLoop s i)) :
    NativePhase s (powerLoop s n) := by
  induction n with
  | zero => exact NativePhase.seed (SeedPhase.refl s)
  | succ n ih => exact (ih (fun i bound => places i (by omega))).trans (powerIteration_sail _ (places n (by omega)))

def exponentProbeEvents (pc index table : Addr) : List (List Access) :=
  [[.fetch pc 4], [.fetch (pc + 4#64) 2], [.fetch (pc + 6#64) 2],
    [.fetch (pc + 8#64) 4, .read (((index >>> 6) <<< 3) + table) .double],
    [.fetch (pc + 12#64) 4], [.fetch (pc + 16#64) 4], [.fetch (pc + 20#64) 4]]

private theorem powerProbeLoad_observed (s : CPU) :
    observePolyCode powerProbeLoadCode s = (exponentProbeEvents s.pc (s.reg 9#5) (s.reg 18#5)).take 4 := by
  simp (config := {decide := true}) [observePolyCode, powerProbeLoadCode, exponentProbeEvents,
    Crypto.Poly1305.RISCV64.scalar, Op.step, Op.width, Op.accesses, Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Instruction.step, Crypto.RISCV64.Op.accesses, CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

private theorem powerLoaded_pc (s : CPU) : (powerLoaded s).pc = s.pc + 12#64 := by
  change s.pc + 4#64 + 2#64 + 2#64 + 4#64 = _
  simp only [BitVec.add_assoc]
  rfl

private theorem powerShifted_pc (s : CPU) : (powerShifted s).pc = s.pc + 16#64 := by
  change (powerLoaded s).pc + 4#64 = _
  rw [powerLoaded_pc, BitVec.add_assoc]
  rfl

private theorem powerProbeTail_observed (s : CPU) :
    observePolyCode powerProbeTailCode s = [[.fetch s.pc 4], [.fetch (s.pc + 4#64) 4]] := rfl

set_option maxRecDepth 8192 in
theorem exponentProbe_borrowedPublic (s : CPU) (place : PowerProbePlacement s)
    {scope : Crypto.Baseline.BorrowScope} (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
    BorrowedSailTrace scope.protected s (exponentProbeEvents s.pc (s.reg 9#5) (s.reg 18#5)) (exponentProbe s) := by
  have load := borrowedSegment_observed place.load (by decide +kernel) (by decide +kernel) load_decode rights
  have shift := powerShift_borrowed (powerLoaded s) place.shift place.word (rights.preserved load.permissions)
  have half := load.append shift
  have tail := borrowedSegment_observed place.rest (by decide +kernel) (by decide +kernel) tail_decode
    (rights.preserved half.permissions)
  have all := half.append tail
  rw [powerProbeLoad_observed, powerLoaded_pc, powerProbeTail_observed, powerShifted_pc, BitVec.add_assoc] at all
  exact all

private theorem probe_borrowed (s : CPU) (place : PowerProbePlacement s)
    {scope : Crypto.Baseline.BorrowScope} (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (exponentProbe s) := by
  have load : BorrowedPhase scope.protected s (powerLoaded s) :=
    borrowedSegmentFromPermissions place.load (by decide +kernel) (by decide +kernel) load_decode rights
  have shift : BorrowedPhase scope.protected (powerLoaded s) (powerShifted s) :=
    ⟨_, powerShift_borrowed _ place.shift place.word (rights.preserved load.permissions)⟩
  have ready := load.trans shift
  exact ready.trans (borrowedSegmentFromPermissions place.rest (by decide +kernel) (by decide +kernel) tail_decode
    (rights.preserved ready.permissions))

private theorem latch_borrowed (s : CPU) (place : PowerLatchPlacement s)
    {scope : Crypto.Baseline.BorrowScope} (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (exponentAdvance s) := by
  have decrement : BorrowedPhase scope.protected s (powerDecremented s) :=
    borrowedSegmentFromPermissions place.decrement (by decide +kernel) (by decide +kernel) powerDecrement_decode rights
  exact decrement.trans ⟨_, powerBranch_borrowed _ place.fetch place.word (rights.preserved decrement.permissions)⟩

set_option maxRecDepth 8192 in
theorem powerIteration_borrowed (s : CPU) (place : PowerIterationPlacement s)
    {scope : Crypto.Baseline.BorrowScope} (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (powerIteration s) := by
  have start : BorrowedPhase scope.protected s (powerSquareEntry s) :=
    borrowedSegmentFromPermissions place.squareCall (by decide +kernel) (by decide +kernel) powerSquare_decode rights
  have square := start.trans (field_borrowed .mul _ place.square (rights.preserved start.permissions))
  have probe : BorrowedPhase scope.protected s (powerProbeResult s) :=
    square.trans (probe_borrowed _ place.probe (rights.preserved square.permissions))
  have selected : BorrowedPhase scope.protected (powerProbeResult s) (powerSelected s) := by
    unfold powerSelected
    by_cases bit : exponentBit (powerSquared s) = true
    · rw [if_pos bit]
      have args : BorrowedPhase scope.protected (powerProbeResult s) (powerProductEntry (powerProbeResult s)) :=
        borrowedSegmentFromPermissions (place.productCall bit) (by decide +kernel) (by decide +kernel) powerProduct_decode
          (rights.preserved probe.permissions)
      exact args.trans (field_borrowed .mul _ (place.product bit)
        (rights.preserved (probe.trans args).permissions))
    · rw [if_neg bit]
      exact ⟨[], .nil _⟩
  have path := probe.trans selected
  exact path.trans (latch_borrowed _ place.latch (rights.preserved path.permissions))

set_option maxRecDepth 8192 in
theorem powerLoop_borrowed (s : CPU) (n : Nat) (places : ∀ i < n, PowerIterationPlacement (powerLoop s i))
    {scope : Crypto.Baseline.BorrowScope} (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (powerLoop s n) := by
  induction n with
  | zero => exact ⟨[], .nil _⟩
  | succ n ih =>
    have path := ih (fun i bound => places i (by omega))
    exact path.trans (powerIteration_borrowed _ (places n (by omega)) (rights.preserved path.permissions))

end Crypto.Ed25519.PublicKey.RISCV64
