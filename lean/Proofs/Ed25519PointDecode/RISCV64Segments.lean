import Proofs.Ed25519PointDecode.RISCV64Reject
import Proofs.Ed25519PublicKey.RISCV64SharedText

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (Op decodeChunk execute checkFragment dataEvents)
open Crypto.Ed25519.PublicKey.RISCV64 (NativeOp nativeInstruction decodeNative CallerText
  BorrowedSailTrace BorrowedInstruction observePolyCode borrowedSegment_observed
  segmentFromLoadedText)
open Crypto.SHA512Block.RISCV64 (SegmentAccess)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (allPerm_true_iff)
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def prefixImage (start : Nat) := instructions.take start
def image (start count : Nat) := (instructions.drop start).take count
def suffixParcel : Array UInt8 :=
  #[UInt8.ofNat fetchSuffix.toNat, UInt8.ofNat (fetchSuffix.toNat / 256)]

def linkedText : List (Array UInt8) := instructions ++ [suffixParcel]

def suffixImage (start count : Nat) := instructions.drop (start + count) ++ [suffixParcel]

theorem splitImage (start count : Nat) :
    prefixImage start ++ image start count ++ suffixImage start count = linkedText := by
  unfold linkedText prefixImage image suffixImage
  rw [← List.append_assoc _ _ [suffixParcel], List.append_assoc (instructions.take start),
    ← List.drop_drop, List.take_append_drop, List.take_append_drop]

theorem imageIndex {start count i : Nat} (bound : i < (image start count).length) :
    (image start count)[i]! = instructions[start + i]! := by
  have small : i < count := by
    unfold image at bound
    rw [List.length_take] at bound
    exact lt_of_lt_of_le bound (Nat.min_le_left _ _)
  simp only [image, List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt small, List.getElem?_drop]

theorem imageValid {start count i : Nat} (bound : i < (image start count).length) :
    start + i < instructions.length := by
  unfold image at bound
  rw [List.length_take, List.length_drop] at bound
  have := lt_of_lt_of_le bound (Nat.min_le_right _ _)
  omega

theorem chunkDecode {start count i : Nat} (bound : i < (image start count).length)
    (m : Machine) (profile : DecodeProfile m) :
    ChunkImageDecodeAt nativeInstruction decodeNative (image start count) m i := by
  simpa only [ChunkImageDecodeAt, imageIndex bound] using sail_decode m profile _ (imageValid bound)

private theorem nativeProjection {decoded : Nat × LeanRV64D.instruction} {op : Op}
    (h : nativeInstruction decoded = some (.core (.core (.core op)))) :
    polyInstruction decoded = some op := by
  unfold nativeInstruction at h
  split at h
  · cases h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨x, hx, dx⟩ := h
    have equal := NativeOp.core.inj dx
    subst x
    unfold Crypto.X25519.Invert.RISCV64.instruction at hx
    split at hx
    next p hit =>
      have equal := Crypto.AES128CTR.RISCV64.Op.core.inj (Crypto.X25519.Invert.RISCV64.Op.core.inj (Option.some.inj hx))
      exact hit.trans (congrArg some equal)
    next none =>
      unfold Crypto.X25519.Invert.RISCV64.callerInstruction at hx
      split at hx
      · exact False.elim ((Crypto.X25519.Invert.RISCV64.Op.noConfusion (Option.some.inj hx)))
      · simp only [Option.map_eq_some_iff] at hx
        obtain ⟨y, hy, dy⟩ := hx
        have same := Crypto.X25519.Invert.RISCV64.Op.core.inj dy
        subst y
        unfold aesInstruction at hy
        split at hy <;> simp [none] at hy

theorem polyDecode {start count : Nat}
    (agrees : ∀ parcel ∈ image start count, (decodeChunk parcel).map
      (fun op => NativeOp.core (.core (.core op))) = decodeNative parcel)
    (valid : (image start count).all (fun parcel => (decodeChunk parcel).isSome) = true)
    (m : Machine) (i : Nat) (profile : DecodeProfile m) (bound : i < (image start count).length) :
    ChunkImageDecodeAt polyInstruction decodeChunk (image start count) m i := by
  obtain ⟨width, ast, op, read, project, legacy⟩ := chunkDecode bound m profile
  have present : (image start count)[i]! ∈ image start count := by
    rw [getElem!_pos (image start count) i bound]
    exact List.getElem_mem bound
  have yes : (decodeChunk ((image start count)[i]!)).isSome = true := List.all_eq_true.mp valid _ present
  have same := agrees _ present
  cases translated : decodeChunk ((image start count)[i]!) with
  | none => rw [translated] at yes; contradiction
  | some p =>
    rw [translated, Option.map_some, legacy] at same
    have one := Option.some.inj same
    rw [← one] at project
    exact ⟨width, ast, p, read, nativeProjection project, translated⟩

theorem segment {scope : BorrowScope} {base : Addr} {s : CPU} {start count : Nat}
    (code : List Op) (text : CallerText linkedText base 590 s)
    (pc : s.pc = base + BitVec.ofNat 64 (byteLength (prefixImage start)))
    (even : s.pc.toNat % 2 = 0)
    (extent : byteLength (prefixImage start) + byteLength (image start count) + 2 ≤ 590)
    (packed : ∀ parcel ∈ image start count, ChunkPacked parcel)
    (checked : checkFragment (image start count) 0 code = true)
    (agrees : ∀ parcel ∈ image start count, (decodeChunk parcel).map
      (fun op => NativeOp.core (.core (.core op))) = decodeNative parcel)
    (valid : (image start count).all (fun parcel => (decodeChunk parcel).any validPoly) = true)
    (permissions : ScopedPermissions scope s.mem)
    (data : ∀ a ∈ dataEvents code s, a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2) :
    BorrowedSailTrace scope.protected s (observePolyCode code s) (execute code s) := by
  have has : (image start count).all (fun parcel => (decodeChunk parcel).isSome) = true := by
    apply List.all_eq_true.mpr
    intro p hp
    have good := List.all_eq_true.mp valid p hp
    cases dec : decodeChunk p <;> simp_all
  have place : SegmentAccess (image start count) code s (execute code s) :=
    segmentFromLoadedText base (prefixImage start) (image start count) (suffixImage start count) code
      pc even (by rw [splitImage]; exact text.loaded) 590 text.ram text.exec extent packed
      (fun a h => (data a h).1) (fun a h => (data a h).2)
  exact borrowedSegment_observed place checked valid (polyDecode agrees has) permissions

end Crypto.Ed25519.PointDecode.RISCV64
