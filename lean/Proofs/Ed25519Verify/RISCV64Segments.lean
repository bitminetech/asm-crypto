import Proofs.Ed25519Verify.RISCV64Frame
import Proofs.Ed25519PointDecode.RISCV64Segments

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (Op decodeChunk execute checkFragment dataEvents)
open Crypto.Ed25519.PublicKey.RISCV64 (NativeOp nativeInstruction decodeNative CallerText
  BorrowedSailTrace observePolyCode borrowedSegment_observed segmentFromLoadedText)
open Crypto.SHA512Block.RISCV64 (SegmentAccess)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open private nativeProjection from Proofs.Ed25519PointDecode.RISCV64Segments

def leading (start : Nat) := image.take start
def parcels (start count : Nat) := (image.drop start).take count
def suffix (start count : Nat) := image.drop (start + count)
def extent := byteLength image

private theorem splitImage (start count : Nat) :
    leading start ++ parcels start count ++ suffix start count = image := by
  unfold leading parcels suffix
  rw [List.append_assoc (image.take start), ← List.drop_drop, List.take_append_drop, List.take_append_drop]

private theorem chunkDecode {start count i : Nat} (bound : i < (parcels start count).length)
    (m : Machine) (profile : DecodeProfile m) :
    ChunkImageDecodeAt nativeInstruction decodeNative (parcels start count) m i := by
  have small : i < count := by
    unfold parcels at bound
    rw [List.length_take] at bound
    exact lt_of_lt_of_le bound (Nat.min_le_left _ _)
  have inside : start + i < image.length := by
    unfold parcels at bound
    rw [List.length_take, List.length_drop] at bound
    have := lt_of_lt_of_le bound (Nat.min_le_right _ _)
    omega
  have selected : (parcels start count)[i]! = image[start + i]! := by
    simp only [parcels, List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt small, List.getElem?_drop]
  simpa only [ChunkImageDecodeAt, selected] using sail_decode m profile _ inside

private theorem polyDecode {start count : Nat}
    (agrees : ∀ parcel ∈ parcels start count, (decodeChunk parcel).map
      (fun op => NativeOp.core (.core (.core op))) = decodeNative parcel)
    (valid : (parcels start count).all (fun parcel => (decodeChunk parcel).any validPoly) = true)
    (m : Machine) (i : Nat) (profile : DecodeProfile m) (bound : i < (parcels start count).length) :
    ChunkImageDecodeAt polyInstruction decodeChunk (parcels start count) m i := by
  obtain ⟨width, ast, op, read, project, legacy⟩ := chunkDecode bound m profile
  have present : (parcels start count)[i]! ∈ parcels start count := by
    rw [getElem!_pos (parcels start count) i bound]
    exact List.getElem_mem bound
  have yes := List.all_eq_true.mp valid _ present
  have same := agrees _ present
  cases translated : decodeChunk ((parcels start count)[i]!) with
  | none => rw [translated] at yes; contradiction
  | some p =>
    rw [translated, Option.map_some, legacy] at same
    rw [← Option.some.inj same] at project
    exact ⟨width, ast, p, read, nativeProjection project, translated⟩

theorem segment {scope : BorrowScope} {base : Addr} {s : CPU} {start count : Nat}
    (code : List Op) (text : CallerText image base extent s)
    (pc : s.pc = base + BitVec.ofNat 64 (byteLength (leading start))) (even : s.pc.toNat % 2 = 0)
    (fits : byteLength (leading start) + byteLength (parcels start count) + 2 ≤ extent)
    (packed : ∀ parcel ∈ parcels start count, ChunkPacked parcel)
    (checked : checkFragment (parcels start count) 0 code = true)
    (agrees : ∀ parcel ∈ parcels start count, (decodeChunk parcel).map
      (fun op => NativeOp.core (.core (.core op))) = decodeNative parcel)
    (valid : (parcels start count).all (fun parcel => (decodeChunk parcel).any validPoly) = true)
    (permissions : ScopedPermissions scope s.mem)
    (data : ∀ a ∈ dataEvents code s, a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2) :
    BorrowedSailTrace scope.protected s (observePolyCode code s) (execute code s) := by
  have place : SegmentAccess (parcels start count) code s (execute code s) :=
    segmentFromLoadedText base (leading start) (parcels start count) (suffix start count) code
      pc even (by rw [splitImage]; exact text.loaded) extent text.ram text.exec fits packed
      (fun a h => (data a h).1) (fun a h => (data a h).2)
  exact borrowedSegment_observed place checked valid (polyDecode agrees valid) permissions

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem entry_replay {scope : BorrowScope} {base : Addr} {s : CPU}
    (text : CallerText image base extent s) (pc : s.pc = base) (even : s.pc.toNat % 2 = 0)
    (permissions : ScopedPermissions scope s.mem)
    (data : ∀ a ∈ dataEvents save s, a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2) :
    BorrowedSailTrace scope.protected s (observePolyCode save s) (entered s) := by
  apply segment (start := 0) (count := 14) _ text
  · change s.pc = base + 0#64; simpa using pc
  · exact even
  · decide +kernel
  · unfold ChunkPacked; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact permissions
  · exact data

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem return_replay {scope : BorrowScope} {base : Addr} {s : CPU}
    (text : CallerText image base extent s) (pc : s.pc = base + 422#64) (even : s.pc.toNat % 2 = 0)
    (permissions : ScopedPermissions scope s.mem)
    (data : ∀ a ∈ dataEvents restore s, a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2) :
    BorrowedSailTrace scope.protected s (observePolyCode restore s) (returned s) := by
  apply segment (start := image.length - 21) (count := 15) _ text
  · rw [show byteLength (leading (image.length - 21)) = 422 by decide +kernel]; exact pc
  · exact even
  · decide +kernel
  · unfold ChunkPacked; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact permissions
  · exact data

end Crypto.Ed25519.Verify.RISCV64
