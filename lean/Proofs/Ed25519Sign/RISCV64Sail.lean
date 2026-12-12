import Proofs.Ed25519Sign.RISCV64Stages
import Proofs.Ed25519Sign.Generated.SailEd25519SignEntryDecode
import Proofs.Ed25519PublicKey.RISCV64SegmentFromText
import Proofs.Ed25519PublicKey.RISCV64PublicSegments

namespace Crypto.Ed25519.Sign.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.Baseline (BorrowScope)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.SHA512Block.RISCV64 (SegmentAccess)
open Crypto.Ed25519.PublicKey.RISCV64 (segmentFromLoadedText borrowedSegment_observed
  borrowedSegment_matchedPublic_count BorrowedSailTrace observePolyCode)
open private stageCall from Proofs.Ed25519Sign.RISCV64Stages

inductive Segment where
  | save
  | call (stage : Stage)
  | copySignature
  | restore

def Segment.start : Segment → Nat
  | .save => 0
  | .call stage => stageIndex stage
  | .copySignature => 68
  | .restore => 77

def Segment.count : Segment → Nat
  | .save => 14
  | .call stage => (stageSetup stage).length + 1
  | .copySignature => 9
  | .restore => 15

def Segment.bytes (seg : Segment) := (image.drop seg.start).take seg.count

def Segment.leading (seg : Segment) := image.take seg.start

def Segment.trailing (seg : Segment) := image.drop (seg.start + seg.count) ++ [fetchSuffix]

def Segment.code : Segment → List Op
  | .save => Crypto.Ed25519.Sign.RISCV64.save
  | .call stage => stageSetup stage ++ [stageCall stage]
  | .copySignature => (((image.drop 68).take 9).mapM decodeChunk).getD []
  | .restore => Crypto.Ed25519.Sign.RISCV64.restore

def extent := byteLength (image ++ [fetchSuffix])

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem Segment.split (seg : Segment) :
    seg.leading ++ seg.bytes ++ seg.trailing = image ++ [fetchSuffix] := by
  cases seg with
  | call stage => cases stage <;> decide +kernel
  | _ => decide +kernel

private theorem Segment.within (seg : Segment) :
    byteLength seg.leading + byteLength seg.bytes + 2 ≤ extent := by
  cases seg with
  | call stage => cases stage <;> decide +kernel
  | _ => decide +kernel

private theorem Segment.packed (seg : Segment) : ∀ parcel ∈ seg.bytes, ChunkPacked parcel := by
  cases seg with
  | call stage => cases stage <;> unfold ChunkPacked <;> decide +kernel
  | _ => unfold ChunkPacked; decide +kernel

private theorem Segment.checked (seg : Segment) : checkFragment seg.bytes 0 seg.code = true := by
  cases seg with
  | call stage => cases stage <;> decide +kernel
  | _ => decide +kernel

private theorem Segment.valid (seg : Segment) :
    (seg.bytes.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  cases seg with
  | call stage => cases stage <;> decide +kernel
  | _ => decide +kernel

theorem Segment.sail (seg : Segment) (m : Machine) (i : Nat) (profile : DecodeProfile m)
    (fit : i < seg.bytes.length) : ChunkImageDecodeAt polyInstruction decodeChunk seg.bytes m i := by
  have inside : seg.start + i < image.length := by
    have n : i < (image.drop seg.start).length := by
      simp only [Segment.bytes, List.length_take] at fit
      omega
    rw [List.length_drop] at n
    omega
  have member : seg.start + i ∈ checkedEd25519SignEntryStarts := by
    rw [← Option.some.inj ed25519signentryDecodeStartsComplete]
    exact List.mem_range.mpr inside
  have real := ed25519signentryDecodeAtStarts m profile _ member
  have parcel : seg.bytes[i]! = image[seg.start + i]! := by
    rw [getElem!_pos seg.bytes i fit, getElem!_pos image _ inside]
    exact List.getElem_take.trans List.getElem_drop
  unfold ChunkImageDecodeAt at real ⊢
  rw [parcel]
  exact real

structure Placement (seg : Segment) (base : Addr) (s : CPU) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (byteLength seg.leading)
  aligned : s.pc.toNat % 2 = 0
  bytes : loaded (image ++ [fetchSuffix]) base s
  map : RAMWindow base extent
  executable : s.mem.canExec base extent = true
  data : ∀ a ∈ dataEvents seg.code s, a.permitted s.mem = true
  dataRAM : ∀ a ∈ dataEvents seg.code s, RAMWindow a.span.1 a.span.2

theorem Placement.segment {seg : Segment} {base : Addr} {s : CPU} (place : Placement seg base s) :
    SegmentAccess seg.bytes seg.code s (execute seg.code s) := by
  have code : loaded (seg.leading ++ seg.bytes ++ seg.trailing) base s := by
    simpa only [seg.split] using place.bytes
  exact segmentFromLoadedText base seg.leading seg.bytes seg.trailing seg.code place.pc place.aligned
    code extent place.map place.executable seg.within seg.packed place.data place.dataRAM

theorem Placement.native {seg : Segment} {base : Addr} {s : CPU} (place : Placement seg base s)
    {scope : BorrowScope} (grants : ScopedPermissions scope s.mem) :
    BorrowedSailTrace scope.protected s (observePolyCode seg.code s) (execute seg.code s) :=
  borrowedSegment_observed place.segment seg.checked seg.valid seg.sail grants

theorem Placement.paired {seg : Segment} {base left right} (a : Placement seg base left)
    (b : Placement seg base right) {scopeA scopeB : BorrowScope}
    (grantsA : ScopedPermissions scopeA left.mem) (grantsB : ScopedPermissions scopeB right.mem)
    {before after : List Crypto.RISCV64.Reg}
    (flow : publicPath seg.code before = some after) (agreement : PublicFlow before left right) :
    ∃ events, BorrowedSailTrace scopeA.protected left events (execute seg.code left) ∧
      BorrowedSailTrace scopeB.protected right events (execute seg.code right) ∧
      PublicFlow after (execute seg.code left) (execute seg.code right) ∧ events.length = seg.code.length :=
  borrowedSegment_matchedPublic_count a.segment b.segment grantsA grantsB seg.checked seg.valid seg.sail flow agreement

#print axioms Placement.native
#print axioms Placement.paired

end Crypto.Ed25519.Sign.RISCV64
