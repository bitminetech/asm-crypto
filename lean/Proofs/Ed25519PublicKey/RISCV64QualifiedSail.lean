import Proofs.Ed25519PublicKey.RISCV64QualifiedScope
import Proofs.Ed25519PublicKey.SailEd25519PublicKeyABIDecode
import Proofs.Ed25519PublicKey.RISCV64PublicSegments

namespace Crypto.Ed25519.PublicKey.RISCV64.Qualified

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.Baseline (BorrowScope)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.SHA512Block.RISCV64 (SegmentAccess)

inductive Part where
  | save | expand | multiply | encode | leave

def Part.start : Part → Nat
  | .save => 0
  | .expand => 14
  | .multiply => 18
  | .encode => 23
  | .leave => 26

def Part.count : Part → Nat
  | .save => 14
  | .expand => 4
  | .multiply => 5
  | .encode => 3
  | .leave => 16

def Part.image (part : Part) := (entryImage.drop part.start).take part.count
def Part.leading (part : Part) := entryImage.take part.start
def Part.trailing (part : Part) := entryImage.drop (part.start + part.count)

def Part.code : Part → List Op
  | .save => Crypto.Ed25519.PublicKey.RISCV64.Qualified.save
  | .expand => expandCode
  | .multiply => mulCode
  | .encode => encodeCode
  | .leave => returnCode

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem Part.split (part : Part) : part.leading ++ part.image ++ part.trailing = entryImage := by
  cases part <;> decide +kernel

private theorem Part.within (part : Part) : byteLength part.leading + byteLength part.image + 2 ≤ 96 := by
  cases part <;> decide +kernel

private theorem Part.packed (part : Part) : ∀ parcel ∈ part.image, ChunkPacked parcel := by
  cases part <;> unfold ChunkPacked <;> decide +kernel

private theorem Part.checked (part : Part) : checkFragment part.image 0 part.code = true := by
  cases part <;> decide +kernel

private theorem Part.valid (part : Part) : (part.image.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  cases part <;> decide +kernel

theorem Part.sail (part : Part) (m : Machine) (i : Nat) (profile : DecodeProfile m) (fit : i < part.image.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk part.image m i := by
  have inside : part.start + i < entryImage.length := by
    have n : i < (entryImage.drop part.start).length :=
      by
        have n := fit
        simp only [Part.image, List.length_take] at n
        omega
    rw [List.length_drop] at n
    omega
  have member : part.start + i ∈ checkedEd25519PublicKeyABIStarts := by
    have list := Option.some.inj ed25519publickeyabiDecodeStartsComplete
    rw [← list]
    exact List.mem_range.mpr inside
  have sail := ed25519publickeyabiDecodeAtStarts m profile _ member
  have parcel : part.image[i]! = entryImage[part.start + i]! := by
    rw [getElem!_pos part.image i fit, getElem!_pos entryImage _ inside]
    exact List.getElem_take.trans List.getElem_drop
  unfold ChunkImageDecodeAt at sail ⊢
  rw [parcel]
  exact sail

structure Placement (part : Part) (base : Addr) (s : CPU) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (byteLength part.leading)
  aligned : s.pc.toNat % 2 = 0
  code : loaded entryImage base s
  map : RAMWindow base 96
  executable : s.mem.canExec base 96 = true
  data : ∀ a ∈ dataEvents part.code s, a.permitted s.mem = true
  dataRAM : ∀ a ∈ dataEvents part.code s, RAMWindow a.span.1 a.span.2

theorem Placement.segment {part : Part} {base : Addr} {s : CPU} (place : Placement part base s) :
    SegmentAccess part.image part.code s (execute part.code s) := by
  have code : loaded (part.leading ++ part.image ++ part.trailing) base s := by simpa only [part.split] using place.code
  exact segmentFromLoadedText base part.leading part.image part.trailing part.code place.pc
    place.aligned code 96 place.map place.executable part.within part.packed place.data place.dataRAM

theorem Placement.native {part : Part} {base : Addr} {s : CPU} (place : Placement part base s)
    {sc : BorrowScope} (grants : ScopedPermissions sc s.mem) :
    BorrowedSailTrace sc.protected s (observePolyCode part.code s) (execute part.code s) :=
  borrowedSegment_observed place.segment part.checked part.valid part.sail grants

theorem Placement.paired {part : Part} {base left right} (a : Placement part base left)
    (b : Placement part base right) {scA scB : BorrowScope}
    (grantsA : ScopedPermissions scA left.mem) (grantsB : ScopedPermissions scB right.mem)
    {before after : List Crypto.RISCV64.Reg}
    (flow : publicPath part.code before = some after) (agreement : PublicFlow before left right) :
    ∃ events, BorrowedSailTrace scA.protected left events (execute part.code left) ∧
      BorrowedSailTrace scB.protected right events (execute part.code right) ∧
      PublicFlow after (execute part.code left) (execute part.code right) ∧ events.length = part.code.length :=
  borrowedSegment_matchedPublic_count a.segment b.segment grantsA grantsB part.checked part.valid part.sail flow agreement

end Crypto.Ed25519.PublicKey.RISCV64.Qualified
