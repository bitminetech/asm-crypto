import Proofs.Ed25519Sign.ARM64RootPoint
import Proofs.Ed25519Sign.ARM64RootHashReduce
import Proofs.Ed25519Sign.ARM64RootProducts

namespace Crypto.Ed25519.Sign.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Reference.SHA512Block (Word)
open Crypto.HMACSHA256 (regionSlice stackRegion_valid regionSlices_disjoint)
open Crypto.Ed25519.ScalarReduce.ARM64 (blockAt blockAt_same_cells)
open EthLib.Base.ByteOrder (ofLE)

def localBlock (s : State) (pos : Nat) := blockAt s.mem (s.sp + BitVec.ofNat 64 pos)

theorem localBlock_zero (s : State) : localBlock s 0 = blockAt s.mem s.sp := by
  simp only [localBlock, BitVec.add_zero]

theorem keepsBlock {base scope initial s out offset} (q : RootCursor base scope initial s offset)
    {written : Word → Prop} (stack : out.sp = s.sp)
    (frame : ∀ p, scope.protected p → ¬written p → out.mem.cells p = s.mem.cells p)
    (owned : ∀ p, (localFrame initial.sp).Contains p → scope.exclusive p)
    (pos : Nat) (fits : 1216 + pos + 32 ≤ 1792)
    (separate : ∀ p, (regionSlice (localFrame initial.sp) (1216 + pos) 32).Contains p → ¬written p) :
    localBlock out pos = localBlock s pos := by
  unfold localBlock
  rw [stack]
  apply blockAt_same_cells
  intro i
  have slot := cursorSlot q pos 32 fits
  have hit := caller_region_contains_offset _ slot.1 i.val i.isLt
  exact frame _ (.inr (owned _ (slot.2 _ hit))) (separate _ (stackSlot q.sp pos 32 ▸ hit))

theorem separateBlock {root p : Word} (valid : 1792 ≤ root.toNat) (pos off size : Nat)
    (leftFit : 1216 + pos + 32 ≤ 1792) (rightFit : off + size ≤ 1792)
    (order : 1216 + pos + 32 ≤ off ∨ off + size ≤ 1216 + pos)
    (left : (regionSlice (localFrame root) (1216 + pos) 32).Contains p)
    (right : (regionSlice (localFrame root) off size).Contains p) : False := by
  have region := stackRegion_valid root 1792 valid
  rcases order with before | after
  · exact regionSlices_disjoint _ _ _ _ _ region before rightFit p ⟨left, right⟩
  · exact regionSlices_disjoint _ _ _ _ _ region after leftFit p ⟨right, left⟩

theorem noncePrefixAt (s : State) (bytes : Vector UInt8 32) (present : localBlock s 32 = bytes)
    (i : Fin (ByteArray.mk bytes.toArray).size) :
    s.mem.read8 (s.sp + BitVec.ofNat 64 HashSlot.nonce.prefixOffset + BitVec.ofNat 64 i.val) =
      (ByteArray.mk bytes.toArray)[i.val]!.toBitVec := by
  have hi : i.val < 32 := by simpa only [ByteArray.size, Vector.size_toArray] using i.isLt
  have eq := congrArg (fun b : Vector UInt8 32 => b[i.val]'hi) present
  simp only [localBlock, blockAt, Vector.getElem_ofFn] at eq
  rw [getElem!_pos (ByteArray.mk bytes.toArray) i.val i.isLt]
  exact congrArg UInt8.toBitVec eq

theorem challengePrefixAt (s : State) (r a : Vector UInt8 32)
    (nonce : localBlock s 64 = r) (pub : localBlock s 96 = a)
    (i : Fin (ByteArray.mk (r ++ a).toArray).size) :
    s.mem.read8 (s.sp + BitVec.ofNat 64 HashSlot.challenge.prefixOffset + BitVec.ofNat 64 i.val) =
      (ByteArray.mk (r ++ a).toArray)[i.val]!.toBitVec := by
  have hi : i.val < 32 + 32 := by simpa only [ByteArray.size, Vector.size_toArray] using i.isLt
  rw [getElem!_pos (ByteArray.mk (r ++ a).toArray) i.val i.isLt]
  change s.mem.read8 (s.sp + 64#64 + BitVec.ofNat 64 i.val) = ((r ++ a)[i.val]'hi).toBitVec
  by_cases lo : i.val < 32
  · rw [Vector.getElem_append_left lo]
    have eq := congrArg (fun b : Vector UInt8 32 => b[i.val]'lo) nonce
    simpa only [localBlock, blockAt, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec] using
      congrArg UInt8.toBitVec eq
  · have high : 32 ≤ i.val := by omega
    have fit : i.val - 32 < 32 := by omega
    rw [Vector.getElem_append_right hi high]
    have eq := congrArg (fun b : Vector UInt8 32 => b[i.val - 32]'fit) pub
    have add : s.sp + BitVec.ofNat 64 96 + BitVec.ofNat 64 (i.val - 32) =
        s.sp + 64#64 + BitVec.ofNat 64 i.val := by
      calc
        _ = (s.sp + 64#64 + 32#64) + BitVec.ofNat 64 (i.val - 32) := by rw [show BitVec.ofNat 64 96 = 64#64 + 32#64 from rfl, ← BitVec.add_assoc]
        _ = _ := by rw [BitVec.add_assoc (s.sp + 64#64), ← show BitVec.ofNat 64 32 = 32#64 from rfl,
          ← BitVec.ofNat_add, show 32 + (i.val - 32) = i.val by omega]
    simpa only [localBlock, blockAt, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec, add] using
      congrArg UInt8.toBitVec eq

theorem point_keepsBlock {base scope initial s out offset} (q : RootCursor base scope initial s offset)
    {slot : Multiply.Slot}
    (result : PointResult (base := base) (scope := scope) (initial := initial) (s := s) (out := out) slot)
    (owned : ∀ p, (localFrame initial.sp).Contains p → scope.exclusive p)
    (pos : Nat) (fits : 1216 + pos + 32 ≤ 1792)
    (outsidePoint : 1216 + pos + 32 ≤ 1216 + 352 ∨ 1216 + 352 + 128 ≤ 1216 + pos)
    (outsideEncoding : 1216 + pos + 32 ≤ 1216 + (encodeSlot slot).output ∨
      1216 + (encodeSlot slot).output + 32 ≤ 1216 + pos) :
    localBlock out pos = localBlock s pos := by
  refine keepsBlock q result.stack result.frame owned pos fits (fun p h hit => ?_)
  rcases hit with (scratch | point) | (encodeScratch | encoding)
  · exact separateBlock q.stack.space pos 0 1216 fits (by decide) (.inr (by omega)) h scratch
  · exact separateBlock q.stack.space pos (1216 + 352) 128 fits (by decide) outsidePoint h point
  · exact separateBlock q.stack.space pos 768 448 fits (by decide) (.inr (by omega)) h encodeScratch
  · exact separateBlock q.stack.space pos (1216 + (encodeSlot slot).output) 32 fits
      (by cases slot <;> decide) outsideEncoding h encoding

theorem hashReduction_keepsBlock {base scope initial s out offset} (q : RootCursor base scope initial s offset)
    {slot : HashSlot} {pfx message : ByteArray}
    (result : HashReductionResult (base := base) (scope := scope) (initial := initial) (s := s) (out := out)
      slot pfx message)
    (owned : ∀ p, (localFrame initial.sp).Contains p → scope.exclusive p)
    (pos : Nat) (fits : 1216 + pos + 32 ≤ 1792)
    (outsideDigest : 1216 + pos + 32 ≤ 1216 + slot.digestOffset ∨
      1216 + slot.digestOffset + 64 ≤ 1216 + pos)
    (outsideReduction : 1216 + pos + 32 ≤ 1216 + (reduceSlot slot).destination ∨
      1216 + (reduceSlot slot).destination + 32 ≤ 1216 + pos) :
    localBlock out pos = localBlock s pos := by
  refine keepsBlock q result.stack result.frame owned pos fits (fun p h hit => ?_)
  rcases hit with (scratch | digest) | (reduceScratch | reduction)
  · exact separateBlock q.stack.space pos 128 1088 fits (by decide) (.inr (by omega)) h scratch
  · exact separateBlock q.stack.space pos (1216 + slot.digestOffset) 64 fits
      (by cases slot <;> decide) outsideDigest h digest
  · exact separateBlock q.stack.space pos 992 224 fits (by decide) (.inr (by omega)) h reduceScratch
  · exact separateBlock q.stack.space pos (1216 + (reduceSlot slot).destination) 32 fits
      (by cases slot <;> decide) outsideReduction h reduction

theorem product_keepsBlock {base scope initial s out offset} (q : RootCursor base scope initial s offset)
    {kind : Scalar.Product}
    (result : ProductResult (base := base) (scope := scope) (initial := initial) (s := s) (out := out) kind)
    (owned : ∀ p, (localFrame initial.sp).Contains p → scope.exclusive p)
    (pos : Nat) (fits : 1216 + pos + 32 ≤ 1792)
    (outsideProduct : 1216 + pos + 32 ≤ 1216 + productPosition kind ∨
      1216 + productPosition kind + 32 ≤ 1216 + pos) :
    localBlock out pos = localBlock s pos :=
  keepsBlock q result.stack result.frame owned pos fits
    (fun p h hit => separateBlock q.stack.space pos (1216 + productPosition kind) 32
      fits (by cases kind <;> decide) outsideProduct h hit)

end Crypto.Ed25519.Sign.ARM64
