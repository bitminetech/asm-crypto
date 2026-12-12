import Proofs.Ed25519Sign.ARM64Schedule

namespace Crypto.Ed25519.Sign.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.Hash.ARM64 (LinkProfile linkedProgram shaRegion shaBase initBase updateBase)
open Crypto.SHA512.ARM64 (initImage)
open Crypto.SHA512Blocks.ARM64.Caller (final)
open Crypto.SHA512Block.ARM64 (blockProgram)
open Crypto.HMACSHA256 (EncodedByteList)

private theorem sameByte {a b : Arm64.Memory} {p : BitVec 64} (same : a.cells p = b.cells p) :
    CellsOnRange a b p 1 := by
  intro i within
  have zero : i = 0 := by omega
  simpa [zero] using same

theorem HashStack.transfer {root a b} (stack : HashStack root a)
    (same : ∀ p, (localFrame root).Contains p → b.cells p = a.cells p) : HashStack root b :=
  ⟨stack.space, stack.aligned,
   fun p hit => (canRead_cells_eq b a p 1 (sameByte (same p hit))).trans (stack.readable p hit),
   fun p hit => (canWrite_cells_eq b a p 1 (sameByte (same p hit))).trans (stack.writable p hit)⟩

theorem HashCounts.transfer {base root a b} (counts : HashCounts base root a)
    (same : ∀ slot p, (hashCount base slot).Contains p → b.cells p = a.cells p) :
    HashCounts base root b := by
  refine ⟨counts.valid, counts.separate, ?_, ?_⟩
  · intro slot p hit
    exact (canRead_cells_eq b a p 1 (sameByte (same slot p hit))).trans (counts.readable slot p hit)
  · intro slot
    refine (readSized_cells_eq b a _ .X64 false ?_).trans (counts.value slot)
    intro i within
    exact same slot _ (caller_region_contains_offset _ (counts.valid slot) i within)

theorem HashMessage.transfer {base root a b msg extent} (input : HashMessage a base root msg extent)
    (same : ∀ p, (⟨base, extent⟩ : Region).Contains p → b.cells p = a.cells p) :
    HashMessage b base root msg extent :=
  ⟨input.valid, input.extentFits, input.aligned, input.layout, input.size,
    input.encoded.preserved input.layout input.size input.valid same,
    fun p hit => (canRead_cells_eq b a p 1 (sameByte (same p hit))).trans (input.readable p hit),
    input.separate, input.countFits⟩

set_option maxRecDepth 15000 in
set_option maxHeartbeats 1500000 in
theorem HashLink.transfer {profile base root a b} (link : HashLink profile base root a)
    (wrapper : ∀ p, (⟨base, (linkedProgram profile base).code.length⟩ : Region).Contains p →
      b.cells p = a.cells p) (wrapperValid : (⟨base, (linkedProgram profile base).code.length⟩ : Region).Valid)
    (sha : ∀ p, (shaRegion profile base).Contains p → b.cells p = a.cells p) :
    HashLink profile base root b := by
  let region := shaRegion profile base
  have text (prog : Program) (off : Nat)
      (address : prog.base = region.base + BitVec.ofNat 64 off)
      (fits : off + prog.code.length ≤ 2352) (code : prog.CodeLoaded a) : prog.CodeLoaded b := by
    apply codeLoaded_of_cells code
    intro i hi
    rw [address, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact sha _ (caller_region_contains_offset _ link.shaValid _ (by change off + i < 2352; omega))
  have word (offset : Nat) (fits : offset + 8 ≤ 2352) :
      b.read64 (region.base + BitVec.ofNat 64 offset) = a.read64 (region.base + BitVec.ofNat 64 offset) := by
    apply readSized_cells_eq b a _ .X64 false
    intro i hi
    change i < 8 at hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact sha _ (caller_region_contains_offset _ link.shaValid _ (by change offset + i < 2352; omega))
  refine ⟨?_, text _ 112 rfl ?_ link.init, text _ 464 rfl ?_ link.final, link.shaValid, link.shaSeparate,
    link.aligned, ?_, ?_, text _ 160 rfl ?_ link.updateText, text _ 704 ?_ ?_ link.blockText, ?_, ?_⟩
  · apply codeLoaded_of_cells link.text
    intro i h
    exact wrapper _ (caller_region_contains_offset _ wrapperValid i h)
  · change 112 + (initImage 0#64).code.length ≤ 2352
    decide +kernel
  · change 464 + (Crypto.SHA512Blocks.ARM64.Caller.final 0#64).code.length ≤ 2352
    decide +kernel
  · intro p hit
    exact (canRead_cells_eq b a p 1 (sameByte (sha p hit))).trans (link.shaRead p hit)
  · intro i
    refine (read8_of_cell _ (sha _ ?_)).trans (link.iv i)
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 2280 = 2280#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ link.shaValid _ (by change 2280 + i.val < 2352; have := i.isLt; omega)
  · change 160 + (Crypto.SHA512Update.ARM64.program 0#64).code.length ≤ 2352
    decide +kernel
  · change region.base + 160#64 + 544#64 = region.base + 704#64
    rw [BitVec.add_assoc]
    rfl
  · change 704 + (blockProgram 0#64).code.length ≤ 2352
    decide +kernel
  · have eq : updateBase profile base + 2184#64 = region.base + 2344#64 := by
      change region.base + 160#64 + 2184#64 = _
      rw [BitVec.add_assoc]
      rfl
    rw [eq] at ⊢
    exact (word 2344 (by decide)).trans (eq ▸ link.single)
  · intro i
    have eq : updateBase profile base + 1480#64 + Crypto.SHA512Block.RISCV64.wordOffset i.val =
        region.base + BitVec.ofNat 64 (1640 + 8 * i.val) := by
      change region.base + 160#64 + 1480#64 + BitVec.ofNat 64 (8 * i.val) = _
      simp only [BitVec.add_assoc, BitVec.ofNat_add]
      rw [← BitVec.add_assoc (160#64)]
      rfl
    rw [eq]
    exact (word _ (by have := i.isLt; omega)).trans (eq ▸ link.table i)

#print axioms HashLink.transfer

end Crypto.Ed25519.Sign.ARM64
