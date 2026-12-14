import Proofs.AES128CTR.RISCV64SubWord
import Proofs.AES128CTR.RISCV64LeafGeometry
import Proofs.AES128CTR.RISCV64LiteralImage

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice_valid stackRegion stackRegion_valid stackRegion_slice regionSlice_inside disjoint_subsets)

attribute [local irreducible] executeBitslice executeSbox subWordTransposeEntry

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem subword_access_of_regions (base : BitVec 64) (s : CPU)
    (pc : s.pc = expandPC base 0x6c) (aligned : base.toNat % 2 = 0)
    (available : 320 ≤ (s.reg 2#5).toNat) (data : (planeRegion (subWordBuffer s)).Valid)
    (apart : (stackRegion (s.reg 2#5) 320).Disjoint (planeRegion (subWordBuffer s)))
    (literalValid : (constantRegion base).Valid)
    (stackLiterals : (stackRegion (s.reg 2#5) 320).Disjoint (constantRegion base))
    (dataLiterals : (planeRegion (subWordBuffer s)).Disjoint (constantRegion base))
    (loaded : CtrLiteralBytes base s.mem) :
    SubWordAccess s := by
  let forward := subWordForward s
  let middle := subWordMiddle s
  have slice : stackRegion (s.reg 2#5) 16 = Crypto.HMACSHA256.regionSlice (stackRegion (s.reg 2#5) 320) 304 16 :=
    (stackRegion_slice _ 320 304 16 (by decide)).symm
  have small : (stackRegion (s.reg 2#5) 16).Disjoint (planeRegion (subWordBuffer s)) := by
    rw [slice]
    exact disjoint_subsets apart (regionSlice_inside _ _ _ (stackRegion_valid _ _ available)
      (by change _ ≤ 320; decide)) (fun _ h => h)
  have stackValid := stackRegion_valid (s.reg 2#5) 320 available
  have stackInside := regionSlice_inside _ 304 16 stackValid (by change _ ≤ 320; decide)
  have transpose (ready : CPU) (stack : ready.reg 2#5 = s.reg 2#5) (buf : ready.reg 10#5 = subWordBuffer s)
      (inverse : Bool) (direction : ready.reg 11#5 = bitsliceDirectionAddress base inverse)
      (value : ready.mem.read64 (bitsliceDirectionAddress base inverse) = if inverse then 1#64 else 0#64) :
      BitsliceLeafSeparation ready ∧ (ready.mem.read64 (ready.reg 11#5) = if inverse then 1#64 else 0#64) := by
    have fits : (if inverse then 22 else 14) + 8 ≤ (constantRegion base).bytes := by change _ ≤ 30; split <;> omega
    refine ⟨bitslice_separation_of_regions ready (by rw [stack]; omega) (by rw [buf]; exact data)
      (by rw [stack, buf]; exact small) ?_ ?_, by rw [direction]; exact value⟩
    · rw [direction, ← bitslice_direction_slice]
      exact regionSlice_valid _ _ _ literalValid fits
    · rw [stack, slice, direction, ← bitslice_direction_slice]
      exact disjoint_subsets stackLiterals stackInside (regionSlice_inside _ _ _ literalValid fits)
  obtain ⟨first, firstMode, _, _⟩ := subword_transpose_entry base s false pc
  have head : SubWordTransposeAccess s false := by
    have props := transpose _ first.sp first.data false firstMode
      (by rw [first.memory]; exact loaded_bitslice_direction_of_bytes base s.mem loaded false)
    exact ⟨props.1, props.2⟩
  have packed := subword_transpose_effect base s false pc aligned head
  have packedSP : forward.reg 2#5 = s.reg 2#5 := packed.sp
  have packedData : subWordBuffer forward = subWordBuffer s := congrArg (· + 176#64) packedSP
  have second := (subword_sbox_entry base forward packed.cursor).1
  have boxSP := second.sp.trans packedSP
  have boxData := second.data.trans packedData
  have box := sbox_separation_of_regions (subWordSboxEntry forward) (by rw [boxSP]; exact available)
    (by rw [boxData]; exact data) (by rw [boxSP, boxData]; exact apart)
  have substituted := subword_sbox_effect base forward packed.cursor aligned box
  have subSP : middle.reg 2#5 = s.reg 2#5 := substituted.sp.trans packedSP
  have subData : subWordBuffer middle = subWordBuffer s := congrArg (· + 176#64) subSP
  obtain ⟨third, thirdMode, _, _⟩ := subword_transpose_entry base middle true substituted.cursor
  have value : (subWordTransposeEntry middle true).mem.read64 (bitsliceDirectionAddress base true) = 1#64 := by
    rw [third.memory]
    refine (read64_eq_of_cells _ (fun j => ?_)).trans (loaded_bitslice_direction_of_bytes base s.mem loaded true)
    let p := bitsliceDirectionAddress base true + BitVec.ofNat 64 j.val
    have here : (constantRegion base).Contains p := bitslice_direction_byte base true literalValid j
    have away := caller_outside_delta _ data p (fun h => dataLiterals p ⟨h, here⟩)
    have stackAway := caller_outside_delta _ stackValid p (fun h => stackLiterals p ⟨h, here⟩)
    have scratchAway := caller_outside_delta _
      (regionSlice_valid _ 304 16 stackValid (by change _ ≤ 320; decide)) p
      (fun h => stackLiterals p ⟨stackInside p h, here⟩)
    rw [← slice] at scratchAway
    have bufferAway : 64 ≤ (p - subWordBuffer forward).toNat := by rw [packedData]; exact away
    have boxAway : 320 ≤ (p - (forward.reg 2#5 - 320#64)).toNat := by rw [packedSP]; exact stackAway
    have b : middle.mem.cells p = forward.mem.cells p := substituted.bytes p bufferAway boxAway
    have a : forward.mem.cells p = s.mem.cells p := packed.bytes p away scratchAway
    exact b.trans a
  have tail := transpose _ (third.sp.trans subSP) (third.data.trans subData) true thirdMode value
  exact ⟨head, box, ⟨tail.1, tail.2⟩⟩

end Crypto.AES128CTR.RISCV64
