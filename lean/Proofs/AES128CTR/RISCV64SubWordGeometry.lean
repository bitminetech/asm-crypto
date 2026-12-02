import Proofs.AES128CTR.RISCV64SubWord
import Proofs.AES128CTR.RISCV64LeafGeometry

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice regionSlice_inside disjoint_subsets)

set_option maxRecDepth 8192 in
theorem subword_access_of_regions (base : BitVec 64) (s : CPU)
    (pc : s.pc = expandPC base 0x6c) (aligned : base.toNat % 2 = 0)
    (available : 320 ≤ (s.reg 2#5).toNat) (data : (planeRegion (subWordBuffer s)).Valid)
    (apart : (stackRegion (s.reg 2#5) 320).Disjoint (planeRegion (subWordBuffer s))) :
    SubWordAccess s := by
  let forward := subWordForward s
  let middle := subWordMiddle s
  have slice : stackRegion (s.reg 2#5) 16 = Crypto.HMACSHA256.regionSlice (stackRegion (s.reg 2#5) 320) 304 16 :=
    (stackRegion_slice _ 320 304 16 (by decide)).symm
  have small : (stackRegion (s.reg 2#5) 16).Disjoint (planeRegion (subWordBuffer s)) := by
    rw [slice]
    exact disjoint_subsets apart (regionSlice_inside _ _ _ (stackRegion_valid _ _ available)
      (by change _ ≤ 320; decide)) (fun _ h => h)
  have transpose (ready : CPU) (stack : ready.reg 2#5 = s.reg 2#5) (buf : ready.reg 10#5 = subWordBuffer s) :
      BitsliceLeafSeparation ready :=
    bitslice_separation_of_regions ready (by rw [stack]; omega) (by rw [buf]; exact data)
      (by rw [stack, buf]; exact small)
  have first := (subword_transpose_entry base s false pc).1
  have head := transpose _ first.sp first.data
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
  have third := (subword_transpose_entry base middle true substituted.cursor).1
  exact ⟨head, box, transpose _ (third.sp.trans subSP) (third.data.trans subData)⟩

end Crypto.AES128CTR.RISCV64
