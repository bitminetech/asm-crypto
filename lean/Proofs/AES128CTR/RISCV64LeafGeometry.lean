import Proofs.AES128CTR.RISCV64EncryptRound
import Proofs.AES128CTR.RISCV64BitsliceLeaf
import Proofs.AES128CTR.RegionGeometry

namespace Crypto.AES128CTR.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_valid regionSlice_inside disjoint_subsets)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)

def planeRegion (ptr : BitVec 64) : Region := ⟨ptr, 64⟩

theorem plane_region_byte (ptr : BitVec 64) (valid : (planeRegion ptr).Valid) (i j : Fin 8) :
    (planeRegion ptr).Contains (mixLaneAddress ptr i + BitVec.ofNat 64 j.val) := by
  rw [mixLaneAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by change _ < 64; have := i.isLt; have := j.isLt; omega)

theorem plane_region_outside {ptr : BitVec 64} {r : Region}
    (valid : (planeRegion ptr).Valid) (validRegion : r.Valid) (apart : (planeRegion ptr).Disjoint r) (i j : Fin 8) :
    r.bytes ≤ (mixLaneAddress ptr i + BitVec.ofNat 64 j.val - r.base).toNat :=
  caller_outside_delta _ validRegion _ (fun h => apart _ ⟨plane_region_byte _ valid i j, h⟩)

theorem bitslice_separation_of_regions (s : CPU) (available : 16 ≤ (s.reg 2#5).toNat)
    (valid : (planeRegion (s.reg 10#5)).Valid)
    (apart : (stackRegion (s.reg 2#5) 16).Disjoint (planeRegion (s.reg 10#5)))
    (direction : (⟨s.reg 11#5, 8⟩ : Region).Valid)
    (stackDirection : (stackRegion (s.reg 2#5) 16).Disjoint ⟨s.reg 11#5, 8⟩) : BitsliceLeafSeparation s := by
  have stack : (stackRegion (s.reg 2#5) 16).Valid := stackRegion_valid _ _ available
  constructor
  · intro i j
    exact plane_region_outside valid stack (regions_disjoint_swap apart) i j
  · intro j
    exact region_byte_outside direction stack (regions_disjoint_swap stackDirection) _ j.isLt
  · intro i j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact region_byte_outside stack valid apart _ (by change _ < 16; have := i.isLt; have := j.isLt; omega)

theorem sbox_separation_of_regions (s : CPU) (available : 320 ≤ (s.reg 2#5).toNat)
    (valid : (planeRegion (s.reg 10#5)).Valid)
    (apart : (stackRegion (s.reg 2#5) 320).Disjoint (planeRegion (s.reg 10#5))) : SboxLeafSeparation s := by
  let stack := stackRegion (s.reg 2#5) 320
  let saved := regionSlice stack 256 64
  have stackValid : stack.Valid := stackRegion_valid _ _ available
  have savedValid : saved.Valid := regionSlice_valid stack 256 64 stackValid (by change _ ≤ 320; decide)
  have savedApart : saved.Disjoint (planeRegion (s.reg 10#5)) :=
    disjoint_subsets apart (regionSlice_inside stack 256 64 stackValid (by change _ ≤ 320; decide)) (fun _ h => h)
  constructor
  · intro i j
    exact plane_region_outside valid savedValid (regions_disjoint_swap savedApart) i j
  · intro i j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact region_byte_outside savedValid valid savedApart _ (by change _ < 64; have := i.isLt; have := j.isLt; omega)

theorem mix_separation_of_regions (s : CPU) (available : 112 ≤ (s.reg 2#5).toNat)
    (dataValid : (planeRegion (s.reg 10#5)).Valid) (keyValid : (planeRegion (s.reg 11#5)).Valid)
    (stackData : (stackRegion (s.reg 2#5) 112).Disjoint (planeRegion (s.reg 10#5)))
    (stackKey : (stackRegion (s.reg 2#5) 112).Disjoint (planeRegion (s.reg 11#5)))
    (keyData : (planeRegion (s.reg 11#5)).Disjoint (planeRegion (s.reg 10#5))) : MixLeafAccess s := by
  let stack := stackRegion (s.reg 2#5) 112
  let scratch := regionSlice stack 0 64
  have stackValid : stack.Valid := stackRegion_valid _ _ available
  have scratchValid : scratch.Valid := regionSlice_valid stack 0 64 stackValid (by change _ ≤ 112; decide)
  have scratchApart : scratch.Disjoint (planeRegion (s.reg 10#5)) :=
    disjoint_subsets stackData (regionSlice_inside stack 0 64 stackValid (by change _ ≤ 112; decide)) (fun _ h => h)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact plane_region_outside dataValid stackValid (regions_disjoint_swap stackData)
  · intro _ i j k
    have away := regions_lane_outside scratchValid dataValid scratchApart i j k (by change 64 ≤ 64; decide) (by change 64 ≤ 64; decide)
    simpa only [scratch, stack, regionSlice, stackRegion, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, mixLaneAddress, mixStack] using away
  · intro i j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact region_byte_outside stackValid dataValid stackData _ (by change _ < 112; have := i.isLt; have := j.isLt; omega)
  · exact plane_region_outside keyValid stackValid (regions_disjoint_swap stackKey)
  · intro i j
    exact plane_region_outside keyValid dataValid keyData i j

set_option maxRecDepth 8192 in
theorem encrypt_round_access_of_regions (base : BitVec 64) (s : CPU) (n : Fin 10)
    (pc : s.pc = encryptPC base 0x54) (aligned : base.toNat % 2 = 0)
    (index : encryptRoundRegister s = BitVec.ofNat 64 (n.val + 1))
    (available : 320 ≤ (s.reg 2#5).toNat)
    (dataValid : (planeRegion (encryptDataRegister s)).Valid) (keyValid : (planeRegion (encryptRoundKey s n)).Valid)
    (stackData : (stackRegion (s.reg 2#5) 320).Disjoint (planeRegion (encryptDataRegister s)))
    (stackKey : (stackRegion (s.reg 2#5) 320).Disjoint (planeRegion (encryptRoundKey s n)))
    (keyData : (planeRegion (encryptRoundKey s n)).Disjoint (planeRegion (encryptDataRegister s))) :
    EncryptRoundAccess s n := by
  let entry := encryptSboxEntry s
  let sub := encryptSubstituted s
  let ready := encryptMixEntry sub
  have first := encrypt_sbox_call_effect base s pc
  have firstStack := first.registers 2#5 (Or.inl rfl)
  have subBytes := sbox_separation_of_regions entry (by rw [firstStack]; exact available)
    (by rw [first.data]; exact dataValid) (by rw [firstStack, first.data]; exact stackData)
  obtain ⟨_, _, subPC, subSP, subSaves, _⟩ := sbox_leaf_effect entry subBytes
  have afterSub : sub.pc = encryptPC base 0x5a := by
    change (executeSbox entry).pc = _
    rw [subPC, first.link, encrypt_sbox_return base aligned]
  have subStack : sub.reg 2#5 = s.reg 2#5 := subSP.trans firstStack
  have subSchedule : encryptScheduleRegister sub = encryptScheduleRegister s :=
    (subSaves 1).trans (first.registers _ (Or.inr (Or.inl rfl)))
  have subData : encryptDataRegister sub = encryptDataRegister s :=
    (subSaves 2).trans (first.registers _ (Or.inr (Or.inr (Or.inl rfl))))
  have subIndex : encryptRoundRegister sub = encryptRoundRegister s :=
    (subSaves 3).trans (first.registers _ (Or.inr (Or.inr (Or.inr rfl))))
  obtain ⟨second, key, _⟩ := encrypt_mix_call_effect base sub n afterSub (subIndex.trans index)
  have mixSP : ready.reg 2#5 = s.reg 2#5 := (second.registers 2#5 (Or.inl rfl)).trans subStack
  have mixData : ready.reg 10#5 = encryptDataRegister s := second.data.trans subData
  have mixKey : ready.reg 11#5 = encryptRoundKey s n := by
    rw [show ready.reg 11#5 = _ from key, encryptRoundKey, encryptRoundKey, show sub.reg 9#5 = s.reg 9#5 from subSchedule]
  have stackValid : (stackRegion (s.reg 2#5) 320).Valid := stackRegion_valid _ _ available
  have mixRegion : stackRegion (s.reg 2#5) 112 = regionSlice (stackRegion (s.reg 2#5) 320) 208 112 := by
    symm
    exact Crypto.HMACSHA256.stackRegion_slice _ 320 208 112 (by decide)
  have smaller : ∀ p, (stackRegion (s.reg 2#5) 112).Contains p → (stackRegion (s.reg 2#5) 320).Contains p := by
    rw [mixRegion]
    exact regionSlice_inside _ _ _ stackValid (by change _ ≤ 320; decide)
  have mix := mix_separation_of_regions ready (by rw [mixSP]; omega)
    (by rw [mixData]; exact dataValid) (by rw [mixKey]; exact keyValid)
    (by rw [mixSP, mixData]; exact disjoint_subsets stackData smaller (fun _ h => h))
    (by rw [mixSP, mixKey]; exact disjoint_subsets stackKey smaller (fun _ h => h))
    (by rw [mixKey, mixData]; exact keyData)
  exact ⟨subBytes, mix, fun i j => ⟨plane_region_outside keyValid dataValid keyData i j,
    plane_region_outside keyValid stackValid (regions_disjoint_swap stackKey) i j⟩⟩

end Crypto.AES128CTR.RISCV64
