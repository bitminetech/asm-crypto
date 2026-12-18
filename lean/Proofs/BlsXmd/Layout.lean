import Proofs.BlsXmd.Stream

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3500000
namespace Crypto.BlsXmd

open EthLib.Cryptography.Bls (BlsError)
open EthLib.Cryptography.Bls.HashToCurve (expandMessageXmd i2osp strxor oversizeDstPrefix)
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

open Crypto.Reference (ByteList)

/-- SHA-256 has a 64-bit bit count. Only actual preimages have a size limit. -/
structure HashDomain (m d : ByteArray) : Prop where
  dst : 17 + d.size < 2^61
  msg : 67 + m.size + (tagged d).size < 2^61

/-- Header, two digests, DST', length slot and the ByteList supplied to SHA-256. -/
def workspace (m d : Nat) : Nat := 368 + max (323 + m) (17 + d)

def packet (input : ByteArray) : ByteList := ⟨24 + input.size,24,input⟩

def outputList (capacity : Nat) (m d : ByteArray) (n : Nat) : ByteList :=
  ⟨capacity,24,expansion m d n⟩

variable {m d : ByteArray} {n capacity : Nat}

theorem packet_valid (input : ByteArray) : (packet input).WellFormed := by
  simp [ByteList.WellFormed,packet]

theorem output_valid (fits : 24+n ≤ capacity) : (outputList capacity m d n).WellFormed := by
  simp only [ByteList.WellFormed,outputList,expansion_size]
  exact ⟨Nat.le_refl _,trivial,by omega,by omega⟩

theorem oversize_size : (oversizeDstPrefix ++ d).size = 17 + d.size := by
  rw [ByteArray.size_append,prefix_bytes]
  rfl

theorem workspace_required (len dst : Nat) :
    workspace len dst ≤ 696 + len + dst ∧ 696 + len + dst ≤ required len dst := by
  unfold workspace required
  omega

theorem inner_workspace (len dst work : Nat) (space : 4088 + len + dst ≤ work) :
    1704 + (696 + len + dst) ≤ work ∧ workspace len dst ≤ 696 + len + dst := by
  exact ⟨by omega,(workspace_required _ _).1⟩

/-- Access to the actual size field of the packet starts 344 bytes from work. -/
structure Fits (capacity : Nat) (input : ByteArray) : Prop where
  layout : (packet input).WellFormed
  bounded : input.size < 2^61
  extent : 344 + (packet input).size ≤ capacity

theorem Fits.agreement {input : ByteArray} (ok : Fits capacity input) :
    ByteArray.mk (Crypto.Reference.sha256 (packet input)).2.toArray = sha input :=
  digest_eq input ok.bounded

theorem Fits.monotone {input : ByteArray} {larger : Nat}
    (ok : Fits capacity input) (le : capacity ≤ larger) : Fits larger input :=
  ⟨ok.layout,ok.bounded,Nat.le_trans ok.extent le⟩

theorem fits_dst (dom : HashDomain m d) :
    Fits (workspace m.size d.size) (oversizeDstPrefix ++ d) := by
  refine ⟨packet_valid _,?_,?_⟩
  · rw [oversize_size];exact dom.dst
  · simp only [packet,oversize_size,workspace]
    omega

theorem fits_seed (dom : HashDomain m d) (n : Nat) :
    Fits (workspace m.size d.size) (seedInput m d n) := by
  refine ⟨packet_valid _,?_,?_⟩
  · rw [seed_size];exact dom.msg
  · simp only [packet,seed_size,workspace]
    have := suffix_size d
    omega

theorem fits_block (m d : ByteArray) (n i : Nat) :
    Fits (workspace m.size d.size) (preimage (sha (seedInput m d n)) (tagged d) i) := by
  have := suffix_size d
  refine ⟨packet_valid _,?_,?_⟩
  · rw [preimage_size _ _ _ (hash_size _)]
    omega
  · simp only [packet,preimage_size _ _ _ (hash_size _),workspace]
    omega

theorem tag_slot (d : ByteArray) : 72 + (tagged d).size ≤ 336 := by
  have := suffix_size d
  omega

theorem copy_fits (n i : Nat) (hi : i < rounds n) :
    24 + 32*i + amount n i ≤ 24+n ∧ amount n i ≤ 32 := by
  have := position n i hi
  unfold written at this
  unfold amount
  omega

theorem packet_address (base : Nat) (align : base % 8 = 0) :
    (base+8)%8 = 0 ∧ (base+40)%8 = 0 ∧ (base+72)%8 = 0 ∧
    (base+336)%8 = 0 ∧ (base+344)%8 = 0 ∧ (base+368)%8 = 0 := by omega

theorem rounds_bound (valid : n ≤ maxLength) : rounds n ≤ 255 := by
  have := (block_limit n).mpr valid
  unfold rounds
  omega

#print axioms packet_valid
#print axioms output_valid
#print axioms oversize_size
#print axioms workspace_required
#print axioms inner_workspace
#print axioms Fits.agreement
#print axioms Fits.monotone
#print axioms fits_dst
#print axioms fits_seed
#print axioms fits_block
#print axioms tag_slot
#print axioms copy_fits
#print axioms packet_address
#print axioms rounds_bound

end Crypto.BlsXmd
