import Proofs.BlsXmd.Limits

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3500000
namespace Crypto.BlsXmd

open EthLib.Cryptography.Bls (BlsError)
open EthLib.Cryptography.Bls.HashToCurve (expandMessageXmd i2osp strxor oversizeDstPrefix)
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

/-- Zero-based digest index. Even an empty expansion computes the first digest. -/
def rounds (n : Nat) := blocks n - 1 + 1
def written (n i : Nat) := min n (32*i)
def amount (n i : Nat) := min (n - 32*i) 32

def chunk (seed suffix : ByteArray) (i : Nat) := (generated seed suffix i).2

def previous (seed suffix : ByteArray) : Nat → ByteArray
  | 0 => seed
  | i+1 => strxor seed (chunk seed suffix i)

def preimage (seed suffix : ByteArray) (i : Nat) := previous seed suffix i ++ i2osp (i+1) 1 ++ suffix

def emitted (seed suffix : ByteArray) (n : Nat) : Nat → ByteArray
  | 0 => ByteArray.empty
  | i+1 => (stream seed suffix i).extract 0 n

variable (seed suffix : ByteArray) (n i : Nat)

theorem rounds_positive : 0 < rounds n := Nat.succ_pos _

theorem counter (valid : n ≤ maxLength) (hi : i < rounds n) : i+1 ≤ 255 := by
  have := (block_limit n).mpr valid
  unfold rounds at hi
  omega

theorem copy_count : written n (i+1) = written n i + amount n i := by
  unfold written amount
  omega

theorem advance_iff : written n (i+1) < n ↔ i+1 < rounds n := by
  unfold written rounds blocks
  omega

theorem position (hi : i < rounds n) : written n i = 32*i := by
  unfold written
  unfold rounds blocks at hi
  omega

theorem chunk_hash : chunk seed suffix i = sha (preimage seed suffix i) := by
  cases i with
  | zero => rfl
  | succ i => rw [chunk, step_generated];rfl

theorem xor_size (a b : ByteArray) : (strxor a b).size = min a.size b.size := by
  change (Array.zipWith (· ^^^ ·) a.data b.data).size = _
  rw [Array.size_zipWith]
  rfl

theorem preimage_size (h : seed.size = 32) :
    (preimage seed suffix i).size = 33 + suffix.size := by
  have prev : (previous seed suffix i).size = 32 := by
    cases i with
    | zero => exact h
    | succ i => rw [previous,xor_size,h,chunk,prev_size];rfl
  rw [preimage,ByteArray.size_append,ByteArray.size_append,prev,i2osp_size]

theorem emitted_size : (emitted seed suffix n i).size = written n i := by
  cases i with
  | zero => simp [emitted,written]
  | succ i => rw [emitted,ByteArray.size_extract,stream_size,Nat.sub_zero];rfl

theorem truncate (a : ByteArray) (size : a.size = 32) (l : Nat) :
    a.extract 0 l = a.extract 0 (min l 32) := by
  have cap := ByteArray.extract_extract (a := a) (i := 0) (j := a.size) (k := 0) (l := l)
  rw [← size]
  simpa only [ByteArray.extract_zero_size,Nat.zero_add] using cap

theorem append_chunk : emitted seed suffix n (i+1) =
    emitted seed suffix n i ++ (sha (preimage seed suffix i)).extract 0 (amount n i) := by
  rw [← chunk_hash]
  cases i with
  | zero =>
    simp only [emitted,stream_zero,ByteArray.empty_append,amount,Nat.mul_zero,Nat.sub_zero]
    exact truncate _ (prev_size seed suffix 0) n
  | succ i =>
    simp only [emitted]
    rw [stream_step,ByteArray.extract_append,stream_size,Nat.zero_sub,
      truncate _ (prev_size _ _ _) (n - 32 * (i+1))]
    rfl

theorem complete (m d : ByteArray) :
    emitted (sha (seedInput m d n)) (tagged d) n (rounds n) = expansion m d n := rfl

#print axioms rounds_positive
#print axioms counter
#print axioms copy_count
#print axioms advance_iff
#print axioms position
#print axioms chunk_hash
#print axioms xor_size
#print axioms preimage_size
#print axioms emitted_size
#print axioms truncate
#print axioms append_chunk
#print axioms complete

end Crypto.BlsXmd
