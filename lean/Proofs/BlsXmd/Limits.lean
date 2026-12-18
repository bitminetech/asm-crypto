import Proofs.BlsXmd.Agreement

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3500000
namespace Crypto.BlsXmd

open EthLib.Cryptography.Bls (BlsError)
open EthLib.Cryptography.Bls.HashToCurve (expandMessageXmd i2osp strxor oversizeDstPrefix)
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

theorem hash_size (m : ByteArray) : (sha m).size = 32 :=
  (EthLib.Cryptography.Hash.Sha256.hash32 m).size_toArray

theorem digest_eq (m : ByteArray) (bound : m.size < 2^61) :
    ByteArray.mk (Crypto.Reference.digest m).toArray = sha m := by
  rw [Crypto.Reference.digest,if_neg (by omega)]
  rfl

theorem prefix_bytes : oversizeDstPrefix =
    ByteArray.mk #[72,50,67,45,79,86,69,82,83,73,90,69,45,68,83,84,45] := by decide +kernel

theorem i2osp_size (i n : Nat) : (i2osp i n).size = n :=
  (EthLib.Base.ByteOrder.toBE n i).size_toArray

theorem tag_size (dst : ByteArray) : (tag dst).size = if dst.size > 255 then 32 else dst.size := by
  unfold tag
  split
  · exact hash_size _
  · rfl

theorem tag_length (dst : ByteArray) : (tag dst).size ≤ 255 := by
  rw [tag_size]
  split <;> omega

theorem suffix_size (dst : ByteArray) : (tagged dst).size ≤ 256 := by
  rw [tagged,ByteArray.size_append,i2osp_size]
  have := tag_length dst
  omega

theorem seed_size (msg dst : ByteArray) (n : Nat) :
    (seedInput msg dst n).size = 67 + msg.size + (tagged dst).size := by
  simp only [seedInput,ByteArray.size_append,i2osp_size]
  change 64 + msg.size + 2 + 1 + _ = _
  omega

theorem prev_size (seed suffix : ByteArray) (i : Nat) : (generated seed suffix i).2.size = 32 := by
  cases i with
  | zero => exact hash_size _
  | succ i => rw [step_generated];exact hash_size _

theorem stream_zero (seed suffix : ByteArray) : stream seed suffix 0 = first seed suffix := by
  change ByteArray.empty ++ first seed suffix = _
  rw [ByteArray.empty_append]

theorem stream_step (seed suffix : ByteArray) (i : Nat) :
    stream seed suffix (i+1) = stream seed suffix i ++ (generated seed suffix (i+1)).2 := by
  simp only [stream,step_generated,step,Array.foldl_push]

theorem stream_size (seed suffix : ByteArray) (i : Nat) : (stream seed suffix i).size = 32 * (i+1) := by
  induction i with
  | zero => rw [stream_zero];exact hash_size _
  | succ i ih =>
    rw [stream_step,ByteArray.size_append,ih,prev_size]
    omega

theorem expansion_size (msg dst : ByteArray) (n : Nat) : (expansion msg dst n).size = n := by
  rw [expansion,ByteArray.size_extract,stream_size,blocks]
  omega

theorem success (m d : ByteArray) (n work output : Nat)
    (length : n ≤ maxLength) (space : required m.size d.size ≤ work) (fits : 24+n ≤ output) :
    result m d n work output = (0#64,some (expansion m d n)) := by
  simp only [result,status,if_neg (show ¬ n > maxLength by omega),
    if_neg (show ¬(work < required m.size d.size ∨ output < 24+n) by omega),ethlib m d n length]
  rfl

theorem length_failure (m d : ByteArray) (n work output : Nat) (large : maxLength < n) :
    result m d n work output = (11#64,none) := by
  unfold result status
  rw [if_pos large]
  rfl

theorem capacity_failure (m d : ByteArray) (n work output : Nat) (length : n ≤ maxLength)
    (small : work < required m.size d.size ∨ output < 24+n) :
    result m d n work output = (1#64,none) := by
  unfold result status
  rw [if_neg (by omega : ¬ n > maxLength),if_pos small]
  rfl

#print axioms hash_size
#print axioms digest_eq
#print axioms prefix_bytes
#print axioms i2osp_size
#print axioms tag_size
#print axioms tag_length
#print axioms suffix_size
#print axioms seed_size
#print axioms prev_size
#print axioms stream_zero
#print axioms stream_step
#print axioms stream_size
#print axioms expansion_size
#print axioms success
#print axioms length_failure
#print axioms capacity_failure

end Crypto.BlsXmd
