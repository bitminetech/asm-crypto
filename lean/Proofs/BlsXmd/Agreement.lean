import Reference.BlsXmd

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3500000
namespace Crypto.BlsXmd

open EthLib.Cryptography.Bls (BlsError)
open EthLib.Cryptography.Bls.HashToCurve (expandMessageXmd i2osp strxor oversizeDstPrefix)
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

def tag (dst : ByteArray) := if dst.size > 255 then sha (oversizeDstPrefix ++ dst) else dst

def tagged (dst : ByteArray) := tag dst ++ i2osp (tag dst).size 1

def blocks (n : Nat) := (n + 31) / 32

def seedInput (msg dst : ByteArray) (n : Nat) :=
  ByteArray.mk (Array.replicate 64 0) ++ msg ++ i2osp n 2 ++ i2osp 0 1 ++ tagged dst

def first (seed suffix : ByteArray) := sha (seed ++ i2osp 1 1 ++ suffix)

def block (seed suffix prev : ByteArray) (i : Nat) :=
  sha (strxor seed prev ++ i2osp i 1 ++ suffix)

abbrev State := MProd (Array ByteArray) ByteArray

def initial (seed suffix : ByteArray) : State := ⟨#[first seed suffix],first seed suffix⟩

def step (seed suffix : ByteArray) (state : State) (i : Nat) : State :=
  let next := block seed suffix state.2 i
  ⟨state.1.push next,next⟩

def generated (seed suffix : ByteArray) (more : Nat) : State :=
  (List.range' 2 more).foldl (step seed suffix) (initial seed suffix)

def stream (seed suffix : ByteArray) (more : Nat) :=
  (generated seed suffix more).1.foldl (· ++ ·) ByteArray.empty

def expansion (msg dst : ByteArray) (n : Nat) :=
  (stream (sha (seedInput msg dst n)) (tagged dst) (blocks n - 1)).extract 0 n

theorem step_generated (seed suffix : ByteArray) (more : Nat) :
    generated seed suffix (more+1) =
      step seed suffix (generated seed suffix more) (more+2) := by
  simp only [generated,List.range'_concat,List.foldl_append,List.foldl_cons,List.foldl_nil,
    Nat.one_mul,Nat.add_comm 2 more]

theorem block_limit (n : Nat) : blocks n ≤ 255 ↔ n ≤ maxLength := by
  unfold blocks maxLength
  omega

theorem ethlib (msg dst : ByteArray) (n : Nat) (fits : n ≤ maxLength) :
    reference msg dst n = .ok (expansion msg dst n) := by
  have ok : ¬ n > 65535 := by unfold maxLength at fits;omega
  have room : ¬ (n + 32 - 1) / 32 > 255 := by
    have := (block_limit n).mpr fits
    unfold blocks at this
    omega
  simp only [reference,expandMessageXmd,EthLib.Cryptography.Hash.Sha256.DIGEST_SIZE_BYTES,
    if_neg ok,if_neg room,pure_bind,Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl]
  have size : [2:(n + 32 - 1) / 32 + 1].size = blocks n - 1 := by
    change (((n + 32 - 1) / 32 + 1 - 2 + 1 - 1) / 1) = _
    unfold blocks
    omega
  rw [size]
  rfl

#print axioms step_generated
#print axioms block_limit
#print axioms ethlib

end Crypto.BlsXmd
