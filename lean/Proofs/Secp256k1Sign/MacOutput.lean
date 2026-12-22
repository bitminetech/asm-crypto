import Proofs.Secp256k1Sign.MacState
import Proofs.HMACSHA256.RegionSlice
import Proofs.HMACSHA256.Reference

namespace Crypto.Secp256k1.Sign
open Crypto.HMACSHA256 (stackRegion)
open Crypto.ARM64.Imported (memoryBytes32)
open Crypto.Reference (hmacScratchRequired)
open Crypto.Baseline (Region)
open EthLib.Cryptography.Hash.Hmac (hmac32)
open Arm64 (Memory)

set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

/-- The lower allowance includes the x86 call link. The full interval
    above the MAC ends at the first limb of the private scalar. -/
def MacUntouched (sp p : BitVec 64) : Prop :=
  p.toNat + 896 < sp.toNat ∨
  (sp.toNat ≤ p.toNat ∧ p.toNat < sp.toNat + 192) ∨ sp.toNat + 424 ≤ p.toNat

structure MacOutput (m n : Memory) (sp : BitVec 64) (c : Mac) : Prop where
  tag : memoryBytes32 n (sp + 392#64) = (hmac32 c.k c.m).map UInt8.toBitVec
  kept : ∀ p, MacUntouched sp p → n.cells p = m.cells p

theorem Mac.enough {c : Mac} (small : c.m.size ≤ 97) : hmacScratchRequired c.message ≤ 200 := by
  simp only [Mac.message,hmacScratchRequired]
  omega

theorem MacUntouched.separate {sp p : BitVec 64} (h : MacUntouched sp p)
    (lo : 896 ≤ sp.toNat) (hi : sp.toNat + 424 ≤ 2^64)
    (link frame written : Nat) (lower : link + frame ≤ 896) (len : written ≤ 192) :
    ¬ (stackRegion (sp - BitVec.ofNat 64 link) frame).Contains p ∧
    ¬ (⟨sp + 192#64 + 8#64,written⟩ : Region).Contains p ∧
    ¬ (⟨sp + 392#64,32⟩ : Region).Contains p := by
  have a : (sp - BitVec.ofNat 64 link - BitVec.ofNat 64 frame).toNat = sp.toNat - link - frame := by
    bv_omega
  have b : (sp + 192#64 + 8#64).toNat = sp.toNat + 200 := by bv_omega
  have c : (sp + 392#64).toNat = sp.toNat + 392 := by bv_omega
  simp only [stackRegion,Region.Contains,a,b,c]
  unfold MacUntouched at h
  omega

theorem MacOutput.prefix {m n sp c} (h : MacOutput m n sp c)
    (hi : sp.toNat + 424 ≤ 2^64) (i : Nat) (bound : i < 192) :
    n.cells (sp + BitVec.ofNat 64 i) = m.cells (sp + BitVec.ofNat 64 i) := by
  apply h.kept
  right;left
  bv_omega

theorem MacOutput.preserved {m n sp c} (h : MacOutput m n sp c)
    (hi : sp.toNat + 424 ≤ 2^64) (key : Bool) (p : BitVec 64)
    (away : p.toNat + 896 < sp.toNat ∨ sp.toNat + 424 ≤ p.toNat) :
    (copyTag n sp key).cells p = m.cells p := by
  rw [tag_outside]
  · apply h.kept
    unfold MacUntouched
    tauto
  · cases key <;> simp only [Bool.false_eq_true,if_true,if_false] <;> bv_omega

theorem MacOutput.finish {m n sp k v tail kind sep len} (key : Bool)
    (s : MacState m sp k v tail) (hi : sp.toNat + 424 ≤ 2^64)
    (h : MacOutput (prepareMac kind m sp sep len) n sp ⟨k,macMessage kind v tail sep⟩) :
    let c : Mac := ⟨k,macMessage kind v tail sep⟩
    MacState (copyTag n sp key) sp (if key then c.tag else k) (if key then v else c.tag) tail :=
  s.after_call kind sep len key (h.prefix hi) h.tag

end Crypto.Secp256k1.Sign
