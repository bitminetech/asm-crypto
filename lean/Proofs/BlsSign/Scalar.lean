import Proofs.BlsSign.Result
import Proofs.BlsSkToPk.Parsed

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsSign

open Crypto.Baseline (Region Address)
open Crypto.BlsSecretKey (KeyBytes keyValue)
open Crypto.BlsSkToPk (accepted accepted_iff parsed parsed_scalar)
open Crypto.HMACSHA256 (stackRegion regionSlice_valid regionSlice_inside)
open Crypto.BlsHashToG2Point (Retained savedAt)
open Crypto.Kzg.FrFromDigest (digestAt digestWords)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open Crypto.BlsXmd.ARM64 (Same)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)

variable {l : Layout} {top ptr addr : Address} {depth saved size : Nat}
  {m n : Arm64.Memory} {key scalar : KeyBytes}

def scalarRegion (addr : Address) : Region := ⟨addr,32⟩

theorem accepted_scalar (ok : accepted key = true) :
    ∃ k, BlsSecretKey.reference key = some k ∧ ofLE k = keyValue key := by
  have h := (accepted_iff key).mp ok
  have bound : keyValue key < 256^32 := lt_trans h.2 (by decide +kernel)
  refine ⟨toLE 32 (keyValue key),?_,?_⟩
  · rw [BlsSecretKey.reference_eq,if_pos h]
  · rw [ofLE_toLE,Nat.mod_eq_of_lt bound]

theorem rejected_scalar (bad : accepted key = false) : BlsSecretKey.reference key = none := by
  unfold accepted at bad
  cases h : BlsSecretKey.reference key <;> simp_all

theorem Space.scalar_valid (v : Space l top depth) (lo : 32 ≤ saved) (hi : saved ≤ depth) :
    (scalarRegion (savedAt top saved)).Valid := by
  have h := regionSlice_valid (stackRegion top saved) 0 32 (v.smaller hi) lo
  change (⟨savedAt top saved + 0#64,32⟩ : Region).Valid at h
  rwa [BitVec.add_zero] at h

theorem scalar_inside (room : (stackRegion top saved).Valid) (lo : 32 ≤ saved)
    (p : Address) : (scalarRegion (savedAt top saved)).Contains p → (stackRegion top saved).Contains p := by
  have h := regionSlice_inside (stackRegion top saved) 0 32 room lo p
  change (⟨savedAt top saved + 0#64,32⟩ : Region).Contains p → _ at h
  rwa [BitVec.add_zero] at h

theorem Frame.key_kept (v : Space l top depth) (h : Frame top depth m n) :
    digestAt n l.key = digestAt m l.key := by
  apply BlsSkToPk.digest_on _ v.valid.key
  intro p hit
  unfold Arm64.Memory.read8
  rw [h.outside p (fun stack => v.key p ⟨stack,hit⟩)]

theorem parsed_access (m : Arm64.Memory) (ptr addr : Address) :
    Retained m (BlsSkToPk.parsed m ptr addr) := by
  rw [BlsSkToPk.parsed_rule]
  split
  · rw [writeLimbs]
    exact ⟨funext (Crypto.HMACSHA256.ARM64.writeWords_perm _ _ _ _),
      Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _⟩
  · exact .refl _

theorem parsed_outside (v : (scalarRegion addr).Valid)
    (p : Address) (h : ¬(scalarRegion addr).Contains p) :
    (BlsSkToPk.parsed m ptr addr).cells p = m.cells p := by
  rw [BlsSkToPk.parsed_rule]
  apply BlsSkToPk.optional_frame
  rw [writeLimbs]
  exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ 4 p
    (Crypto.ARM64.Imported.caller_outside_delta _ v p h)

theorem Frame.parse (v : Space l top depth) (h : Frame top depth m n)
    (lo : 32 ≤ saved) (hi : saved ≤ depth) :
    Frame top depth m (BlsSkToPk.parsed n l.key (savedAt top saved)) := by
  refine ⟨h.access.trans (parsed_access ..),?_⟩
  intro p away
  exact (parsed_outside (v.scalar_valid lo hi) p
    (fun b => away (v.sub hi (scalar_inside (v.smaller hi) lo p b)))).trans (h.outside p away)

theorem scalar_result (h : BlsSecretKey.reference (digestAt m ptr) = some scalar) :
    (readLimbs (BlsSkToPk.parsed m ptr addr) addr).value = ofLE scalar := by
  have ok : accepted (digestAt m ptr) = true := by rw [accepted,h]; rfl
  obtain ⟨k,eq,word⟩ := accepted_scalar ok
  rw [h] at eq
  cases eq
  exact (parsed_scalar _ _ _ ok).trans word.symm

theorem scalar_kept (v : Space l top depth) (lo : 32 ≤ saved) (hi : saved ≤ depth)
    (same : Same m n (stackRegion top saved)) :
    readLimbs n (savedAt top saved) = readLimbs m (savedAt top saved) := by
  have eq := Crypto.P256.PointLoad.read_limbs_on (v.smaller hi) same 0 lo
  change readLimbs n (savedAt top saved + 0#64) = readLimbs m (savedAt top saved + 0#64) at eq
  rwa [BitVec.add_zero] at eq

#print axioms accepted_scalar
#print axioms rejected_scalar
#print axioms Space.scalar_valid
#print axioms scalar_inside
#print axioms Frame.key_kept
#print axioms parsed_access
#print axioms parsed_outside
#print axioms Frame.parse
#print axioms scalar_result
#print axioms scalar_kept

end Crypto.BlsSign
