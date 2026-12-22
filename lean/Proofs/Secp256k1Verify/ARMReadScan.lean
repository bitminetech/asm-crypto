import Proofs.Secp256k1Verify.ARMScan

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open ECDH.ARM64 (run_append)
open Crypto.Secp256k1.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Sign.ARM64 (storeWords store_public store_effect reduction reduction_public reduction_effect)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)
open ECDH.ARM64 (Reads)
open Crypto.AES128CTR.ARM64 (PublicRegisters)

attribute [local irreducible] runDecoded decodedEvents
variable {base d} {s t : State} {q : PointMul.Point}

theorem Scan.readR (h : Scan base d q 0 72 s) :
    Walk base s (decodedEvents (loadInput .firstHalf) s) (runDecoded (loadInput .firstHalf) s) 6 ∧
    Scan base d q 0 96 (runDecoded (loadInput .firstHalf) s) ∧
    (limbs (runDecoded (loadInput .firstHalf) s)).value = d.r := by
  have addr : s.readReg64 (Source.base .firstHalf) = d.sig := h.signature
  have grant : Reads s.mem (s.readReg64 (Source.base .firstHalf)) := by
    rw [addr]
    exact h.grants.first
  have reg := input_saved .firstHalf s h.live grant
  have replay : LinkedExecution (program base) s (decodedEvents (loadInput .firstHalf) s) (runDecoded (loadInput .firstHalf) s) := by
    obtain ⟨_,path⟩ := fragment_replay readR_checked h.pc h.context.point.code reg.live
    rw [← path.decoded_events]
    exact replay_linked (imageAt := program base) (routine := ()) path (checkStraightLine_permitted readR_checked)
  have eff := load_effect .firstHalf s grant
  have step := h.advance reg (by rw [eff];rfl) (next := 96)
    (by rw [eff];change s.pc + 24#64 = _;rw [h.pc,BitVec.add_assoc];rfl) replay (by rw [Crypto.HMACSHA256.ARM64.decodedEvents_length])
  refine ⟨step.1,step.2,?_⟩
  rw [eff,loaded_limbs,digest_words_value,addr,h.grants.data.first]

theorem Scan.readS (h : Scan base d q 1 156 s)
    (arg : s.readReg64 .x15 = d.sig + 32#64) :
    Walk base s (decodedEvents (loadInput .secondHalf) s) (runDecoded (loadInput .secondHalf) s) 6 ∧
    Scan base d q 1 180 (runDecoded (loadInput .secondHalf) s) ∧
    (limbs (runDecoded (loadInput .secondHalf) s)).value = d.z := by
  have addr : s.readReg64 (Source.base .secondHalf) = (d.sig + 32#64) := arg
  have grant : Reads s.mem (s.readReg64 (Source.base .secondHalf)) := by
    rw [addr]
    exact h.grants.second
  have reg := input_saved .secondHalf s h.live grant
  have replay : LinkedExecution (program base) s (decodedEvents (loadInput .secondHalf) s) (runDecoded (loadInput .secondHalf) s) := by
    obtain ⟨_,path⟩ := fragment_replay readS_checked h.pc h.context.point.code reg.live
    rw [← path.decoded_events]
    exact replay_linked (imageAt := program base) (routine := ()) path (checkStraightLine_permitted readS_checked)
  have eff := load_effect .secondHalf s grant
  have step := h.advance reg (by rw [eff];rfl) (next := 180)
    (by rw [eff];change s.pc + 24#64 = _;rw [h.pc,BitVec.add_assoc];rfl) replay (by rw [Crypto.HMACSHA256.ARM64.decodedEvents_length])
  refine ⟨step.1,step.2,?_⟩
  rw [eff,loaded_limbs,digest_words_value,addr,h.grants.data.second]

theorem Scan.readE (h : Scan base d q 2 240 s) :
    Walk base s (decodedEvents (loadInput .digest) s) (runDecoded (loadInput .digest) s) 6 ∧
    Scan base d q 2 264 (runDecoded (loadInput .digest) s) ∧
    (limbs (runDecoded (loadInput .digest) s)).value = d.e := by
  have addr : s.readReg64 (Source.base .digest) = d.hash := h.digest
  have grant : Reads s.mem (s.readReg64 (Source.base .digest)) := by
    rw [addr]
    exact h.grants.hash
  have reg := input_saved .digest s h.live grant
  have replay : LinkedExecution (program base) s (decodedEvents (loadInput .digest) s) (runDecoded (loadInput .digest) s) := by
    obtain ⟨_,path⟩ := fragment_replay readE_checked h.pc h.context.point.code reg.live
    rw [← path.decoded_events]
    exact replay_linked (imageAt := program base) (routine := ()) path (checkStraightLine_permitted readE_checked)
  have eff := load_effect .digest s grant
  have step := h.advance reg (by rw [eff];rfl) (next := 264)
    (by rw [eff];change s.pc + 24#64 = _;rw [h.pc,BitVec.add_assoc];rfl) replay (by rw [Crypto.HMACSHA256.ARM64.decodedEvents_length])
  refine ⟨step.1,step.2,?_⟩
  rw [eff,loaded_limbs,digest_words_value,addr,h.grants.data.hash]

end Crypto.Secp256k1.Verify.ARM64
