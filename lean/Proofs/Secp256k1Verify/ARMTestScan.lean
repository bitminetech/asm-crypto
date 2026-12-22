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

theorem Scan.test_zeroR (h : Scan base d q 0 96 s)
    (arg : (limbs s).value = d.r) :
    Walk base s (decodedEvents (zeroGate true) s) (runDecoded (zeroGate true) s) 4 ∧
    Scan base d q 0 (if d.r = 0 then 760 else 112) (runDecoded (zeroGate true) s) ∧
    (limbs (runDecoded (zeroGate true) s)).value = d.r := by
  have eff := zero_effect true s h.live
  have replay : LinkedExecution (program base) s (decodedEvents (zeroGate true) s) (runDecoded (zeroGate true) s) := by
    obtain ⟨_,path⟩ := fragment_replay zeroR_checked h.pc h.context.point.code eff.live
    rw [← path.decoded_events]
    exact replay_linked (imageAt := program base) (routine := ()) path (checkStraightLine_permitted zeroR_checked)
  have step := h.advance eff.toSaved eff.memory (next := (if d.r = 0 then 760 else 112)) (by
    rw [eff.pc,h.pc,arg]
    by_cases test : d.r = 0 <;> simp only [test,↓reduceIte,BitVec.add_assoc] <;> rfl) replay (by rw [Crypto.HMACSHA256.ARM64.decodedEvents_length])
  exact ⟨step.1,step.2,by rw [eff.words,arg]⟩

theorem Scan.test_boundR (h : Scan base d q 0 112 s)
    (arg : (limbs s).value = d.r) :
    Walk base s (decodedEvents boundR s) (runDecoded boundR s) 7 ∧
    Scan base d q 0 (if d.r < order then 140 else 760) (runDecoded boundR s) ∧
    (limbs (runDecoded boundR s)).value = d.r := by
  have eff := boundR_effect s h.ready
  have replay : LinkedExecution (program base) s (decodedEvents boundR s) (runDecoded boundR s) := by
    obtain ⟨_,path⟩ := fragment_replay boundR_checked h.pc h.context.point.code eff.live
    rw [← path.decoded_events]
    exact replay_linked (imageAt := program base) (routine := ()) path (checkStraightLine_permitted boundR_checked)
  have step := h.advance eff.toSaved eff.memory (next := (if d.r < order then 140 else 760)) (by
    rw [eff.pc,h.pc,arg]
    by_cases test : d.r < order <;> simp only [test,↓reduceIte,BitVec.add_assoc] <;> rfl) replay (by rw [Crypto.HMACSHA256.ARM64.decodedEvents_length])
  exact ⟨step.1,step.2,by rw [eff.words,arg]⟩

theorem Scan.test_zeroS (h : Scan base d q 1 180 s)
    (arg : (limbs s).value = d.z) :
    Walk base s (decodedEvents (zeroGate false) s) (runDecoded (zeroGate false) s) 4 ∧
    Scan base d q 1 (if d.z = 0 then 760 else 196) (runDecoded (zeroGate false) s) ∧
    (limbs (runDecoded (zeroGate false) s)).value = d.z := by
  have eff := zero_effect false s h.live
  have replay : LinkedExecution (program base) s (decodedEvents (zeroGate false) s) (runDecoded (zeroGate false) s) := by
    obtain ⟨_,path⟩ := fragment_replay zeroS_checked h.pc h.context.point.code eff.live
    rw [← path.decoded_events]
    exact replay_linked (imageAt := program base) (routine := ()) path (checkStraightLine_permitted zeroS_checked)
  have step := h.advance eff.toSaved eff.memory (next := (if d.z = 0 then 760 else 196)) (by
    rw [eff.pc,h.pc,arg]
    by_cases test : d.z = 0 <;> simp only [test,↓reduceIte,Bool.false_eq_true,BitVec.add_assoc] <;> rfl) replay (by rw [Crypto.HMACSHA256.ARM64.decodedEvents_length])
  exact ⟨step.1,step.2,by rw [eff.words,arg]⟩

theorem Scan.test_boundS (h : Scan base d q 1 196 s)
    (arg : (limbs s).value = d.z) :
    Walk base s (decodedEvents boundS s) (runDecoded boundS s) 8 ∧
    Scan base d q 1 (if order / 2 < d.z then 760 else 228) (runDecoded boundS s) ∧
    (limbs (runDecoded boundS s)).value = d.z := by
  have location : (s.pc + 4924#64) = base + 4688#64 + BitVec.ofNat 64 432 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have rights : Reads s.mem (s.pc + 4924#64) := by
    rw [location]
    exact h.grants.table 432 (by decide) (by decide)
  have half : (readLimbs s.mem (s.pc + 4924#64)).value = order / 2 := by
    rw [location]
    exact h.grants.data.half
  have eff := boundS_effect s h.live rights half
  have replay : LinkedExecution (program base) s (decodedEvents boundS s) (runDecoded boundS s) := by
    obtain ⟨_,path⟩ := fragment_replay boundS_checked h.pc h.context.point.code eff.live
    rw [← path.decoded_events]
    exact replay_linked (imageAt := program base) (routine := ()) path (checkStraightLine_permitted boundS_checked)
  have step := h.advance eff.toSaved eff.memory (next := (if order / 2 < d.z then 760 else 228)) (by
    rw [eff.pc,h.pc,arg]
    by_cases test : order / 2 < d.z <;> simp only [test,↓reduceIte,BitVec.add_assoc] <;> rfl) replay (by rw [Crypto.HMACSHA256.ARM64.decodedEvents_length])
  exact ⟨step.1,step.2,by rw [eff.words,arg]⟩

end Crypto.Secp256k1.Verify.ARM64
