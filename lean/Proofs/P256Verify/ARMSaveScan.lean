import Proofs.P256Verify.ARMScan

namespace Crypto.P256.Verify.ARM64
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open ECDH.ARM64 (run_append)
open Crypto.P256.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Sign.ARM64 (storeWords store_public store_effect reduction reduction_public reduction_effect)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)
open ECDH.ARM64 (Reads)
open Crypto.AES128CTR.ARM64 (PublicRegisters)

attribute [local irreducible] runDecoded decodedEvents
variable {base d} {s t : State} {q : PointMul.Point}

theorem Scan.saveR (h : Scan base d q 0 140 s)
    (arg : (limbs s).value = d.r) :
    Walk base s (decodedEvents (storeWords 544) s) (runDecoded (storeWords 544) s) 3 ∧
    Scan base d q 1 152 (runDecoded (storeWords 544) s) := by
  have eff := store_effect 544 s (h.context.write_slot 544 (by decide))
  have reg : Saved s (runDecoded (storeWords 544) s) := ⟨eff.stack,eff.saved 20 (by decide),
    eff.saved 21 (by decide),
    eff.saved 22 (by decide),
    eff.saved 26 (by decide),
    eff.saved 23 (by decide),
    eff.saved 18 (by decide),eff.live.trans h.live⟩
  have replay : LinkedExecution (program base) s (decodedEvents (storeWords 544) s) (runDecoded (storeWords 544) s) := by
    obtain ⟨_,path⟩ := fragment_replay saveR_checked h.pc h.context.point.code reg.live
    rw [← path.decoded_events]
    exact replay_linked (imageAt := program base) (routine := ()) path (checkStraightLine_permitted saveR_checked)
  have put := Sign.store_limbs eff.memory
  rw [arg] at put
  refine h.store (off := 544) reg (by decide) put (by rw [eff.pc,h.pc,BitVec.add_assoc];rfl) replay (by rw [Crypto.HMACSHA256.ARM64.decodedEvents_length];decide +kernel) ?_
  intro update
  refine ⟨update.point 0 (by decide) (by decide) h.progress.peer,?_,?_,?_⟩
  · exact fun _ => put.value
  · intro lt;omega
  · intro lt;omega

theorem Scan.do_advanceSig (h : Scan base d q 1 152 s) :
    Walk base s (decodedEvents advanceSig s) (runDecoded advanceSig s) 1 ∧
    Scan base d q 1 156 (runDecoded advanceSig s) ∧
    (runDecoded advanceSig s).readReg64 .x15 = d.sig + 32#64 := by
  have reg : Saved s (runDecoded advanceSig s) := by
    rw [advance_effect]
    constructor <;> simp (config := {decide := true}) [State.readReg64,State.writeReg64,State.setPC,RegFile.read,RegFile.write,h.live]
  have replay : LinkedExecution (program base) s (decodedEvents advanceSig s) (runDecoded advanceSig s) := by
    obtain ⟨_,path⟩ := fragment_replay advanceSig_checked h.pc h.context.point.code reg.live
    rw [← path.decoded_events]
    exact replay_linked (imageAt := program base) (routine := ()) path (checkStraightLine_permitted advanceSig_checked)
  have step := h.advance reg (by rw [advance_effect];rfl) (next := 156)
    (by rw [advance_effect];change s.pc + 4#64 = _;rw [h.pc,BitVec.add_assoc];rfl) replay (by rw [Crypto.HMACSHA256.ARM64.decodedEvents_length])
  refine ⟨step.1,step.2,?_⟩
  rw [advance_effect]
  change s.readReg64 .x21 + 32#64 = _
  rw [h.signature]

theorem Scan.saveS (h : Scan base d q 1 224 s)
    (arg : (limbs s).value = d.z) :
    Walk base s (decodedEvents (storeWords 576) s) (runDecoded (storeWords 576) s) 3 ∧
    Scan base d q 2 236 (runDecoded (storeWords 576) s) := by
  have eff := store_effect 576 s (h.context.write_slot 576 (by decide))
  have reg : Saved s (runDecoded (storeWords 576) s) := ⟨eff.stack,eff.saved 20 (by decide),
    eff.saved 21 (by decide),
    eff.saved 22 (by decide),
    eff.saved 26 (by decide),
    eff.saved 23 (by decide),
    eff.saved 18 (by decide),eff.live.trans h.live⟩
  have replay : LinkedExecution (program base) s (decodedEvents (storeWords 576) s) (runDecoded (storeWords 576) s) := by
    obtain ⟨_,path⟩ := fragment_replay saveS_checked h.pc h.context.point.code reg.live
    rw [← path.decoded_events]
    exact replay_linked (imageAt := program base) (routine := ()) path (checkStraightLine_permitted saveS_checked)
  have put := Sign.store_limbs eff.memory
  rw [arg] at put
  refine h.store (off := 576) reg (by decide) put (by rw [eff.pc,h.pc,BitVec.add_assoc];rfl) replay (by rw [Crypto.HMACSHA256.ARM64.decodedEvents_length];decide +kernel) ?_
  intro update
  refine ⟨update.point 0 (by decide) (by decide) h.progress.peer,?_,?_,?_⟩
  · intro _;rw [update.word 544 (by decide) (by decide),h.progress.first (by decide)]
  · exact fun _ => put.value
  · intro lt;omega

theorem Scan.reduceE (h : Scan base d q 2 260 s)
    (arg : (limbs s).value = d.e) :
    Walk base s (decodedEvents reduction s) (runDecoded reduction s) 10 ∧
    Scan base d q 2 300 (runDecoded reduction s) ∧
    (limbs (runDecoded reduction s)).value = d.e % order := by
  obtain ⟨words,eff⟩ := reduction_effect s h.ready
  have reg : Saved s (runDecoded reduction s) := ⟨eff.stack,eff.saved 20 (by decide) (by decide),
    eff.saved 21 (by decide) (by decide),
    eff.saved 22 (by decide) (by decide),
    eff.saved 26 (by decide) (by decide),
    eff.saved 23 (by decide) (by decide),
    eff.saved 18 (by decide) (by decide),eff.live.trans h.live⟩
  have replay : LinkedExecution (program base) s (decodedEvents reduction s) (runDecoded reduction s) := by
    obtain ⟨_,path⟩ := fragment_replay reduceE_checked h.pc h.context.point.code reg.live
    rw [← path.decoded_events]
    exact replay_linked (imageAt := program base) (routine := ()) path (checkStraightLine_permitted reduceE_checked)
  have step := h.advance reg eff.memory (next := 300)
    (by rw [eff.pc,h.pc,BitVec.add_assoc];rfl) replay (by rw [Crypto.HMACSHA256.ARM64.decodedEvents_length])
  exact ⟨step.1,step.2,by rw [words,Sign.reduceOrder_value,show PublicKey.order = order from rfl,arg]⟩

theorem Scan.saveE (h : Scan base d q 2 300 s)
    (arg : (limbs s).value = d.e % order) :
    Walk base s (decodedEvents (storeWords 608) s) (runDecoded (storeWords 608) s) 3 ∧
    Scan base d q 3 312 (runDecoded (storeWords 608) s) := by
  have eff := store_effect 608 s (h.context.write_slot 608 (by decide))
  have reg : Saved s (runDecoded (storeWords 608) s) := ⟨eff.stack,eff.saved 20 (by decide),
    eff.saved 21 (by decide),
    eff.saved 22 (by decide),
    eff.saved 26 (by decide),
    eff.saved 23 (by decide),
    eff.saved 18 (by decide),eff.live.trans h.live⟩
  have replay : LinkedExecution (program base) s (decodedEvents (storeWords 608) s) (runDecoded (storeWords 608) s) := by
    obtain ⟨_,path⟩ := fragment_replay saveE_checked h.pc h.context.point.code reg.live
    rw [← path.decoded_events]
    exact replay_linked (imageAt := program base) (routine := ()) path (checkStraightLine_permitted saveE_checked)
  have put := Sign.store_limbs eff.memory
  rw [arg] at put
  refine h.store (off := 608) reg (by decide) put (by rw [eff.pc,h.pc,BitVec.add_assoc];rfl) replay (by rw [Crypto.HMACSHA256.ARM64.decodedEvents_length];decide +kernel) ?_
  intro update
  refine ⟨update.point 0 (by decide) (by decide) h.progress.peer,?_,?_,?_⟩
  · intro _;rw [update.word 544 (by decide) (by decide),h.progress.first (by decide)]
  · intro _;rw [update.word 576 (by decide) (by decide),h.progress.second (by decide)]
  · exact fun _ => put.value

end Crypto.P256.Verify.ARM64
