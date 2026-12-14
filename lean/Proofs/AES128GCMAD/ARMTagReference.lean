import Proofs.AES128GCMAD.ARMTag
import Proofs.AES128GCMAD.TagCheck
import Proofs.AES128GCMAD.ARMCalls
import Proofs.AES128GCMAE.ARMHashCompose

namespace Crypto.AES128GCMAD.ARM64

open Arm64
open Crypto.Reference
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.AES128GCMAE.ARM64 (Addr blockAt limbs_block_value)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted fragment_replay run_append)
open AES128GHASH.ARM64 (limbsAt)

def suppliedAddress (base : Addr) (sealed : ByteList) : Addr :=
  base + BitVec.ofNat 64 (sealed.offset + (sealed.bytes.size - 16))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem supplied_tag_block {m : Arm64.Memory} {base : Addr} {sealed : ByteList}
    (encoded : EncodedByteList m base sealed) (hasTag : 16 ≤ sealed.bytes.size) :
    blockAt m (suppliedAddress base sealed) = suppliedTag sealed.bytes hasTag := by
  apply Vector.ext
  intro i bound
  have extracted : i < (gcmSuppliedTag sealed.bytes).size := by rw [gcmSuppliedTag_size _ hasTag]; exact bound
  have present := ByteArray.getElem_extract_aux (xs := sealed.bytes) (start := sealed.bytes.size - 16)
    (stop := sealed.bytes.size) (i := i) (by exact extracted)
  have read := encoded.bytes ⟨sealed.bytes.size - 16 + i, present⟩
  simp only [blockAt, Vector.getElem_ofFn, suppliedTag, Vector.getElem_mk, ← ByteArray.getElem_eq_getElem_data]
  change UInt8.ofBitVec (m.read8 (suppliedAddress base sealed + BitVec.ofNat 64 i)) =
    (sealed.bytes.extract (sealed.bytes.size - 16) sealed.bytes.size)[i]'(by exact extracted)
  rw [ByteArray.getElem_extract]
  simp only [suppliedAddress, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  rw [show m.read8 (base + BitVec.ofNat 64 (sealed.offset + (sealed.bytes.size - 16 + i))) =
    sealed.bytes[sealed.bytes.size - 16 + i]!.toBitVec from read]
  rw [UInt8.ofBitVec_toBitVec]
  exact getElem!_pos sealed.bytes (sealed.bytes.size - 16 + i) present

theorem tag_difference_matches (s : State) (schedule : AES128Schedule) (iv : GcmIv) (sealed associated : ByteList)
    (base : Addr) (encoded : EncodedByteList s.mem base sealed) (hasTag : 16 ≤ sealed.bytes.size)
    (placed : tagAddress s = suppliedAddress base sealed)
    (expected : @Eq (BitVec 128) (rev64 (s.readReg64 .x9) ++ rev64 (s.readReg64 .x10))
      (gcmBlockValue (gcmTag schedule iv associated.bytes (gcmEncryptedPayload sealed.bytes)))) :
    gcmTagMatches schedule iv sealed.bytes associated.bytes ↔ tagDiff s = 0#64 := by
  obtain tagMemory := supplied_tag_block encoded hasTag
  have supplied : @Eq (BitVec 128) (rev64 (s.mem.read64 (tagAddress s)) ++ rev64 (s.mem.read64 (tagAddress s + 8#64)))
      (gcmBlockValue (suppliedTag sealed.bytes hasTag)) := by
    change (limbsAt s.mem (tagAddress s)).pack = _
    rw [limbs_block_value, placed, tagMemory]
  exact tagMatches_iff_native_words schedule iv sealed.bytes associated.bytes hasTag _ _ _ _ expected supplied

theorem tag_gate_reference {wrapper : Addr} (call : Invocation wrapper) (s : State)
    (loaded : CodeLoaded wrapper s.mem) (active : s.status = .Running) (pc : s.pc = wrapper + 0x140#64)
    (base : Addr) (encoded : EncodedByteList s.mem base call.sealed) (hasTag : 16 ≤ call.sealed.bytes.size)
    (placed : tagAddress s = suppliedAddress base call.sealed)
    (lo : s.mem.canRead (tagAddress s) 8 = true) (hi : s.mem.canRead (tagAddress s + 8#64) 8 = true)
    (expected : @Eq (BitVec 128) (rev64 (s.readReg64 .x9) ++ rev64 (s.readReg64 .x10))
      (gcmBlockValue (gcmTag (aes128Expand call.key) call.iv call.associated.bytes (gcmEncryptedPayload call.sealed.bytes)))) :
    let out := runDecoded (tagDifference ++ [tagBranch]) s
    ∃ events, LinkedExecution (imageAt wrapper) s events out ∧
      out.pc = wrapper + (if gcmTagMatches (aes128Expand call.key) call.iv call.sealed.bytes call.associated.bytes
        then 0x15c#64 else 0x188#64) ∧
      out.readReg64 .x0 = 3#64 ∧ out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = .Running ∧
      events = tagTestEvents s.pc s.sp (tagAddress s) out.pc := by
  let out := runDecoded (tagDifference ++ [tagBranch]) s
  obtain ⟨target, code, memory, stack, status⟩ := tag_gate_effect s lo hi
  have running : out.status = .Running := by
    simpa only [out, run_append] using status.trans active
  obtain ⟨events, replay⟩ := fragment_replay tag_layout pc loaded.wrapper running
  have same := tag_difference_matches s (aes128Expand call.key) call.iv call.sealed call.associated base encoded hasTag placed expected
  refine ⟨events, replay_linked (imageAt := imageAt wrapper) (routine := .wrapper) replay
    (checkStraightLine_permitted tag_layout), ?_, ?_, ?_, ?_, running, ?_⟩
  · simp only [run_append, target, pc, ← same]
    split <;> simp [BitVec.add_assoc]
  · simpa only [out, run_append] using code
  · simpa only [out, run_append] using memory
  · simpa only [out, run_append] using stack
  · rw [replay.decoded_events, tag_gate_trace s lo hi]

end Crypto.AES128GCMAD.ARM64
