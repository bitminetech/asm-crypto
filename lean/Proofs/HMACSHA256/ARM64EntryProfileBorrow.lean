import Proofs.HMACSHA256.ARM64EntryProfileResources
import Proofs.HMACSHA256.ARM64FinishLocalBorrow

namespace Crypto.HMACSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Baseline Crypto.Reference

set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

theorem profile_entry_restricted_caller {fast os base s keyValue message keyExtent messageExtent capacity authority}
    (g : ProfileEntryCaller fast os base s keyValue message keyExtent messageExtent capacity authority) :
    let scope := profileEntryScope fast os base s keyExtent messageExtent capacity
    let viewed := s.setMem (finishRestrictedMemory scope s.mem)
    ProfileEntryCaller fast os base viewed keyValue message keyExtent messageExtent capacity authority ∧
      ScopedPermissions scope viewed.mem := by
  intro scope viewed
  have encoded {ptr b} (old : EncodedByteList s.mem ptr b) : EncodedByteList viewed.mem ptr b := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (finish_restricted_read64 scope s.mem _).trans old.size
    · exact (finish_restricted_read64 scope s.mem _).trans old.offset
    · exact (finish_restricted_read64 scope s.mem _).trans old.count
    · intro i
      exact (finish_restricted_read8 scope s.mem _).trans (old.bytes i)
  have entryCode : (programAt entry (routineAddress base entry)).CodeLoaded viewed.mem := by
    apply finish_restricted_code g.loaded
    intro j hj
    have size : j < (profileEntryText base).bytes := by
      simpa only [programAt, List.length_map, Array.length_toList, profileEntryText] using hj
    exact .inl (.inl (.inl (caller_region_contains_offset _ g.entryValid j size)))
  have keyCode : (programAt (KeyProfile.armKey os fast) (routineAddress base key)).CodeLoaded viewed.mem := by
    apply finish_restricted_code g.keyLoaded
    intro j hj
    have size : j < (profileEntryKeyText fast os base).bytes := by
      simpa only [programAt, List.length_map, Array.length_toList, profileEntryKeyText, profileKeyText] using hj
    exact .inl (.inl (.inr (.inl (caller_region_contains_offset _ g.keyTextValid j size))))
  have finishCode : (programAt (FinishProfile.armFinish os fast) (routineAddress base finish)).CodeLoaded viewed.mem := by
    apply finish_restricted_code g.finishLoaded
    intro j hj
    have size : j < (profileEntryFinishText fast os base).bytes := by
      simpa only [programAt, List.length_map, Array.length_toList, profileEntryFinishText, profileFinishText] using hj
    exact .inl (.inl (.inr (.inr (.inl (caller_region_contains_offset _ g.finishTextValid j size)))))
  have shaCode : (finishSHAProgram fast (profileEntrySHA fast os base)).CodeLoaded viewed.mem := by
    apply finish_restricted_code g.shaLoaded
    intro j hj
    have code (f : Bool) (p : Addr) (valid : (finishSHAImage f p).Valid)
        (i : Nat) (fits : i < (finishSHAProgram f p).code.length) :
        (finishSHAImage f p).Contains ((finishSHAProgram f p).base + BitVec.ofNat 64 i) := by
      cases f
      · exact caller_region_contains_offset _ valid i (Nat.lt_of_lt_of_le fits (by change (program p).code.length ≤ 896; rfl))
      · exact caller_region_contains_offset _ valid i fits
    exact .inl (.inl (.inr (.inr (.inr (code fast _ g.shaTextValid j hj)))))
  refine ⟨{ g with
    keyEncoded := encoded g.keyEncoded
    messageEncoded := encoded g.messageEncoded
    capacityAt := (finish_restricted_read64 scope s.mem _).trans g.capacityAt
    keyRead := fun p h => ⟨(g.keyRead p h).1, finish_restricted_canRead (.inl (.inr (.inl h))) (g.keyRead p h).2⟩
    messageRead := fun p h => ⟨(g.messageRead p h).1, finish_restricted_canRead (.inl (.inr (.inr h))) (g.messageRead p h).2⟩
    scratchRead := fun p h => ⟨(g.scratchRead p h).1, finish_restricted_canRead (.inr (.inr (.inl h))) (g.scratchRead p h).2⟩
    scratchWrite := fun p h => ⟨(g.scratchWrite p h).1, finish_restricted_canWrite (.inr (.inl h)) (g.scratchWrite p h).2⟩
    macWrite := fun p h => ⟨(g.macWrite p h).1, finish_restricted_canWrite (.inr (.inr h)) (g.macWrite p h).2⟩
    stackRead := fun p h => ⟨(g.stackRead p h).1, finish_restricted_canRead (.inr (.inl h)) (g.stackRead p h).2⟩
    stackWrite := fun p h => ⟨(g.stackWrite p h).1, finish_restricted_canWrite (.inl h) (g.stackWrite p h).2⟩
    shaRead := fun p h => ⟨(g.shaRead p h).1, finish_restricted_canRead (.inl (.inl (.inr (.inr (.inr h))))) (g.shaRead p h).2⟩
    loaded := entryCode
    keyLoaded := keyCode
    finishLoaded := finishCode
    shaLoaded := shaCode }, finish_restricted_scoped scope s.mem⟩

end Crypto.HMACSHA256.ARM64
