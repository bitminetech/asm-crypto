import Proofs.Ed25519PointEncode.ARM64NativeSerial
import Proofs.Poly1305.ARM64MacTraceModel

namespace Crypto.Ed25519.PointEncode.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameEnterEvents decodedEvents decodedEvents_append save_code_events
  saveCode enteredState enter_code)
open Crypto.Poly1305.ARM64 (Replay localInstruction reserveLocals reserve_locals)
open Crypto.ChaCha20.ARM64 (execute)

theorem frameEvents_fetch (base sp : Word) (e : InstructionObservation)
    (found : e ∈ frameEnterEvents base sp 96#64) :
    ∃ slot : Nat, slot + 4 ≤ 28 ∧ e.pc = base + BitVec.ofNat 64 slot := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp found
  change j < 7 at hj
  interval_cases j
  · exact ⟨0, by decide, by change base = base + 0#64; simp⟩
  · exact ⟨4, by decide, rfl⟩
  · exact ⟨8, by decide, rfl⟩
  · exact ⟨12, by decide, by change (base + 8#64) + 4#64 = base + 12#64; bv_omega⟩
  · exact ⟨16, by decide, by change ((base + 8#64) + 4#64) + 4#64 = base + 16#64; bv_omega⟩
  · exact ⟨20, by decide, by change (((base + 8#64) + 4#64) + 4#64) + 4#64 = base + 20#64; bv_omega⟩
  · exact ⟨24, by decide, by change ((((base + 8#64) + 4#64) + 4#64) + 4#64) + 4#64 = base + 24#64; bv_omega⟩

theorem frameEvents_data (base sp : Word) (e : InstructionObservation)
    (found : e ∈ frameEnterEvents base sp 96#64) (a : DataAccess) (accessed : a ∈ e.accesses) :
    ∃ slot : Nat, slot + a.bytes ≤ 96 ∧ a.address = sp - 96#64 + BitVec.ofNat 64 slot ∧ a.write = true := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp found
  change j < 7 at hj
  interval_cases j
  · change a ∈ [⟨true, sp - 96#64, 8⟩, ⟨true, sp - 96#64 + 8#64, 8⟩] at accessed
    rcases List.mem_cons.mp accessed with rfl | al
    · exact ⟨0, by change _ + 8 ≤ 96; decide, by simp, rfl⟩
    · obtain rfl := List.mem_singleton.mp al
      exact ⟨8, by change _ + 8 ≤ 96; decide, rfl, rfl⟩
  · exact False.elim (List.not_mem_nil accessed)
  · change a ∈ [⟨true, sp - 96#64 + 16#64, 8⟩, ⟨true, sp - 96#64 + 16#64 + 8#64, 8⟩] at accessed
    rcases List.mem_cons.mp accessed with rfl | al
    · exact ⟨16, by change _ + 8 ≤ 96; decide, rfl, rfl⟩
    · obtain rfl := List.mem_singleton.mp al
      exact ⟨24, by change _ + 8 ≤ 96; decide, by bv_omega, rfl⟩
  · change a ∈ [⟨true, sp - 96#64 + 32#64, 8⟩, ⟨true, sp - 96#64 + 32#64 + 8#64, 8⟩] at accessed
    rcases List.mem_cons.mp accessed with rfl | al
    · exact ⟨32, by change _ + 8 ≤ 96; decide, rfl, rfl⟩
    · obtain rfl := List.mem_singleton.mp al
      exact ⟨40, by change _ + 8 ≤ 96; decide, by bv_omega, rfl⟩
  · change a ∈ [⟨true, sp - 96#64 + 48#64, 8⟩, ⟨true, sp - 96#64 + 48#64 + 8#64, 8⟩] at accessed
    rcases List.mem_cons.mp accessed with rfl | al
    · exact ⟨48, by change _ + 8 ≤ 96; decide, rfl, rfl⟩
    · obtain rfl := List.mem_singleton.mp al
      exact ⟨56, by change _ + 8 ≤ 96; decide, by bv_omega, rfl⟩
  · change a ∈ [⟨true, sp - 96#64 + 64#64, 8⟩, ⟨true, sp - 96#64 + 64#64 + 8#64, 8⟩] at accessed
    rcases List.mem_cons.mp accessed with rfl | al
    · exact ⟨64, by change _ + 8 ≤ 96; decide, rfl, rfl⟩
    · obtain rfl := List.mem_singleton.mp al
      exact ⟨72, by change _ + 8 ≤ 96; decide, by bv_omega, rfl⟩
  · change a ∈ [⟨true, sp - 96#64 + 80#64, 8⟩, ⟨true, sp - 96#64 + 80#64 + 8#64, 8⟩] at accessed
    rcases List.mem_cons.mp accessed with rfl | al
    · exact ⟨80, by change _ + 8 ≤ 96; decide, rfl, rfl⟩
    · obtain rfl := List.mem_singleton.mp al
      exact ⟨88, by change _ + 8 ≤ 96; decide, by bv_omega, rfl⟩

theorem frameEvents_owned {base : Word} (c : Invocation base) (ev : InstructionObservation)
    (found : ev ∈ frameEnterEvents base c.cpu.sp 96#64) :
    CallAccess (borrow base c.cpu) (observedAccessEvent ev) := by
  refine ⟨?_, ?_, fun _ h => h.elim, fun _ h => h.elim⟩
  · rintro p (⟨i, small, rfl⟩ | ⟨a, seen, read, _, _, _⟩)
    · obtain ⟨slot, bound, pc⟩ := frameEvents_fetch _ _ ev found
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact .inl (.inl (caller_region_contains_offset _ c.encoderFits _ (by change slot + i < 168; omega)))
    · obtain ⟨_, _, _, writes⟩ := frameEvents_data _ _ ev found a seen
      simp [writes] at read
  · rintro p ⟨a, seen, _, i, small, rfl⟩
    obtain ⟨slot, bound, addr, _⟩ := frameEvents_data _ _ ev found a seen
    rw [addr]
    have start : c.cpu.sp - 96#64 = (stackRegion c.cpu).base + 352#64 := by
      change c.cpu.sp - 96#64 = c.cpu.sp - 448#64 + 352#64
      bv_omega
    rw [start, show 352#64 = BitVec.ofNat 64 352 from rfl, BitVec.add_assoc, BitVec.add_assoc,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact .inl (caller_region_contains_offset _ c.stackValid _ (by change 352 + (slot + i) < 448; omega))

end Crypto.Ed25519.PointEncode.ARM64
