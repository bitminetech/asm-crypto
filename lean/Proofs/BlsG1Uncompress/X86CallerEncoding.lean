import Proofs.BlsG1Uncompress.X86CallerParser

set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (DataByte Event)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.BlsG1Neg.X86_64 (copyEvents copyEventsSeries)

theorem copy_series_span (n : Nat) (pc src dst : Val) {event : Event} {access : DataAccess}
    (seen : event ∈ copyEventsSeries pc src dst n) (present : access ∈ event.2.2)
    {p : Val} (byte : DataByte access p) :
    ∃ j < 8 * n, p = (if access.write then dst else src) + BitVec.ofNat 64 j := by
  induction n generalizing pc src dst with
  | zero => cases seen
  | succ n next =>
    rw [copyEventsSeries, List.mem_append] at seen
    rcases seen with first | later
    · simp only [copyEvents, List.mem_cons, List.not_mem_nil, or_false] at first
      rcases first with rfl | rfl | rfl | rfl
      · obtain rfl := List.mem_singleton.mp present
        obtain ⟨j, fits, rfl⟩ := byte
        exact ⟨j, by change j < 8 at fits; omega, rfl⟩
      · obtain rfl := List.mem_singleton.mp present
        obtain ⟨j, fits, rfl⟩ := byte
        exact ⟨j, by change j < 8 at fits; omega, rfl⟩
      · cases present
      · cases present
    · obtain ⟨j, fits, eq⟩ := next _ _ _ later
      refine ⟨8 + j, by omega, ?_⟩
      rw [eq]
      cases access.write <;> simp [BitVec.ofNat_add, BitVec.add_assoc]

theorem caller_parser_slot {fast : Bool} {base : Val} {rights : Authority} {s : Cpu}
    (resources : CallerResources fast base rights s) (j : Nat) (fits : j < 8) :
    (callerScope fast base s).exclusive (s.regs.get .rsp - 272#64 + BitVec.ofNat 64 j) := by
  have eq : s.regs.get .rsp - 272#64 + BitVec.ofNat 64 j =
      (regionSlice (callerFrame s) 1096 8).base + BitVec.ofNat 64 j := by
    change _ = s.regs.get .rsp - 1368#64 + 1096#64 + _
    bv_omega
  rw [eq]
  exact caller_slice resources 1096 8 (by decide) _
    (caller_region_contains_offset _ (regionSlice_valid _ 1096 8 (caller_frame_valid resources)
      (by change 1096 + 8 ≤ 1368; decide)) j fits)

theorem caller_wrapper_fetch {fast : Bool} {base : Val} {rights : Authority} {s t : Cpu}
    (resources : CallerResources fast base rights s) (op : Instr) (offset : Nat)
    (pc : t.rip = base + BitVec.ofNat 64 offset)
    (fits : offset + op.len ≤ Crypto.Keccak256.byteLength (profileWrapperBytes fast)) :
    ∀ p, DataByte ⟨false, t.rip, op.len⟩ p →
      canonical p = true ∧ (callerAuthority fast base s rights).executable p := by
  intro p hit
  obtain ⟨j, bound, rfl⟩ := hit
  change j < op.len at bound
  simp only [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (caller_wrapper_code resources).2.code (offset + j) (by omega)

theorem caller_parse_call_access {fast : Bool} {base : Val} {rights : Authority} {s t : Cpu}
    (resources : CallerResources fast base rights s) (pc : t.rip = base + 0x17e#64) (live : t.ms = none)
    (stack : t.regs.get .rsp = s.regs.get .rsp - 264#64) :
    ParserCallAccess fast (callerAuthority fast base s rights) t := by
  let ready := execute standardParserArgs t
  have facts := standard_parser_prepared t live
  have readyPc : ready.rip = base + 0x18a#64 := by rw [facts.pc, pc, BitVec.add_assoc]; rfl
  have readySp : ready.regs.get .rsp - 8#64 = s.regs.get .rsp - 272#64 := by
    rw [facts.stack, stack]; bv_omega
  have data (p : Val) (hit : DataByte ⟨true, ready.regs.get .rsp - 8#64, 8⟩ p) :
      canonical p = true ∧ (callerAuthority fast base s rights).writable p := by
    obtain ⟨j, fits, rfl⟩ := hit
    change canonical (ready.regs.get .rsp - 8#64 + _) = true ∧ _
    simp only [readySp]
    exact caller_write resources _ (caller_parser_slot resources j fits)
  cases fast
  · refine ⟨?_, ⟨caller_wrapper_fetch resources _ 0x18a readyPc (by decide +kernel), ?_⟩⟩
    · simp [standardParserArgs, DataGrants, Crypto.Poly1305.X86_64.leaWord,
        Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
        Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses]
    · intro access member p hit
      obtain rfl := List.mem_singleton.mp member
      exact data p hit
  · have midPc : (step adxParserFirst t).rip = base + 0x186#64 := by
      rw [adxParserFirst, Crypto.Poly1305.X86_64.lea_word_effect _ _ _ _ _ live, pc, BitVec.add_assoc]
      rfl
    refine ⟨⟨caller_wrapper_fetch resources _ 0x17e pc (by decide +kernel), by simp⟩,
      ⟨caller_wrapper_fetch resources _ 0x186 midPc (by decide +kernel), by simp⟩,
      ⟨caller_wrapper_fetch resources _ 0x18a readyPc (by decide +kernel), ?_⟩⟩
    intro access member p hit
    obtain rfl := List.mem_singleton.mp member
    exact data p hit

theorem caller_finite_access {fast : Bool} {base : Val} {rights : Authority} {s t : Cpu}
    (resources : CallerResources fast base rights s) (pc : t.rip = base + 0x117#64) (live : t.ms = none)
    (stack : t.regs.get .rsp = s.regs.get .rsp - 264#64) (input : t.regs.get .rbx = s.regs.get .rdi) :
    ProfileFiniteAccess fast (callerAuthority fast base s rights) t := by
  have geometry := (parser_stage_geometry stack).1
  have src : Crypto.BlsG1Neg.copyRegion (t.regs.get .rbx) 6 = callerInput s := by
    rw [input]; rfl
  have dst : Crypto.BlsG1Neg.copyRegion (maskedArea t) 6 = regionSlice (callerFrame s) 1248 48 := geometry
  have valid := caller_frame_valid resources
  have source : (Crypto.BlsG1Neg.copyRegion (t.regs.get .rbx) 6).Valid := src.symm ▸ resources.inputValid
  have destination : (Crypto.BlsG1Neg.copyRegion (maskedArea t) 6).Valid :=
    dst.symm ▸ regionSlice_valid _ 1248 48 valid (by change 1248 + 48 ≤ 1368; decide)
  have distinct : (Crypto.BlsG1Neg.copyRegion (t.regs.get .rbx) 6).Disjoint
      (Crypto.BlsG1Neg.copyRegion (maskedArea t) 6) := by
    rw [src, dst]
    intro p hits
    exact resources.separate p (caller_slice resources 1248 48 (by decide) p hits.2) (Or.inl hits.1)
  have copied := copy_encoding t live source destination distinct
  have masked := clear_effect (afterEncoding t) copied.live
  have writeByte (j : Nat) (fits : j < 48) :
      (callerScope fast base s).exclusive (maskedArea t + BitVec.ofNat 64 j) := by
    apply caller_slice resources 1248 48 (by decide)
    rw [← dst]
    exact caller_region_contains_offset _ destination j fits
  refine ⟨source, destination, distinct, ?_, ?_, ?_⟩
  · apply grants_from_events
    · intro event seen access inEvent p byte
      rw [encoding_observations t live, List.mem_append] at seen
      rcases seen with setup | body
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at setup
        rcases setup with rfl | rfl <;> cases inEvent
      obtain ⟨j, h, pos⟩ := copy_series_span 6 _ _ _ body inEvent byte
      rw [pos]
      change j < 48 at h
      cases access.write
      · simpa only [Bool.false_eq_true, if_false, input] using
          And.intro (caller_read_input resources j h).1 (caller_read_input resources j h).2.1
      · exact caller_write resources _ (writeByte j h)
    · exact checked_supported (profile_encoding_checked false)
  · apply grants_from_events
    · intro event seen access present p byte
      rw [clear_flags_observations] at seen
      obtain rfl := List.mem_singleton.mp seen
      simp only [List.mem_cons, List.not_mem_nil, or_false] at present
      have area : maskedArea (afterEncoding t) = maskedArea t := by
        unfold maskedArea; rw [show (afterEncoding t).regs.get .rsp = _ from copied.stack]
      rcases present with rfl | rfl
      all_goals
        obtain ⟨j, h, rfl⟩ := byte
        change j < 1 at h
        dsimp only
        rw [area]
      · apply caller_read_slice resources 1248 48 (by decide)
        rw [← dst]
        exact caller_region_contains_offset _ destination j (Nat.lt_trans h (by decide : 1 < 48))
      · exact caller_write resources _ (writeByte j (by omega))
    · exact checked_supported (profile_clear_flags_checked false)
  · apply caller_parse_call_access resources
    · change (step clearFlags (afterEncoding t)).rip = _
      rw [masked.1, show (afterEncoding t).rip = _ from copied.pc, pc, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    · exact masked.2.2.1
    · change (step clearFlags (afterEncoding t)).regs.get .rsp = _
      rw [masked.2.1, show (afterEncoding t).regs.get .rsp = _ from copied.stack, stack]

end Crypto.BlsG1Uncompress.X86_64
