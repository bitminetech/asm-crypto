import Proofs.HMACSHA256.RISCV64HelperConcurrency
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.HMACSHA256.RISCV64

open Crypto.RISCV64 Crypto.Reference Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 8192
set_option maxHeartbeats 220000

def keySailText (base p : Addr) : Prop :=
  (callerImage (shaAddress base)).Contains p ∨
    ∃ j < 170, p = routineAddress base key + BitVec.ofNat 64 j

def keySailBorrow (base : Addr) (s : CPU) (extent : Nat) : BorrowScope where
  shared p := keySailText base p ∨ (keyInputRegion s extent).Contains p
  exclusive p := (keyWorkspace s).Contains p ∨ (keyBlockRegion s).Contains p

def KeyGrant (base : Addr) (scope : BorrowScope) (a : Access) : Prop :=
  CallAccess scope (memoryEvent a) ∧
    match a with
    | .fetch pc _ => keySailText base pc
    | _ => True

def KeyOwned (base : Addr) (scope : BorrowScope) (events : List (List Access)) : Prop :=
  ∀ e ∈ events, ∀ a ∈ e, KeyGrant base scope a

private theorem KeyOwned.append {base : Addr} {scope : BorrowScope} {a b : List (List Access)}
    (p : KeyOwned base scope a) (q : KeyOwned base scope b) : KeyOwned base scope (a ++ b) :=
  fun _ h => (List.mem_append.mp h).elim (p _) (q _)

private theorem KeyOwned.cons {base : Addr} {scope : BorrowScope} {e : List Access} {es : List (List Access)}
    (p : ∀ a ∈ e, KeyGrant base scope a) (q : KeyOwned base scope es) : KeyOwned base scope (e :: es) :=
  fun _ h => (List.mem_cons.mp h).elim (fun he => he.symm ▸ p) (q _)

private theorem KeyOwned.nil (base : Addr) (scope : BorrowScope) : KeyOwned base scope [] := by
  simp [KeyOwned]

private theorem key_fetch (base : Addr) (s : CPU) (extent off bytes : Nat) (fits : off + bytes ≤ 170) (nonempty : 0 < bytes := by decide) :
    KeyGrant base (keySailBorrow base s extent) (.fetch (routineAddress base key + BitVec.ofNat 64 off) bytes) := by
  refine ⟨⟨?_, fun _ h => h.elim, fun _ h => h, fun _ h => h⟩, .inr ⟨off, by omega, rfl⟩⟩
  rintro p ⟨j, bound, rfl⟩
  change j < bytes at bound
  exact .inl (.inl (.inr ⟨off + j, by omega, by
    change (routineAddress base key + BitVec.ofNat 64 off) + BitVec.ofNat 64 j = _
    rw [BitVec.ofNat_add, BitVec.add_assoc]⟩))

private theorem key_read {base : Addr} {s : CPU} {extent : Nat} {p : Addr} {w : Width}
    (inside : ∀ j < w.bytes, (keySailBorrow base s extent).protected (p + BitVec.ofNat 64 j)) :
    KeyGrant base (keySailBorrow base s extent) (.read p w) := by
  exact ⟨⟨fun _ ⟨j, hj, addr⟩ => addr ▸ inside j hj, fun _ h => h.elim, fun _ h => h, fun _ h => h⟩, trivial⟩

private theorem key_write {base : Addr} {s : CPU} {extent : Nat} {p : Addr} {w : Width}
    (inside : ∀ j < w.bytes, (keySailBorrow base s extent).exclusive (p + BitVec.ofNat 64 j)) :
    KeyGrant base (keySailBorrow base s extent) (.write p w) := by
  exact ⟨⟨fun _ h => h.elim, fun _ ⟨j, hj, addr⟩ => addr ▸ inside j hj, fun _ h => h, fun _ h => h⟩, trivial⟩

private theorem key_input_read {base : Addr} {s : CPU} {extent : Nat}
    (g : KeyResources base s extent) (off : Nat) (w : Width) (fits : off + w.bytes ≤ extent) :
    KeyGrant base (keySailBorrow base s extent) (.read (s.reg 10#5 + BitVec.ofNat 64 off) w) := by
  apply key_read
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact .inl (.inr (caller_region_contains_offset (keyInputRegion s extent) g.inputValid _ (by
    change off + j < extent; omega)))

private theorem key_output_write {base : Addr} {s : CPU} {extent : Nat}
    (g : KeyResources base s extent) (off : Nat) (w : Width) (fits : off + w.bytes ≤ 64) :
    KeyGrant base (keySailBorrow base s extent) (.write (s.reg 11#5 + BitVec.ofNat 64 off) w) := by
  apply key_write
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact .inr (caller_region_contains_offset (keyBlockRegion s) g.blockValid _ (by
    change off + j < 64; omega))

private theorem key_frame_cell {base : Addr} {s : CPU} {extent : Nat}
    (g : KeyResources base s extent) (off : Nat) (fits : off < 112) :
    (keyWorkspace s).Contains ((s.reg 2#5 - 112#64) + BitVec.ofNat 64 off) := by
  let spill := regionSlice (keyWorkspace s) 480 112
  have valid := stackRegion_valid (s.reg 2#5) 592 g.available
  have eq := stackRegion_slice (s.reg 2#5) 592 480 112 (by decide)
  have geometry : spill = ⟨s.reg 2#5 - 112#64, 112⟩ := eq
  have bound : 480 + 112 ≤ (keyWorkspace s).bytes := by change 480 + 112 ≤ 592; decide
  apply regionSlice_inside (keyWorkspace s) 480 112 valid bound
  change spill.Contains _
  rw [geometry]
  exact caller_region_contains_offset _ (geometry ▸ regionSlice_valid _ 480 112 valid bound) _ fits

private theorem key_spills {base : Addr} {s : CPU} {extent : Nat} (g : KeyResources base s extent)
    (saving : Bool) (off : Nat) (slots : List FrameSlot)
    (room : off + 2 * slots.length ≤ 170) (slotsBound : ∀ slot ∈ slots, slot.index < 13) :
    KeyOwned base (keySailBorrow base s extent)
      (spillEvents .key saving (s.reg 2#5 - 112#64) (routineAddress base key + BitVec.ofNat 64 off) slots) := by
  induction slots generalizing off with
  | nil => exact KeyOwned.nil _ _
  | cons slot tail ih =>
    apply KeyOwned.cons
    · intro a ha
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
      rcases ha with rfl | rfl
      · apply key_fetch (nonempty := by decide)
        simp only [List.length_cons] at room
        omega
      · have bound := slotsBound slot List.mem_cons_self
        cases saving
        · apply key_read
          intro j hj
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact .inr (.inl (key_frame_cell g _ (by
            change j < 8 at hj
            simp only [HmacRoutine.savedOffset, Nat.zero_add]
            omega)))
        · apply key_write
          intro j hj
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact .inl (key_frame_cell g _ (by
            change j < 8 at hj
            simp only [HmacRoutine.savedOffset, Nat.zero_add]
            omega))
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      apply ih
      · simp only [List.length_cons] at room
        omega
      · exact fun _ h => slotsBound _ (List.mem_cons_of_mem _ h)

private theorem slots_bound : ∀ slot ∈ frameSlots, slot.index < 13 := by decide +kernel

private theorem fetch_only {base : Addr} {s : CPU} {extent : Nat} (offsets : List (Nat × Nat))
    (fits : ∀ i ∈ offsets, i.1 + i.2 ≤ 170 ∧ 0 < i.2) :
    KeyOwned base (keySailBorrow base s extent)
      (offsets.map fun (i, w) => [.fetch (routineAddress base key + BitVec.ofNat 64 i) w]) := by
  intro e he a ha
  obtain ⟨⟨i, w⟩, h, rfl⟩ := List.mem_map.mp he
  simp only [List.mem_singleton] at ha
  subst a
  exact key_fetch base s extent i w (fits _ h).1 (fits _ h).2

private theorem key_prefix_owned {base : Addr} {s : CPU} {extent : Nat} {input : ByteList}
    (c : KeyCall base s input extent) : KeyOwned base (keySailBorrow base s extent) (keyPrefixEvents base s) := by
  unfold keyPrefixEvents
  apply KeyOwned.append
  · apply KeyOwned.append
    · unfold prologueEvents
      rw [c.pc]
      apply KeyOwned.cons
      · intro a h
        simp only [List.mem_singleton] at h
        subst a
        simpa only [BitVec.add_zero] using key_fetch base s extent 0 2 (by decide)
      · exact key_spills c.resources true 2 frameSlots (by decide) slots_bound
    · simp only [keyArgumentEvents, BitVec.add_assoc, BitVec.reduceAdd]
      simpa only [List.map_cons, List.map_nil] using
        (fetch_only (base := base) (s := s) (extent := extent) [(0x1c, 2), (0x1e, 2)] (by decide +kernel))
  · unfold keyClearEvents
    intro e he a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    have count := List.mem_range.mp hi
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      apply key_fetch (nonempty := by decide)
      change 32 + 4 * i + 4 ≤ 170
      omega
    · exact key_output_write c.resources (8 * i) .double (by change 8 * i + 8 ≤ 64; omega)

private theorem key_suffix_owned {base : Addr} {s : CPU} {extent : Nat} {input : ByteList}
    (c : KeyCall base s input extent) : KeyOwned base (keySailBorrow base s extent) (keyExitEvents base s) := by
  simp only [keyExitEvents, epilogueEvents, BitVec.add_assoc, BitVec.reduceAdd]
  apply KeyOwned.append
  · exact key_spills c.resources false 0x8a frameSlots (by decide) slots_bound
  · simpa only [List.map_cons, List.map_nil, BitVec.add_assoc, BitVec.reduceAdd] using
      (fetch_only (base := base) (s := s) (extent := extent) [(0xa4, 2), (0xa6, 2)] (by decide +kernel))

private theorem test_owned {base : Addr} {s : CPU} {extent : Nat} {input : ByteList}
    (c : KeyCall base s input extent) :
    KeyOwned base (keySailBorrow base s extent)
      (keyTestEvents (routineAddress base key + 0x40#64) (s.reg 10#5)) := by
  have room : 24 ≤ extent := by
    have offset := c.layout.1
    have fit := c.layout.2.2.1
    have := c.accessible
    omega
  unfold keyTestEvents
  apply KeyOwned.cons
  · intro a ha
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl
    · simpa only [BitVec.add_assoc, BitVec.reduceAdd] using key_fetch base s extent 0x40 4 (by decide)
    · exact key_input_read c.resources 16 .double room
  · simp only [BitVec.add_assoc, BitVec.reduceAdd]
    simpa only [List.map_cons, List.map_nil, BitVec.add_assoc, BitVec.reduceAdd] using
      (fetch_only (base := base) (s := s) (extent := extent) [(0x44, 4), (0x48, 4)] (by decide +kernel))

private theorem short_setup_owned {base : Addr} {s : CPU} {extent : Nat} {input : ByteList}
    (c : KeyCall base s input extent) :
    KeyOwned base (keySailBorrow base s extent)
      (shortKeySetupEvents (routineAddress base key + 0x40#64) (s.reg 10#5)) := by
  have room : 16 ≤ extent := by
    have offset := c.layout.1
    have fit := c.layout.2.2.1
    have := c.accessible
    omega
  unfold shortKeySetupEvents
  apply KeyOwned.append (test_owned c)
  apply KeyOwned.cons
  · intro a ha
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl
    · simpa only [BitVec.add_assoc, BitVec.reduceAdd] using key_fetch base s extent 0x4c 4 (by decide)
    · exact key_input_read c.resources 8 .double room
  · simp only [BitVec.add_assoc, BitVec.reduceAdd]
    simpa only [List.map_cons, List.map_nil, BitVec.add_assoc, BitVec.reduceAdd] using
      (fetch_only (base := base) (s := s) (extent := extent) [(0x50, 2), (0x52, 2)] (by decide +kernel))

private theorem taken_cycle_owned {base : Addr} {s : CPU} {extent : Nat} {input : ByteList}
    (c : KeyCall base s input extent) (words : Bool) (offset : Nat)
    (srcFits : input.offset + offset + (copyWidth words).bytes ≤ extent)
    (dstFits : offset + (copyWidth words).bytes ≤ 64) :
    KeyOwned base (keySailBorrow base s extent)
      (copyCycleEvents words (routineAddress base key + (if words then 0x54#64 else 0x6a#64))
        (s.reg 10#5 + BitVec.ofNat 64 (input.offset + offset))
        (s.reg 11#5 + BitVec.ofNat 64 offset) false) := by
  have reads := key_input_read c.resources (input.offset + offset) (copyWidth words) srcFits
  have writes := key_output_write c.resources offset (copyWidth words) dstFits
  cases words
  · simp only [Bool.false_eq_true, if_false, copyCycleEvents, copyGuardEvents, copyBodyEvents,
      copyHeadBytes, BitVec.add_assoc, BitVec.reduceAdd, List.cons_append, List.nil_append]
    apply KeyOwned.cons
    · intro a ha
      simp only [List.mem_singleton] at ha
      subst a
      exact key_fetch base s extent 0x6a 4 (by decide)
    apply KeyOwned.cons
    · intro a ha
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
      rcases ha with rfl | rfl
      · simpa only [BitVec.add_assoc, BitVec.reduceAdd] using key_fetch base s extent 0x6e 4 (by decide)
      · exact reads
    · apply KeyOwned.cons
      · intro a ha
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
        rcases ha with rfl | rfl
        · simpa only [BitVec.add_assoc, BitVec.reduceAdd] using key_fetch base s extent 0x72 4 (by decide)
        · exact writes
      · simpa only [List.map_cons, List.map_nil, BitVec.add_assoc, BitVec.reduceAdd] using
      (fetch_only (base := base) (s := s) (extent := extent) [(0x76, 2), (0x78, 2), (0x7a, 2), (0x7c, 2)] (by decide +kernel))
  · simp only [if_pos rfl, Bool.false_eq_true, if_false, copyCycleEvents, copyGuardEvents, copyBodyEvents,
      copyHeadBytes, BitVec.add_assoc, BitVec.reduceAdd, List.cons_append, List.nil_append]
    apply KeyOwned.cons
    · intro a ha
      simp only [List.mem_singleton] at ha
      subst a
      exact key_fetch base s extent 0x54 2 (by decide)
    apply KeyOwned.cons
    · intro a ha
      simp only [List.mem_singleton] at ha
      subst a
      exact key_fetch base s extent 0x56 4 (by decide)
    apply KeyOwned.cons
    · intro a ha
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
      rcases ha with rfl | rfl
      · simpa only [BitVec.add_assoc, BitVec.reduceAdd] using key_fetch base s extent 0x5a 4 (by decide)
      · exact reads
    · apply KeyOwned.cons
      · intro a ha
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
        rcases ha with rfl | rfl
        · simpa only [BitVec.add_assoc, BitVec.reduceAdd] using key_fetch base s extent 0x5e 4 (by decide)
        · exact writes
      · simpa only [List.map_cons, List.map_nil, BitVec.add_assoc, BitVec.reduceAdd] using
      (fetch_only (base := base) (s := s) (extent := extent) [(0x62, 2), (0x64, 2), (0x66, 2), (0x68, 2)] (by decide +kernel))

private theorem copy_loop_owned {base : Addr} {s : CPU} {extent : Nat} {input : ByteList}
    (c : KeyCall base s input extent) (words : Bool) (offset n : Nat)
    (srcFits : input.offset + offset + (copyWidth words).bytes * n ≤ extent)
    (dstFits : offset + (copyWidth words).bytes * n ≤ 64) :
    KeyOwned base (keySailBorrow base s extent)
      (copyLoopEvents words (routineAddress base key + (if words then 0x54#64 else 0x6a#64))
        (s.reg 10#5 + BitVec.ofNat 64 (input.offset + offset))
        (s.reg 11#5 + BitVec.ofNat 64 offset) n) := by
  apply KeyOwned.append
  · induction n with
    | zero => exact KeyOwned.nil _ _
    | succ n ih =>
      simp only [takenCopyEvents]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
      rw [Nat.mul_succ] at srcFits dstFits
      apply KeyOwned.append (ih (by omega) (by omega))
      apply taken_cycle_owned c words (offset + (copyWidth words).bytes * n) <;> omega
  · cases words
    · simpa only [copyCycleEvents, copyGuardEvents, if_true, Bool.false_eq_true, if_false, List.append_nil, List.map_cons, List.map_nil, BitVec.add_assoc, BitVec.reduceAdd] using
      (fetch_only (base := base) (s := s) (extent := extent) [(0x6a, 4)] (by decide +kernel))
    · simpa only [copyCycleEvents, copyGuardEvents, if_true, Bool.false_eq_true, if_false, List.append_nil, List.map_cons, List.map_nil, BitVec.add_assoc, BitVec.reduceAdd] using
      (fetch_only (base := base) (s := s) (extent := extent) [(0x54, 2), (0x56, 4)] (by decide +kernel))

private theorem key_copy_owned {base : Addr} {s : CPU} {extent : Nat} {input : ByteList}
    (c : KeyCall base s input extent) (short : input.bytes.size ≤ 64) :
    KeyOwned base (keySailBorrow base s extent)
      (copyPayloadEvents (routineAddress base key + 0x54#64)
        (s.reg 10#5 + BitVec.ofNat 64 input.offset) (s.reg 11#5) input.bytes.size) := by
  have inside : input.offset + input.bytes.size ≤ extent := by
    have minimum := c.layout.2.2.1
    have room := c.layout.2.2.2
    have := c.accessible
    omega
  have words := copy_loop_owned c true 0 (input.bytes.size / 8)
    (by change input.offset + 0 + 8 * (input.bytes.size / 8) ≤ extent; omega)
    (by change 0 + 8 * (input.bytes.size / 8) ≤ 64; omega)
  have bytes := copy_loop_owned c false (8 * (input.bytes.size / 8)) (input.bytes.size % 8)
    (by change input.offset + 8 * (input.bytes.size / 8) + 1 * (input.bytes.size % 8) ≤ extent; omega)
    (by change 8 * (input.bytes.size / 8) + 1 * (input.bytes.size % 8) ≤ 64; omega)
  simp only [copyPayloadEvents]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact KeyOwned.append (by simpa only [Nat.add_zero, BitVec.add_zero] using words) bytes

private theorem sha_owned {base : Addr} {s called : CPU} {input : ByteList} {extent : Nat}
    (c : KeyCall base s input extent) (entry : CallerEntry (shaAddress base) called input extent)
    (sp : called.reg 2#5 = s.reg 2#5 - 112#64)
    (src : called.reg 10#5 = s.reg 10#5) (dst : called.reg 11#5 = s.reg 11#5) :
    KeyOwned base (keySailBorrow base s extent) (shaInstructionEvents (callCode input.bytes.size) called) := by
  obtain ⟨inputs, _⟩ := entry.decoded_layout
  obtain ⟨_, constructed, _⟩ := serial_sha256 (shaAddress base) called input.bytes inputs entry.output_outside
  have work := stackRegion_valid (s.reg 2#5) 592 c.resources.available
  have stack : callerStack called = regionSlice (keyWorkspace s) 0 480 := by
    change (⟨called.reg 2#5 - 480#64, 480⟩ : Region) = _
    rw [sp, BitVec.sub_sub]
    exact (stackRegion_slice _ 592 0 480 (by decide)).symm
  have output : callerOutput called = regionSlice (keyBlockRegion s) 0 32 := by
    simp [callerOutput, keyBlockRegion, dst, regionSlice]
  have inputRegion : callerInput called extent = keyInputRegion s extent := by
    simp [callerInput, keyInputRegion, src]
  have exclusive (p : Addr) (owned : (callBorrow (shaAddress base) called extent).exclusive p) :
      (keySailBorrow base s extent).exclusive p := by
    rcases owned with st | out
    · exact .inl (regionSlice_inside _ 0 480 work (by change 0 + 480 ≤ 592; decide) p (stack ▸ st))
    · exact .inr (regionSlice_inside _ 0 32 c.resources.blockValid (by change 0 + 32 ≤ 64; decide) p (output ▸ out))
  intro e he access ha
  have inTrace : access ∈ accessTrace (callCode input.bytes.size) called := by
    rw [← sha_events_flatten]
    exact List.mem_flatten.mpr ⟨e, he, ha⟩
  have localAccess := borrowed_access_safe entry constructed.decoded access inTrace
  refine ⟨⟨?_, fun p h => exclusive p (localAccess.2.1 p h), localAccess.2.2⟩, ?_⟩
  · intro p h
    rcases localAccess.1 p h with (inp | text) | wr
    · exact .inl (.inr (inputRegion ▸ inp))
    · exact .inl (.inl (.inl text))
    · exact .inr (exclusive p wr)
  · cases access with
    | read | write => trivial
    | fetch addr width =>
      have positive := constructed.decoded.fetch_width_positive inTrace
      obtain ⟨i, fits, h⟩ := constructed.decoded.fetchBytes inTrace 0 positive
      rw [BitVec.add_zero] at h
      refine .inl (h.symm ▸ caller_region_contains_offset _ entry.imageValid i ?_)
      exact Nat.lt_of_lt_of_le fits (by change codeEnd ≤ image.size; decide +kernel)

theorem key_trace_owned {base : Addr} {s : CPU} {input : ByteList} {extent : Nat} {events : List (List Access)}
    (c : KeyCall base s input extent) (trace : KeyTraceAt base s input extent events) :
    KeyOwned base (keySailBorrow base s extent) events := by
  by_cases long : 64 < input.bytes.size
  · simp only [KeyTraceAt, if_pos long] at trace
    obtain ⟨called, entry, sp, src, dst, _, rfl⟩ := trace
    have invoke : KeyOwned base (keySailBorrow base s extent)
        (finishOuterSetupEvents (routineAddress base key + 0x82#64)) := by
      simpa only [finishOuterSetupEvents, List.map_cons, List.map_nil, BitVec.add_assoc, BitVec.reduceAdd] using
        (fetch_only (base := base) (s := s) (extent := extent) [(0x82, 2), (0x84, 2), (0x86, 4)] (by decide +kernel))
    exact (((key_prefix_owned c).append (test_owned c)).append invoke).append
      (sha_owned c entry sp src dst) |>.append (key_suffix_owned c)
  · simp only [KeyTraceAt, if_neg long] at trace
    subst events
    exact (((key_prefix_owned c).append (short_setup_owned c)).append
      (key_copy_owned c (by omega))).append (fetch_only [(0x7e, 2), (0x80, 2)] (by decide +kernel)) |>.append
        (key_suffix_owned c)

end Crypto.HMACSHA256.RISCV64
