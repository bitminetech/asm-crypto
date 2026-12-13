import Proofs.HMACSHA256.RISCV64HelperConcurrency
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.HMACSHA256.RISCV64

open Crypto.RISCV64 Crypto.Reference Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

def finishSailText (base p : Addr) : Prop :=
  (callerImage (shaAddress base)).Contains p ∨
    ∃ j < 220, p = routineAddress base finish + BitVec.ofNat 64 j

def finishSailBorrow (base : Addr) (s : CPU) (extent : Nat) : BorrowScope where
  shared p := finishSailText base p ∨ (finishInput s extent).Contains p ∨ (finishKey s).Contains p
  exclusive p := (stackRegion (s.reg 2#5) 720).Contains p ∨ (finishOutput s).Contains p

def FinishGrant (base : Addr) (scope : BorrowScope) (a : Access) : Prop :=
  CallAccess scope (memoryEvent a) ∧
    match a with
    | .fetch pc _ => finishSailText base pc
    | _ => True

def FinishOwned (base : Addr) (scope : BorrowScope) (events : List (List Access)) : Prop :=
  ∀ e ∈ events, ∀ a ∈ e, FinishGrant base scope a

private theorem FinishOwned.append {base : Addr} {scope : BorrowScope} {a b : List (List Access)}
    (p : FinishOwned base scope a) (q : FinishOwned base scope b) : FinishOwned base scope (a ++ b) :=
  fun _ h => (List.mem_append.mp h).elim (p _) (q _)

private theorem FinishOwned.cons {base : Addr} {scope : BorrowScope} {e : List Access} {es : List (List Access)}
    (p : ∀ a ∈ e, FinishGrant base scope a) (q : FinishOwned base scope es) : FinishOwned base scope (e :: es) :=
  fun _ h => (List.mem_cons.mp h).elim (fun he => he.symm ▸ p) (q _)

private theorem finish_fetch (base : Addr) (s : CPU) (extent off bytes : Nat)
    (fits : off + bytes ≤ 220) (nonempty : 0 < bytes := by decide) :
    FinishGrant base (finishSailBorrow base s extent)
      (.fetch (routineAddress base finish + BitVec.ofNat 64 off) bytes) := by
  refine ⟨⟨?_, fun _ h => h.elim, fun _ h => h, fun _ h => h⟩, .inr ⟨off, by omega, rfl⟩⟩
  rintro p ⟨j, bound, rfl⟩
  change j < bytes at bound
  exact .inl (.inl (.inr ⟨off + j, by omega, by
    change (routineAddress base finish + BitVec.ofNat 64 off) + BitVec.ofNat 64 j = _
    rw [BitVec.ofNat_add, BitVec.add_assoc]⟩))

private theorem finish_fetches {base : Addr} {s : CPU} {extent : Nat} (sites : List (Nat × Nat))
    (fits : ∀ i ∈ sites, i.1 + i.2 ≤ 220 ∧ 0 < i.2) :
    FinishOwned base (finishSailBorrow base s extent)
      (sites.map fun (i, w) => [.fetch (routineAddress base finish + BitVec.ofNat 64 i) w]) := by
  intro e he a ha
  obtain ⟨⟨i, w⟩, h, rfl⟩ := List.mem_map.mp he
  obtain rfl := List.mem_singleton.mp ha
  exact finish_fetch base s extent i w (fits _ h).1 (fits _ h).2

private theorem finish_read {base : Addr} {s : CPU} {extent : Nat} {p : Addr} {w : Width}
    (inside : ∀ j < w.bytes, (finishSailBorrow base s extent).protected (p + BitVec.ofNat 64 j)) :
    FinishGrant base (finishSailBorrow base s extent) (.read p w) :=
  ⟨⟨fun _ ⟨j, hj, addr⟩ => addr ▸ inside j hj, fun _ h => h.elim, fun _ h => h, fun _ h => h⟩, trivial⟩

private theorem finish_write {base : Addr} {s : CPU} {extent : Nat} {p : Addr} {w : Width}
    (inside : ∀ j < w.bytes, (finishSailBorrow base s extent).exclusive (p + BitVec.ofNat 64 j)) :
    FinishGrant base (finishSailBorrow base s extent) (.write p w) :=
  ⟨⟨fun _ h => h.elim, fun _ ⟨j, hj, addr⟩ => addr ▸ inside j hj, fun _ h => h, fun _ h => h⟩, trivial⟩

private theorem frame_cell {s : CPU} (space : 720 ≤ (s.reg 2#5).toNat) (off : Nat) (fits : off < 240) :
    (stackRegion (s.reg 2#5) 720).Contains ((s.reg 2#5 - 240#64) + BitVec.ofNat 64 off) := by
  let frame := regionSlice (stackRegion (s.reg 2#5) 720) 480 240
  have valid := stackRegion_valid (s.reg 2#5) 720 space
  have geometry : frame = ⟨s.reg 2#5 - 240#64, 240⟩ := stackRegion_slice _ 720 480 240 (by decide)
  apply regionSlice_inside _ 480 240 valid (by change 480 + 240 ≤ 720; decide)
  change frame.Contains _
  rw [geometry]
  exact caller_region_contains_offset _ (geometry ▸ regionSlice_valid _ 480 240 valid (by change 480 + 240 ≤ 720; decide)) off fits

private theorem frame_spill {base : Addr} {s : CPU} {extent : Nat}
    (space : 720 ≤ (s.reg 2#5).toNat) (saving : Bool) (off : Nat) (slots : List FrameSlot)
    (room : off + 2 * slots.length ≤ 220) (slotsBound : ∀ slot ∈ slots, slot.index < 13) :
    FinishOwned base (finishSailBorrow base s extent)
      (spillEvents .finish saving (s.reg 2#5 - 240#64) (routineAddress base finish + BitVec.ofNat 64 off) slots) := by
  induction slots generalizing off with
  | nil => simp [FinishOwned, spillEvents]
  | cons slot tail ih =>
    apply FinishOwned.cons
    · intro a ha
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
      rcases ha with rfl | rfl
      · apply finish_fetch (nonempty := by decide)
        simp only [List.length_cons] at room
        omega
      · have bound := slotsBound slot List.mem_cons_self
        cases saving
        · apply finish_read
          intro j hj
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact .inr (.inl (frame_cell space _ (by change j < 8 at hj; simp only [HmacRoutine.savedOffset]; omega)))
        · apply finish_write
          intro j hj
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact .inl (frame_cell space _ (by change j < 8 at hj; simp only [HmacRoutine.savedOffset]; omega))
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      apply ih
      · simp only [List.length_cons] at room
        omega
      · exact fun _ h => slotsBound _ (List.mem_cons_of_mem _ h)

private theorem prologue_owned {base : Addr} {s : CPU} {extent : Nat}
    (pc : s.pc = routineAddress base finish) (space : 720 ≤ (s.reg 2#5).toNat) :
    FinishOwned base (finishSailBorrow base s extent) (prologueEvents .finish s.pc (s.reg 2#5)) := by
  unfold prologueEvents
  rw [pc]
  apply FinishOwned.cons
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    simpa only [BitVec.add_zero] using finish_fetch base s extent 0 2 (by decide)
  · exact frame_spill space true 2 frameSlots (by decide) (by decide +kernel)

private theorem epilogue_owned {base : Addr} {s : CPU} {extent : Nat}
    (space : 720 ≤ (s.reg 2#5).toNat) :
    FinishOwned base (finishSailBorrow base s extent)
      (epilogueEvents .finish (routineAddress base finish + 0xbc#64) (s.reg 2#5 - 240#64)) := by
  unfold epilogueEvents
  apply FinishOwned.append
  · exact frame_spill space false 0xbc frameSlots (by decide) (by decide +kernel)
  · simpa only [List.map_cons, List.map_nil, BitVec.add_assoc, BitVec.reduceAdd] using
      (finish_fetches (base := base) (s := s) (extent := extent) [(0xd6, 2), (0xd8, 2)] (by decide +kernel))

private theorem pad_owned {base : Addr} {s : CPU} {extent : Nat}
    (space : 720 ≤ (s.reg 2#5).toNat) (keyValid : (finishKey s).Valid) (n : Nat) (fits : n ≤ 8) :
    FinishOwned base (finishSailBorrow base s extent)
      (padEvents 4 (routineAddress base finish + 0x54#64) (s.reg 11#5) (s.reg 2#5 - 240#64 + 24#64) n) := by
  induction n with
  | zero => simp [FinishOwned, padEvents]
  | succ n ih =>
    apply FinishOwned.append (ih (by omega))
    have fetch (j : Nat) (bound : j ≤ 8) :
        FinishGrant base (finishSailBorrow base s extent)
          (.fetch (routineAddress base finish + BitVec.ofNat 64 (0x54 + n * 12 + j)) 4) :=
      finish_fetch base s extent _ 4 (by omega)
    intro e he a ha
    simp only [padWordEvents, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
      rcases ha with rfl | rfl
      · simpa only [Nat.add_zero, BitVec.ofNat_add, BitVec.add_assoc] using fetch 0 (by decide)
      · apply finish_read
        intro j hj
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact .inl (.inr (.inr (caller_region_contains_offset (finishKey s) keyValid _ (by
          change j < 8 at hj
          change 8 * n + j < 64
          omega))))
    · obtain rfl := List.mem_singleton.mp ha
      simpa only [BitVec.ofNat_add, BitVec.add_assoc] using fetch 4 (by decide)
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
      rcases ha with rfl | rfl
      · simpa only [BitVec.ofNat_add, BitVec.add_assoc] using fetch 8 (by decide)
      · apply finish_write
        intro j hj
        rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← show BitVec.ofNat 64 24 = 24#64 from rfl,
          ← BitVec.ofNat_add]
        exact .inl (frame_cell space _ (by change j < 8 at hj; omega))

private theorem contains_smaller (p base : Addr) (bytes extent : Nat)
    (fits : bytes ≤ extent) (hit : (⟨base, bytes⟩ : Region).Contains p) :
    (⟨base, extent⟩ : Region).Contains p := by
  obtain ⟨low, high⟩ := hit
  change p.toNat < base.toNat + bytes at high
  exact ⟨low, by change p.toNat < base.toNat + extent; omega⟩

private theorem caller_shrink {base : Addr} {s : CPU} {input : ByteList} {extent : Nat}
    (c : CallerEntry base s input extent) : CallerEntry base s input input.size := by
  have subset (p : Addr) (hit : (callerInput s input.size).Contains p) : (callerInput s extent).Contains p :=
    contains_smaller p _ _ _ c.accessible hit
  refine { c with
    accessible := Nat.le_refl _
    inputValid := ?_
    outputInput := fun p pair => c.outputInput p ⟨pair.1, subset p pair.2⟩
    stackInput := fun p pair => c.stackInput p ⟨pair.1, subset p pair.2⟩
    inputRead := fun p hit => c.inputRead p (subset p hit) }
  have valid := c.inputValid
  change (s.reg 10#5).toNat + input.size ≤ 2 ^ 64
  change (s.reg 10#5).toNat + extent ≤ 2 ^ 64 at valid
  have := c.accessible
  omega

private theorem sha_owned {base : Addr} {s called : CPU} {input : ByteList} {n extent : Nat}
    (c : CallerEntry (shaAddress base) called input n)
    (insideStack : ∀ p, (callerStack called).Contains p → (stackRegion (s.reg 2#5) 720).Contains p)
    (insideOutput : ∀ p, (callerOutput called).Contains p → (finishSailBorrow base s extent).exclusive p)
    (insideInput : ∀ p, (callerInput called n).Contains p → (finishSailBorrow base s extent).protected p) :
    FinishOwned base (finishSailBorrow base s extent) (shaInstructionEvents (callCode input.bytes.size) called) := by
  obtain ⟨inputs, _⟩ := c.decoded_layout
  obtain ⟨_, constructed, _⟩ := serial_sha256 (shaAddress base) called input.bytes inputs c.output_outside
  have exclusive (p : Addr) (owned : (callBorrow (shaAddress base) called n).exclusive p) :
      (finishSailBorrow base s extent).exclusive p := owned.elim (fun hit => .inl (insideStack p hit)) (insideOutput p)
  intro e he a ha
  have on : a ∈ accessTrace (callCode input.bytes.size) called := by
    rw [← sha_events_flatten]
    exact List.mem_flatten.mpr ⟨e, he, ha⟩
  have safe := borrowed_access_safe c constructed.decoded a on
  refine ⟨⟨?_, fun p hit => exclusive p (safe.2.1 p hit), safe.2.2⟩, ?_⟩
  · intro p h
    rcases safe.1 p h with (src | text) | written
    · exact insideInput p src
    · exact .inl (.inl (.inl text))
    · exact .inr (exclusive p written)
  · cases a with
    | read | write => trivial
    | fetch pc width =>
      have positive := constructed.decoded.fetch_width_positive on
      obtain ⟨i, fits, h⟩ := constructed.decoded.fetchBytes on 0 positive
      rw [BitVec.add_zero] at h
      exact .inl (h.symm ▸ caller_region_contains_offset _ c.imageValid i
        (Nat.lt_of_lt_of_le fits (by change codeEnd ≤ image.size; decide +kernel)))

private theorem inner_sha_owned {base : Addr} {s : CPU} {inner : ByteList} {n extent : Nat}
    (entry : CallerEntry (shaAddress base) (innerCallState (enteredFrame .finish s)) inner n)
    (space : 720 ≤ (s.reg 2#5).toNat) (fits : inner.size ≤ extent) :
    FinishOwned base (finishSailBorrow base s extent)
      (shaInstructionEvents (callCode inner.bytes.size) (innerCallState (enteredFrame .finish s))) := by
  let called := innerCallState (enteredFrame .finish s)
  obtain ⟨src, dst, _, _, sp, _, _⟩ := inner_call_registers (enteredFrame .finish s)
  rw [enteredFrame_sp] at dst sp
  rw [enteredFrame_reg .finish s 10#5 (by decide)] at src
  have stack : callerStack called = regionSlice (stackRegion (s.reg 2#5) 720) 0 480 := by
    change (⟨called.reg 2#5 - 480#64, 480⟩ : Region) = _
    rw [sp, BitVec.sub_sub]
    exact (stackRegion_slice _ 720 0 480 (by decide)).symm
  have output : callerOutput called = regionSlice (stackRegion (s.reg 2#5) 720) 568 32 := by
    change (⟨called.reg 11#5, 32⟩ : Region) = _
    rw [dst, stackRegion_slice _ 720 568 32 (by decide)]
    simp only [HmacRoutine.frameSize, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have valid := stackRegion_valid (s.reg 2#5) 720 space
  apply sha_owned (caller_shrink entry)
  · intro p hit
    exact regionSlice_inside _ 0 480 valid (by change 0 + 480 ≤ 720; decide) p (stack ▸ hit)
  · intro p hit
    exact .inl (regionSlice_inside _ 568 32 valid (by change 568 + 32 ≤ 720; decide) p (output ▸ hit))
  · intro p hit
    have sub : callerInput called inner.size = ⟨s.reg 10#5, inner.size⟩  := by
      change (⟨called.reg 10#5, inner.size⟩ : Region) = _
      rw [src]
    exact .inl (.inr (.inl (contains_smaller p _ _ _ fits (sub ▸ hit))))

private theorem outer_sha_owned {base : Addr} {s outer : CPU} {inner : ByteList} {k0 : HmacKeyBlock}
    {extent : Nat}
    (entry : CallerEntry (shaAddress base) (outerCallState outer) (hmacOuter k0 (sha256 inner).2) 120)
    (space : 720 ≤ (s.reg 2#5).toNat) (frame : outer.reg 2#5 = s.reg 2#5 - 240#64)
    (mac : outer.reg 18#5 = s.reg 12#5) :
    FinishOwned base (finishSailBorrow base s extent)
      (shaInstructionEvents (callCode (hmacOuter k0 (sha256 inner).2).bytes.size) (outerCallState outer)) := by
  let called := outerCallState outer
  obtain ⟨src, dst, sp, _, _⟩ := outer_call_registers outer
  rw [frame] at src sp
  rw [mac] at dst
  have stack : callerStack called = regionSlice (stackRegion (s.reg 2#5) 720) 0 480 := by
    change (⟨called.reg 2#5 - 480#64, 480⟩ : Region) = _
    rw [sp, BitVec.sub_sub]
    exact (stackRegion_slice _ 720 0 480 (by decide)).symm
  have input : callerInput called 120 = regionSlice (stackRegion (s.reg 2#5) 720) 480 120 := by
    change (⟨called.reg 10#5, 120⟩ : Region) = _
    rw [src]
    exact (stackRegion_slice _ 720 480 120 (by decide)).symm
  have valid := stackRegion_valid (s.reg 2#5) 720 space
  apply sha_owned entry
  · intro p hit
    exact regionSlice_inside _ 0 480 valid (by change 0 + 480 ≤ 720; decide) p (stack ▸ hit)
  · intro p hit
    have out : callerOutput called = finishOutput s  := by
      change (⟨called.reg 11#5, 32⟩ : Region) = ⟨s.reg 12#5, 32⟩
      rw [dst]
    exact .inr (out ▸ hit)
  · intro p hit
    exact .inr (.inl (regionSlice_inside _ 480 120 valid (by change 480 + 120 ≤ 720; decide) p (input ▸ hit)))

private theorem header_owned {base : Addr} {s : CPU} {extent : Nat} (space : 720 ≤ (s.reg 2#5).toNat) :
    FinishOwned base (finishSailBorrow base s extent)
      (finishHeaderEvents (routineAddress base finish + 0x26#64) (s.reg 2#5 - 240#64)) := by
  have write (off : Nat) (room : off + 8 ≤ 240) :
      FinishGrant base (finishSailBorrow base s extent)
        (.write ((s.reg 2#5 - 240#64) + BitVec.ofNat 64 off) .double) := by
    apply finish_write
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact .inl (frame_cell space _ (by change j < 8 at hj; omega))
  intro e he a ha
  simp only [finishHeaderEvents, List.mem_cons, List.mem_nil_iff, or_false, BitVec.add_assoc,
    BitVec.reduceAdd] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
  · obtain rfl := ha; exact finish_fetch base s extent 0x26 4 (by decide)
  · rcases ha with rfl | rfl
    · exact finish_fetch base s extent 0x2a 2 (by decide)
    · simpa only [BitVec.add_zero] using write 0 (by decide)
  · obtain rfl := ha; exact finish_fetch base s extent 0x2c 2 (by decide)
  · rcases ha with rfl | rfl
    · exact finish_fetch base s extent 0x2e 2 (by decide)
    · exact write 8 (by decide)
  · obtain rfl := ha; exact finish_fetch base s extent 0x30 4 (by decide)
  · rcases ha with rfl | rfl
    · exact finish_fetch base s extent 0x34 2 (by decide)
    · exact write 16 (by decide)

set_option maxHeartbeats 9000000 in
theorem finish_trace_owned {base : Addr} {s : CPU} {inner : ByteList} {k0 : HmacKeyBlock} {extent : Nat}
    {events : List (List Access)} (c : FinishCall base s inner k0 extent)
    (trace : FinishTrace base s inner k0 events) :
    FinishOwned base (finishSailBorrow base s extent) events := by
  obtain ⟨outer, _, first, second, _, frame, mac, rfl⟩ := trace
  have keyValid : (finishKey s).Valid := by
    have unchanged : finishKey (s.put 2#5 (s.reg 2#5 - 240#64)) = finishKey s := by
      simp (config := {decide := true}) only [finishKey, reg_put, if_false]
    exact unchanged ▸ c.resources.keyValid
  have front := prologue_owned (extent := extent) c.pc c.stackAvailable
  have setup : FinishOwned base (finishSailBorrow base s extent)
      (finishInnerSetupEvents (routineAddress base finish + 0x1c#64)) := by
    simpa only [finishInnerSetupEvents, List.map_cons, List.map_nil, BitVec.add_assoc, BitVec.reduceAdd] using
      (finish_fetches (base := base) (s := s) (extent := extent)
        [(0x1c, 2), (0x1e, 2), (0x20, 2), (0x22, 4)] (by decide +kernel))
  have innerRun := inner_sha_owned (base := base) (s := s) (extent := extent) first c.stackAvailable c.accessible
  have header := header_owned (base := base) (s := s) (extent := extent) c.stackAvailable
  have mask : FinishOwned base (finishSailBorrow base s extent)
      (finishMaskEvents (routineAddress base finish + 0x36#64)) := by
    simpa only [finishMaskEvents, List.map_cons, List.map_nil, BitVec.add_assoc, BitVec.reduceAdd,
      BitVec.add_zero, BitVec.reduceOfNat] using
      (finish_fetches (base := base) (s := s) (extent := extent)
        [(0x36, 4), (0x3a, 4), (0x3e, 2), (0x40, 4), (0x44, 2), (0x46, 4), (0x4a, 2),
          (0x4c, 4), (0x50, 4)] (by decide +kernel))
  have last : FinishOwned base (finishSailBorrow base s extent)
      (finishOuterSetupEvents (routineAddress base finish + 0xb4#64)) := by
    simpa only [finishOuterSetupEvents, List.map_cons, List.map_nil, BitVec.add_assoc, BitVec.reduceAdd] using
      (finish_fetches (base := base) (s := s) (extent := extent)
        [(0xb4, 2), (0xb6, 2), (0xb8, 4)] (by decide +kernel))
  have pad := pad_owned (base := base) (s := s) (extent := extent) c.stackAvailable keyValid 8 (by decide)
  have outerRun := outer_sha_owned (base := base) (s := s) (extent := extent) second c.stackAvailable frame mac
  have leave := epilogue_owned (base := base) (s := s) (extent := extent) c.stackAvailable
  exact (((((((front.append setup).append innerRun).append header).append mask).append pad).append last).append outerRun).append leave

end Crypto.HMACSHA256.RISCV64
