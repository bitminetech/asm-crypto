import Proofs.HMACSHA256.ARM64AcceleratedKeyShort
import Proofs.HMACSHA256.ARM64Scheduling

namespace Crypto.HMACSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline
open KeyProfile

private theorem zero_access (base sp out : Addr) {e : InstructionObservation} {a : DataAccess}
    (member : e ∈ keyZeroEvents base sp out) (access : a ∈ e.accesses) :
    ∃ off : Nat, off + a.bytes ≤ 64 ∧ a.address = out + BitVec.ofNat 64 off ∧ a.write = true := by
  obtain ⟨i, bound, rfl⟩ := List.mem_map.mp member
  have bound := List.mem_range.mp bound
  simp only [List.mem_cons, List.not_mem_nil, or_false] at access
  rcases access with rfl | rfl
  · refine ⟨16 * i, ?_, rfl, rfl⟩
    change 16 * i + 8 ≤ 64
    omega
  · refine ⟨16 * i + 8, ?_, ?_, rfl⟩
    · change 16 * i + 8 + 8 ≤ 64
      omega
    · simp only [BitVec.add_assoc, BitVec.ofNat_add]

private theorem test_access (base sp input : Addr) (long : Bool)
    {e : InstructionObservation} {a : DataAccess}
    (member : e ∈ keyTestEvents base sp input long) (access : a ∈ e.accesses) :
    a.address = input + 16#64 ∧ a.bytes = 8 ∧ a.write = false := by
  simp only [keyTestEvents, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at access
  all_goals first | contradiction | subst a; exact ⟨rfl, rfl, rfl⟩

private theorem source_access (base sp input : Addr) {e : InstructionObservation} {a : DataAccess}
    (member : e ∈ keySourceEvents base sp input) (access : a ∈ e.accesses) :
    a.address = input + 8#64 ∧ a.bytes = 8 ∧ a.write = false := by
  simp only [keySourceEvents, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at access
  all_goals first | contradiction | subst a; exact ⟨rfl, rfl, rfl⟩

private theorem guard_no_access (wide take : Bool) (pc sp : Addr) {e : InstructionObservation}
    (member : e ∈ copyGuardEvents wide take pc sp) : e.accesses = [] := by
  cases wide <;> simp only [copyGuardEvents, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
    List.not_mem_nil, or_false] at member
  · subst e
    rfl
  · rcases member with rfl | rfl <;> rfl

private theorem cycle_access (wide : Bool) (pc sp src dst : Addr)
    {e : InstructionObservation} {a : DataAccess}
    (member : e ∈ copyCycleEvents wide true pc sp src dst) (access : a ∈ e.accesses) :
    a.address = (if a.write then dst else src) ∧ a.bytes = (copyWidth wide).bytes := by
  simp only [copyCycleEvents, ↓reduceIte, List.mem_append] at member
  rcases member with guard | body
  · simp [guard_no_access _ _ _ _ guard] at access
  · simp only [copyBodyEvents, List.mem_cons, List.not_mem_nil, or_false] at body
    rcases body with rfl | rfl | rfl | rfl
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at access
    all_goals first | contradiction | subst a; exact ⟨rfl, rfl⟩

private theorem iteration_access (wide : Bool) (pc sp src dst : Addr)
    (n : Nat) {e : InstructionObservation} {a : DataAccess}
    (member : e ∈ copyIterationEvents wide pc sp src dst n) (access : a ∈ e.accesses) :
    ∃ off : Nat, off + a.bytes ≤ (copyWidth wide).bytes * n ∧
      a.address = (if a.write then dst else src) + BitVec.ofNat 64 off := by
  induction n with
  | zero => simp [copyIterationEvents] at member
  | succ n ih =>
    simp only [copyIterationEvents, List.mem_append] at member
    rw [Nat.mul_succ]
    rcases member with earlier | last
    · obtain ⟨off, fits, address⟩ := ih earlier
      exact ⟨off, by omega, address⟩
    · obtain ⟨address, width⟩ := cycle_access wide _ _ _ _ last access
      refine ⟨(copyWidth wide).bytes * n, by omega, ?_⟩
      rw [address]
      cases a.write <;> rfl

private theorem payload_access (pc sp src dst : Addr) (n : Nat)
    {e : InstructionObservation} {a : DataAccess}
    (member : e ∈ copyPayloadEvents pc sp src dst n) (access : a ∈ e.accesses) :
    ∃ off : Nat, off + a.bytes ≤ n ∧
      a.address = (if a.write then dst else src) + BitVec.ofNat 64 off := by
  have count := Nat.mod_add_div n 8
  simp only [copyPayloadEvents, List.mem_append] at member
  rcases member with ((word | wordGuard) | tail) | tailGuard
  · obtain ⟨off, fits, addr⟩ := iteration_access true pc sp src dst (n / 8) word access
    change off + a.bytes ≤ 8 * (n / 8) at fits
    exact ⟨off, by omega, addr⟩
  · simp [guard_no_access _ _ _ _ wordGuard] at access
  · obtain ⟨off, fits, addr⟩ := iteration_access false _ _ _ _ _ tail access
    change off + a.bytes ≤ 1 * (n % 8) at fits
    refine ⟨8 * (n / 8) + off, by omega, ?_⟩
    rw [addr, BitVec.ofNat_add, ← BitVec.add_assoc]
    cases a.write <;> rfl
  · simp [guard_no_access _ _ _ _ tailGuard] at access

def profileKeyScope (fast : Bool) (os : System) (base : Addr) (s : Arm64.State) (extent : Nat) : BorrowScope where
  shared p := (keyInput s extent).Contains p ∨ (profileKeyText fast os base).Contains p ∨
    (profileSHAText fast os base).Contains p
  exclusive p := (keyOutput s).Contains p ∨ (profileKeyFrame fast s).Contains p

private theorem byte_in_region (r : Region) (valid : r.Valid) {a : DataAccess} {i off : Nat}
    (address : a.address = r.base + BitVec.ofNat 64 off) (fits : off + a.bytes ≤ r.bytes) (byte : i < a.bytes) :
    r.Contains (a.address + BitVec.ofNat 64 i) := by
  rw [address, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset r valid _ (by omega)

private theorem stack_byte_in_frame (fast : Bool) (s : Arm64.State) (available : profileKeyFrameBytes fast ≤ s.sp.toNat)
    {a : DataAccess} {i off : Nat}
    (address : a.address = s.sp - 96#64 + BitVec.ofNat 64 off)
    (fits : off + a.bytes ≤ 96) (byte : i < a.bytes) :
    (profileKeyFrame fast s).Contains (a.address + BitVec.ofNat 64 i) := by
  let work := profileKeyFrame fast s
  let spill := regionSlice work (profileKeySpillOffset fast) 96
  have valid : work.Valid := stackRegion_valid _ _ available
  have spillFits : profileKeySpillOffset fast + 96 ≤ work.bytes := (profileKeySpillEnd fast).le
  apply regionSlice_inside work (profileKeySpillOffset fast) 96 valid spillFits
  apply byte_in_region spill (regionSlice_valid work (profileKeySpillOffset fast) 96 valid spillFits) (off := off) _ fits byte
  rw [show spill.base = s.sp - 96#64 from
    profileKeySpillBase fast s]
  exact address

private theorem fetch_owned (fast : Bool) (os : System) (base : Addr) (s before out : Arm64.State)
    (extent : Nat) (events : List InstructionObservation)
    (run : RoutineLocalSteps (programAt (armKey os fast) base) before events out)
    (valid : (profileKeyText fast os base).Valid) (e : InstructionObservation) (member : e ∈ events)
    (i : Nat) (width : i < 4) :
    (profileKeyScope fast os base s extent).protected (e.pc + BitVec.ofNat 64 i) := by
  obtain ⟨off, bound, address⟩ := run.fetch_footprint e member i width
  rw [address]
  exact .inl (.inr (.inl (caller_region_contains_offset (profileKeyText fast os base) valid off
    (by simpa [programAt, profileKeyText] using bound))))

private theorem call_access_of_data (scope : BorrowScope) (e : InstructionObservation)
    (fetch : ∀ i < 4, scope.protected (e.pc + BitVec.ofNat 64 i))
    (data : ∀ a ∈ e.accesses, ∀ i < a.bytes,
      if a.write then scope.exclusive (a.address + BitVec.ofNat 64 i)
      else scope.protected (a.address + BitVec.ofNat 64 i)) :
    CallAccess scope (observedAccessEvent e) := by
  refine ⟨?_, ?_, fun _ h => h, fun _ h => h⟩
  · intro p read
    rcases read with ⟨i, width, rfl⟩ | ⟨a, member, kind, i, width, rfl⟩
    · exact fetch i width
    · simpa [kind] using data a member i width
  · rintro p ⟨a, member, kind, i, width, rfl⟩
    simpa [kind] using data a member i width

private theorem clear_data (fast : Bool) (os : System) (base : Addr) (s : Arm64.State) (extent : Nat)
    (available : profileKeyFrameBytes fast ≤ s.sp.toNat) (valid : (keyOutput s).Valid)
    {e : InstructionObservation} (member : e ∈ acceleratedKeyClearTrace base s)
    (a : DataAccess) (access : a ∈ e.accesses) (i : Nat) (byte : i < a.bytes) :
    if a.write then (profileKeyScope fast os base s extent).exclusive (a.address + BitVec.ofNat 64 i)
    else (profileKeyScope fast os base s extent).protected (a.address + BitVec.ofNat 64 i) := by
  rcases List.mem_append.mp member with enter | zero
  · obtain ⟨off, fits, addr, kind⟩ := frame_enter_access _ _ enter access
    rw [kind]
    exact .inr (stack_byte_in_frame fast s available addr fits byte)
  · obtain ⟨off, fits, addr, kind⟩ := zero_access _ _ _ zero access
    rw [kind]
    exact .inl (byte_in_region (keyOutput s) valid addr fits byte)

private theorem return_data (fast : Bool) (os : System) (base : Addr) (s : Arm64.State) (extent : Nat)
    (available : profileKeyFrameBytes fast ≤ s.sp.toNat)
    {e : InstructionObservation} (member : e ∈ acceleratedKeyReturnTrace base s)
    (a : DataAccess) (access : a ∈ e.accesses) (i : Nat) (byte : i < a.bytes) :
    if a.write then (profileKeyScope fast os base s extent).exclusive (a.address + BitVec.ofNat 64 i)
    else (profileKeyScope fast os base s extent).protected (a.address + BitVec.ofNat 64 i) := by
  obtain ⟨off, fits, addr, kind⟩ := frame_return_access _ _ _ member access
  rw [kind]
  exact .inr (.inr (stack_byte_in_frame fast s available addr fits byte))

private theorem header_data (fast : Bool) (os : System) (base : Addr) (s : Arm64.State) (extent : Nat)
    (valid : (keyInput s extent).Valid) (header : 24 ≤ extent)
    {a : DataAccess} (off : Nat) (fits : off + 8 ≤ 24)
    (addr : a.address = s.readReg64 .x0 + BitVec.ofNat 64 off) (width : a.bytes = 8)
    (kind : a.write = false) (i : Nat) (byte : i < a.bytes) :
    if a.write then (profileKeyScope fast os base s extent).exclusive (a.address + BitVec.ofNat 64 i)
    else (profileKeyScope fast os base s extent).protected (a.address + BitVec.ofNat 64 i) := by
  rw [kind]
  exact .inl (.inl (byte_in_region (keyInput s extent) valid addr (by
    change off + a.bytes ≤ extent
    omega) byte))

theorem profile_key_return_owned (fast : Bool) (os : System) (base : Addr) (s before out : Arm64.State)
    (input : ByteList) (extent : Nat) (authority : Authority)
    (caller : ProfileKeyCaller fast os base s input extent authority)
    (run : RoutineLocalSteps (programAt (armKey os fast) base) before (acceleratedKeyReturnTrace base s) out) :
    ∀ e ∈ acceleratedKeyReturnTrace base s, CallAccess (profileKeyScope fast os base s extent) (observedAccessEvent e) := by
  intro e member
  exact call_access_of_data _ _ (fetch_owned fast os base s _ _ extent _ run caller.keyValid e member)
    (return_data fast os base s extent caller.available member)

theorem profile_key_long_prefix_owned (fast : Bool) (os : System) (base : Addr) (s out : Arm64.State)
    (input : ByteList) (extent : Nat) (authority : Authority)
    (caller : ProfileKeyCaller fast os base s input extent authority)
    (run : RoutineLocalSteps (programAt (armKey os fast) base) s (acceleratedKeyLongPrefix base s) out) :
    ∀ e ∈ acceleratedKeyLongPrefix base s, CallAccess (profileKeyScope fast os base s extent) (observedAccessEvent e) := by
  intro e member
  apply call_access_of_data _ _ (fetch_owned fast os base s _ _ extent _ run caller.keyValid e member)
  rcases List.mem_append.mp member with clear | test
  · exact clear_data fast os base s extent caller.available caller.outputValid clear
  · intro a access i byte
    obtain ⟨addr, width, kind⟩ := test_access _ _ _ _ test access
    obtain ⟨header, _, _, _⟩ := caller.layout
    exact header_data fast os base s extent caller.inputValid (by have := caller.fits; omega)
      16 (by decide) addr width kind i byte

set_option maxRecDepth 8192 in
theorem profile_key_short_owned (fast : Bool) (os : System) (base : Addr) (s out : Arm64.State)
    (input : ByteList) (extent : Nat) (authority : Authority)
    (caller : ProfileKeyCaller fast os base s input extent authority) (short : input.bytes.size ≤ 64)
    (run : RoutineLocalSteps (programAt (armKey os fast) base) s (acceleratedKeyShortTrace base s input) out) :
    ∀ e ∈ acceleratedKeyShortTrace base s input,
      CallAccess (profileKeyScope fast os base s extent) (observedAccessEvent e) := by
  intro e member
  apply call_access_of_data _ _ (fetch_owned fast os base s _ _ extent _ run caller.keyValid e member)
  change e ∈ acceleratedKeyClearTrace base s ++
    (keyShortEvents (acceleratedKeyModelBase base) (s.sp - 96#64) (s.readReg64 .x0)
      (s.readReg64 .x1) input ++ acceleratedKeyReturnTrace base s) at member
  rcases List.mem_append.mp member with clear | member
  · exact clear_data fast os base s extent caller.available caller.outputValid clear
  rcases List.mem_append.mp member with member | ret
  swap
  · exact return_data fast os base s extent caller.available ret
  rw [keyShortEvents, List.mem_append, List.mem_append, List.mem_append] at member
  obtain ⟨header, _, _, payloadFits⟩ := caller.layout
  have extentHeader : 24 ≤ extent := by have := caller.fits; omega
  rcases member with ((test | source) | payload) | jump
  · intro a access i byte
    obtain ⟨addr, width, kind⟩ := test_access _ _ _ _ test access
    exact header_data fast os base s extent caller.inputValid extentHeader 16 (by decide) addr width kind i byte
  · intro a access i byte
    obtain ⟨addr, width, kind⟩ := source_access _ _ _ source access
    exact header_data fast os base s extent caller.inputValid extentHeader 8 (by decide) addr width kind i byte
  · intro a access i byte
    obtain ⟨off, fits, addr⟩ := payload_access _ _ _ _ _ payload access
    cases kind : a.write
    · simp only [kind, Bool.false_eq_true, ↓reduceIte] at addr ⊢
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at addr
      exact .inl (.inl (byte_in_region (keyInput s extent) caller.inputValid addr (by
        change input.offset + off + a.bytes ≤ extent
        have := caller.fits
        omega) byte))
    · simp only [kind, ↓reduceIte] at addr ⊢
      exact .inl (byte_in_region (keyOutput s) caller.outputValid addr (fits.trans short) byte)
  · intro a access
    simp only [keyJumpEvents, List.mem_cons, List.not_mem_nil, or_false] at jump
    rcases jump with rfl | rfl <;> simp at access

def profileKeyBLTrace (fast : Bool) (os : System) (base sp : Addr) : InstructionObservation :=
  ⟨base + 0x74#64, relocatedKeyTarget os fast base, sp, sp, []⟩

set_option maxRecDepth 8192 in
theorem profile_key_bl_local (fast : Bool) (os : System) (base : Addr) (s : Arm64.State)
    (pc : s.pc = base + 0x74#64) (live : s.status = .Running)
    (loaded : (programAt (armKey os fast) base).CodeLoaded s.mem) :
    RoutineLocalSteps (programAt (armKey os fast) base) s [profileKeyBLTrace fast os base s.sp]
      (relocatedKeyCall os fast base s) := by
  let disp := BitVec.ofInt 64 (armSHAOffset os fast - 0x74)
  have decoded : decodeAt (armKey os fast) 0x74 = some (.bl disp) := by cases fast <;> cases os <;> decide +kernel
  have fetched := fetch_at (armKey os fast) base s 0x74 (.bl disp) loaded pc (by decide) decoded
  have codeLen : 0x74 + 4 ≤ (programAt (armKey os fast) base).code.length := by change 120 ≤ (armKey os fast).image.size; cases fast <;> cases os <;> decide +kernel
  have fit : ∃ off : Nat, off + 4 ≤ (programAt (armKey os fast) base).code.length ∧
      s.pc = (programAt (armKey os fast) base).base + BitVec.ofNat 64 off := ⟨0x74, codeLen, pc⟩
  have decoder : decodeRange (armKey os fast) 0x74 1 = some [.bl disp] := by cases fast <;> cases os <;> decide +kernel
  have ran := relocated_key_call os fast base s pc
  unfold runRange at ran
  rw [decoder] at ran
  have after : Arm64.execInstWithSvc Arm64.noSyscalls (.bl disp) s = relocatedKeyCall os fast base s :=
    Option.some.inj ran
  have obs : instructionObservation (.bl disp) s = profileKeyBLTrace fast os base s.sp := by
    simp only [instructionObservation, dataAccesses, after, profileKeyBLTrace, relocatedKeyCall, pc]
    rfl
  rw [← after, ← obs]
  exact .step (by rfl) live fit fetched (.nil _)

theorem profile_key_bl_owned (fast : Bool) (os : System) (base : Addr) (s tested : Arm64.State)
    (extent : Nat) (stk : tested.sp = s.sp - 96#64) (valid : (profileKeyText fast os base).Valid)
    (run : RoutineLocalSteps (programAt (armKey os fast) base) tested
      [profileKeyBLTrace fast os base tested.sp] (relocatedKeyCall os fast base tested)) :
    CallAccess (profileKeyScope fast os base s extent) (observedAccessEvent (profileKeyBLTrace fast os base (s.sp - 96#64))) := by
  rw [← stk]
  refine call_access_of_data _ _ (fetch_owned fast os base s _ _ extent _ run valid _ (by simp)) ?_
  intro a none
  simp [profileKeyBLTrace] at none

abbrev acceleratedKeyScope := profileKeyScope true

abbrev accelerated_key_return_owned := profile_key_return_owned true

abbrev accelerated_key_long_prefix_owned := profile_key_long_prefix_owned true

abbrev accelerated_key_short_owned := profile_key_short_owned true

abbrev acceleratedKeyBLTrace := profileKeyBLTrace true

abbrev accelerated_key_bl_local := profile_key_bl_local true

abbrev accelerated_key_bl_owned := profile_key_bl_owned true

end Crypto.HMACSHA256.ARM64
