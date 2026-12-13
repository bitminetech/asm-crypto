import Proofs.HMACSHA256.X86FinishLocal
import Proofs.HMACSHA256.X86AcceleratedKeySchedule

namespace Crypto.HMACSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline FinishProfile
open KeyProfile (System)
open Crypto.ARM64.Imported (caller_region_contains_offset memoryBytes32)

set_option maxRecDepth 8192
set_option maxHeartbeats 5200000

private def nestedFinishScope (fast : Bool) (base : Val) (s : Cpu) (extent : Nat) : BorrowScope :=
  if fast then Crypto.X86_64.SHA.borrowScope base s extent else callBorrow base s extent

private theorem profile_finish_nested_scope {fast os base s inner key extent authority call length}
    (g : ProfileFinishCaller fast os base s inner key extent authority)
    (stack : call.regs.get .rsp = s.regs.get .rsp - 192#64)
    (src : ∀ p, (inputRegion call length).Contains p →
      (finishInput s extent).Contains p ∨ (profileFinishWorkspace fast s).Contains p)
    (dst : ∀ p, (outputRegion call).Contains p →
      (profileFinishWorkspace fast s).Contains p ∨ (finishMac s).Contains p) :
    let nested := nestedFinishScope fast (x86SHATarget os fast base) call length
    let outer := profileFinishScope fast os base s extent
    (∀ p, nested.protected p → outer.protected p) ∧ (∀ p, nested.exclusive p → outer.exclusive p) := by
  let work := profileFinishWorkspace fast s
  let lower := finishSHAFrameBytes fast
  have valid : work.Valid := stackRegion_valid _ _ g.available
  have inside (off n : Nat) (fits : off + n ≤ lower + 192) (p : Val)
      (h : (regionSlice work off n).Contains p) : work.Contains p :=
    regionSlice_inside _ _ _ valid fits p h
  have slice (off n : Nat) (fits : off ≤ lower + 192) :
      regionSlice work off n = ⟨s.regs.get .rsp - BitVec.ofNat 64 (lower + 192 - off), n⟩ :=
    stackRegion_slice _ _ _ _ fits
  have slot : (⟨call.regs.get .rsp, 8⟩ : Region) = regionSlice work lower 8 := by
    rw [stack, slice _ _ (by omega)]
    rw [show lower + 192 - lower = 192 by omega]
  have common (p : Val) (h : (inputRegion call length).Contains p) :
      (profileFinishScope fast os base s extent).protected p :=
    (src p h).elim (fun inp => .inl (.inl inp)) (fun frame => .inr (.inl frame))
  have out (p : Val) (h : (outputRegion call).Contains p) :
      (profileFinishScope fast os base s extent).exclusive p := dst p h
  have slotOwned (p : Val) (h : (⟨call.regs.get .rsp, 8⟩ : Region).Contains p) :
      (profileFinishScope fast os base s extent).protected p := .inr (.inl (inside lower 8 (by omega) p (slot ▸ h)))
  cases fast with
  | false =>
    have frame : (⟨frameBase call, 504⟩ : Region) = regionSlice work 0 504 := by
      rw [slice 0 504 (by omega)]
      change (⟨call.regs.get .rsp - 504#64, 504⟩ : Region) = ⟨s.regs.get .rsp - 696#64, 504⟩
      rw [stack, BitVec.sub_sub]
      rfl
    have wl (p : Val) (h : (callBorrow (x86SHATarget os false base) call length).exclusive p) :
        (profileFinishScope false os base s extent).exclusive p :=
      h.elim (out p) (fun scratch => .inl (inside 0 504 (by change 0 + 504 ≤ 504 + 192; decide) p (frame ▸ scratch)))
    refine ⟨?_, wl⟩
    rintro p ((input | code | ret) | written)
    · exact common p input
    · exact .inl (.inr (.inr (.inr (.inr code))))
    · exact slotOwned p ret
    · exact .inr (wl p written)
  | true =>
    have frame : (⟨Crypto.X86_64.SHA.stackBuffer call, 136⟩ : Region) = regionSlice work 0 136 := by
      rw [slice 0 136 (by omega)]
      change (⟨call.regs.get .rsp - 136#64, 136⟩ : Region) = ⟨s.regs.get .rsp - 328#64, 136⟩
      rw [stack, BitVec.sub_sub]
      rfl
    have wl (p : Val) (h : (Crypto.X86_64.SHA.borrowScope (x86SHATarget os true base) call length).exclusive p) :
        (profileFinishScope true os base s extent).exclusive p :=
      h.elim (out p) (fun scratch => .inl (inside 0 136 (by change 0 + 136 ≤ 136 + 192; decide) p (frame ▸ scratch)))
    refine ⟨?_, wl⟩
    rintro p (((input | code) | ret) | written)
    · exact common p input
    · exact .inl (.inr (.inr (.inr (.inr code))))
    · exact slotOwned p ret
    · exact .inr (wl p written)

private theorem finish_scope_stack_slice {fast : Bool} {s : Cpu}
    (available : finishSHAFrameBytes fast + 192 ≤ (s.regs.get .rsp).toNat)
    (off n : Nat) (fits : off + n ≤ 184) :
    ∀ p, (⟨s.regs.get .rsp - 184#64 + BitVec.ofNat 64 off, n⟩ : Region).Contains p →
      (profileFinishWorkspace fast s).Contains p := by
  let root := s.regs.get .rsp
  let lower := finishSHAFrameBytes fast
  let whole := profileFinishWorkspace fast s
  have valid := stackRegion_valid root (lower + 192) available
  have base (j : Nat) : (regionSlice whole (lower + 8 + j) n).base = root - 184#64 + BitVec.ofNat 64 j := by
    have cut := congrArg Region.base (stackRegion_slice root (lower + 192) (lower + 8) n (by omega))
    rw [show lower + 192 - (lower + 8) = 184 by omega] at cut
    change whole.base + BitVec.ofNat 64 (lower + 8) = root - 184#64 at cut
    change whole.base + BitVec.ofNat 64 (lower + 8 + j) = _
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, cut]
  intro p h
  have eq : (⟨root - 184#64 + BitVec.ofNat 64 off, n⟩ : Region) = regionSlice whole (lower + 8 + off) n :=
    congrArg (fun ptr => (⟨ptr, n⟩ : Region)) (base off).symm
  exact regionSlice_inside _ _ _ valid (by change lower + 8 + off + n ≤ lower + 192; omega) p (eq ▸ h)

private theorem finish_nested_scopes {fast os base s after inner key extent authority}
    (g : ProfileFinishCaller fast os base s inner key extent authority)
    (body : ProfileFinishBody fast os base (enteredFrame .finish s) after inner key extent authority) :
    let scope := profileFinishScope fast os base s extent
    let first := nestedFinishScope fast (x86SHATarget os fast base)
      (profileInnerCall os fast base (enteredFrame .finish s)) extent
    let second := nestedFinishScope fast (x86SHATarget os fast base)
      (profileOuterCall os fast base body.outerList) 120
    ((∀ p, first.protected p → scope.protected p) ∧ (∀ p, first.exclusive p → scope.exclusive p)) ∧
    ((∀ p, second.protected p → scope.protected p) ∧ (∀ p, second.exclusive p → scope.exclusive p)) := by
  let start := enteredFrame .finish s
  have startSP : start.regs.get .rsp = s.regs.get .rsp - 184#64 := by
    rw [entered_frame_stack, HmacRoutine.locals, BitVec.sub_sub]
    rfl
  obtain ⟨initialInput, initialOutput, _, _, initialStack, _⟩ := inner_call_registers start
  obtain ⟨finalInput, finalOutput, finalStack, _⟩ := outer_call_registers body.outerList
  refine ⟨?_, ?_⟩
  · apply profile_finish_nested_scope g (call := profileInnerCall os fast base start)
    · rw [show (profileInnerCall os fast base start).regs.get .rsp = _ from initialStack, startSP, BitVec.sub_sub]
      rfl
    · intro p h
      apply Or.inl
      change (⟨(profileInnerCall os fast base start).regs.get .rdi, extent⟩ : Region).Contains p at h
      rw [show (profileInnerCall os fast base start).regs.get .rdi = s.regs.get .rdi from
        initialInput.trans (entered_frame_register .finish s .rdi (by decide))] at h
      exact h
    · intro p h
      apply Or.inl
      change (⟨(profileInnerCall os fast base start).regs.get .rsi, 32⟩ : Region).Contains p at h
      rw [show (profileInnerCall os fast base start).regs.get .rsi = s.regs.get .rsp - 184#64 + 88#64 from
        initialOutput.trans (congrArg (· + 88#64) startSP)] at h
      exact finish_scope_stack_slice g.available 88 32 (by decide) p h
  · apply profile_finish_nested_scope g (call := profileOuterCall os fast base body.outerList)
    · rw [show (profileOuterCall os fast base body.outerList).regs.get .rsp = _ from finalStack,
        body.outerListSP, startSP, BitVec.sub_sub]
      rfl
    · intro p h
      apply Or.inr
      change (⟨(profileOuterCall os fast base body.outerList).regs.get .rdi, 120⟩ : Region).Contains p at h
      rw [show (profileOuterCall os fast base body.outerList).regs.get .rdi = s.regs.get .rsp - 184#64 from
        finalInput.trans (body.outerListSP.trans startSP)] at h
      apply finish_scope_stack_slice g.available 0 120 (by decide) p
      simpa only [show (BitVec.ofNat 64 0) = 0#64 from rfl, BitVec.add_zero] using h
    · intro p h
      apply Or.inr
      change (⟨(profileOuterCall os fast base body.outerList).regs.get .rsi, 32⟩ : Region).Contains p at h
      rw [show (profileOuterCall os fast base body.outerList).regs.get .rsi = s.regs.get .rdx from
        finalOutput.trans (body.outerListMac.trans (entered_frame_register .finish s .rdx (by decide)))] at h
      exact h


inductive FinishHashScheduled (fast : Bool) (base : Val) {scope : BorrowScope} (env : Environment scope) (tick : Nat)
    (s : Cpu) : List Event → Cpu → Prop where
  | scalar (isScalar : fast = false) {trace out} :
      ScheduledExecution base env tick s trace out → FinishHashScheduled fast base env tick s trace out
  | accelerated (isAccelerated : fast = true) {events out fuel} :
      Crypto.X86_64.SHA.runScheduled base (acceleratedSHAEnvironment env) fuel tick s = some (out, events) →
      FinishHashScheduled fast base env tick s (events.map finishSHAEvent) out

private theorem finish_hash_schedule {fast base s out message extent authority trace}
    (entry : FinishSHAEntry fast base s message extent authority)
    (execution : FinishSHAExecution fast base s out message extent authority trace)
    (scope : BorrowScope)
    (protectedInside : ∀ p, (nestedFinishScope fast base s extent).protected p → scope.protected p)
    (exclusiveInside : ∀ p, (nestedFinishScope fast base s extent).exclusive p → scope.exclusive p)
    (env : Environment scope) (tick : Nat) (mem : Mem) (keeps : KeepsBorrowed scope s.mem.read mem.read) :
    ∃ final, FinishHashScheduled fast base env tick {s with mem := mem} trace {out with mem := final} ∧
      KeepsBorrowed scope out.mem.read final.read ∧
      ∀ e ∈ trace, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  cases fast with
  | false =>
    have serial : NativeSerial base s out message extent authority trace := execution
    have owns (e : Event) (he : e ∈ trace) : CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
      have original := serial.owned e he
      exact ⟨fun p hp => protectedInside _ (original.1 p hp),
        fun p hp => exclusiveInside _ (original.2.1 p hp), original.2.2⟩
    obtain ⟨final, scheduled, kept⟩ := serial.execution.schedule env owns tick mem keeps
    exact ⟨final, .scalar rfl scheduled, kept, owns⟩
  | true =>
    have caller : Crypto.X86_64.SHA.CallerEntry base s message extent authority := entry
    obtain ⟨events, observed, tape, rfl⟩ := execution
    have grants := caller.trace_authority (Crypto.X86_64.SHA.native_observed_data_footprint caller.native observed tape)
    have code (j : Nat) (hj : j < Crypto.X86_64.SHA.functionBytes) :
        Crypto.X86_64.SHA.protectedBytes base s extent (base + BitVec.ofNat 64 j) :=
      .inl (.inl (.inr (caller_region_contains_offset _ caller.memory.imageValid j
        (Nat.lt_of_lt_of_le hj (show Crypto.X86_64.SHA.functionBytes ≤ Crypto.X86_64.SHA.image.size by decide +kernel)))))
    have localHash (e : Crypto.X86_64.SHA.Event) (he : e ∈ events) :
        Crypto.X86_64.SHA.localForm e.instruction = true := by
      have listed : e.instruction ∈ Crypto.X86_64.SHA.nativeCallCode message.bytes := by
        rw [← tape]
        exact List.mem_map_of_mem he
      exact List.all_eq_true.mp (Crypto.X86_64.SHA.native_tape_local message.bytes) _ listed
    have protect (p : Val) (hp : Crypto.X86_64.SHA.protectedBytes base s extent p) :
        scope.protected p := by
      apply protectedInside
      rcases hp with (shared | exclusive) | slot
      · exact .inl (.inl shared)
      · exact .inr exclusive
      · exact .inl (.inr slot)
    have reads : Crypto.X86_64.SHA.TraceReads scope.protected events :=
      fun e he p hp => protect _ (grants.reads e he p hp).1
    obtain ⟨actual, scheduled, cpu, cells⟩ := Crypto.X86_64.SHA.runObserved.replay
      (acceleratedSHAEnvironment env) (fun j hj => protect _ (code j hj))
      observed localHash reads tick mem (fun p hp => (keeps p hp).symm)
    refine ⟨actual.mem, .accelerated rfl (cpu ▸ scheduled), fun p hp => (cells p hp).symm, ?_⟩
    intro e he
    obtain ⟨event, member, rfl⟩ := List.mem_map.mp he
    have fetch (event : Crypto.X86_64.SHA.Event) (seen : event ∈ events) (j : Nat) (hj : j < event.instruction.len) :
        Crypto.X86_64.SHA.protectedBytes base s extent (event.observation.pc + BitVec.ofNat 64 j) := by
      obtain ⟨off, bound, addr⟩ := Crypto.X86_64.SHA.runObserved.fetch_footprint observed event seen j hj
      rw [addr]
      exact code off bound
    have owned := grants.call_access fetch member
    have accesses : (event.observation.accesses.map fun a => (⟨a.write, a.address, a.bytes⟩ : Crypto.ARM64.Imported.DataAccess)) = event.observation.accesses := by
      have eq : (fun a : Crypto.ARM64.Imported.DataAccess => (⟨a.write, a.address, a.bytes⟩ : Crypto.ARM64.Imported.DataAccess)) = id := by
        funext a
        cases a
        rfl
      rw [eq, List.map_id]
    change CallAccess scope (ReportedAccess _ _ (event.observation.accesses.map _))
    rw [accesses]
    change CallAccess scope event.report
    refine ⟨?_, fun p hp => exclusiveInside p (owned.2.1 p hp), owned.2.2⟩
    intro p hp
    rcases hp with ⟨j, hj, rfl⟩ | data
    · exact protect _ (fetch event member j hj)
    · exact protect _ (grants.reads event member p data).1


def ProfileFinishSerial (fast : Bool) (os : System) (base : Val) (s out : Cpu)
    (inner : ByteList) (key : HmacKeyBlock) (extent : Nat) (authority : Authority) : Prop :=
  ∃ after, ∃ body : ProfileFinishBody fast os base (enteredFrame .finish s) after inner key extent authority,
    ProfileFinishLocalSteps fast os base s after out inner key extent authority body ∧
    ProfileFinishResult s out inner key ∧
    (∀ p, ¬ (profileFinishWorkspace fast s).Contains p → ¬ (finishMac s).Contains p →
      out.mem.read p = s.mem.read p)

theorem profile_finish_serial {fast os base s inner key extent authority}
    (caller : ProfileFinishCaller fast os base s inner key extent authority) :
    ∃ out, ProfileFinishSerial fast os base s out inner key extent authority := by
  obtain ⟨after, out, body, midCode, finalCode, canonicalLink, epilogue, result, frame⟩ :=
    profile_finish_return fast os base s inner key extent authority caller
  exact ⟨out, after, body, profile_finish_local_steps caller body midCode finalCode epilogue canonicalLink, result, frame⟩

structure ProfileFinishSchedule (fast : Bool) (os : System) (base : Val) (s out : Cpu)
    (inner : ByteList) (key : HmacKeyBlock) (extent : Nat) (authority : Authority)
    (env : Environment (profileFinishScope fast os base s extent)) (tick : Nat)
    (trace : List Event) : Prop where
  path : ∃ called hashed prepared hashedAgain front digest middle outer tail,
    ProfileScheduledSteps (x86Finish os fast) base (profileFinishAuthority fast os base s extent authority)
      env tick s front called ∧
    FinishHashScheduled fast (x86SHATarget os fast base) env (tick + front.length) called digest hashed ∧
    ProfileScheduledSteps (x86Finish os fast) base (profileFinishAuthority fast os base s extent authority)
      env (tick + front.length + digest.length) hashed middle prepared ∧
    FinishHashScheduled fast (x86SHATarget os fast base) env
      (tick + front.length + digest.length + middle.length) prepared outer hashedAgain ∧
    ProfileScheduledSteps (x86Finish os fast) base (profileFinishAuthority fast os base s extent authority)
      env (tick + front.length + digest.length + middle.length + outer.length) hashedAgain tail out ∧
    trace = front ++ digest ++ middle ++ outer ++ tail
  owned : ∀ e ∈ trace, CallAccess (profileFinishScope fast os base s extent) (ReportedAccess e.1 e.2.1 e.2.2)
  result : ProfileFinishResult s out inner key
  platform : FinishSHAPlatform out = FinishSHAPlatform s
  frame : ∀ p, (profileFinishScope fast os base s extent).protected p →
    ¬ (profileFinishWorkspace fast s).Contains p → ¬ (finishMac s).Contains p →
    out.mem.read p = s.mem.read p

theorem profile_finish_scheduled (fast : Bool) (os : System) (base : Val) (s : Cpu)
    (inner : ByteList) (key : HmacKeyBlock) (extent : Nat) (authority : Authority)
    (caller : ProfileFinishCaller fast os base s inner key extent authority)
    (env : Environment (profileFinishScope fast os base s extent)) (tick : Nat) :
    ∃ after, ∃ body : ProfileFinishBody fast os base (enteredFrame .finish s) after inner key extent authority,
      ∃ out trace, ProfileFinishSchedule fast os base s out inner key extent authority env tick trace ∧
      trace = finishProfileFront fast os base s ++ body.innerEvents ++ finishProfileMiddle fast os base s ++
        body.outerEvents ++ finishProfileTail base s := by
  obtain ⟨after, serial, body, midCode, finalCode, canonicalLink, epilogue, result, frame⟩ :=
    profile_finish_return fast os base s inner key extent authority caller
  have localRun := profile_finish_local_steps caller body midCode finalCode epilogue canonicalLink
  let before := localRun.enter.append localRun.innerCall
  let between := ((localRun.header.append localRun.mask).append localRun.pad).append localRun.outerCall
  let done := localRun.exit
  let scope := profileFinishScope fast os base s extent
  have narrowed : ScopedAuthority scope (profileFinishAuthority fast os base s extent authority) :=
    ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => h.2⟩
  have beforeOwned := before.borrowed_accesses narrowed
  have betweenOwned := between.borrowed_accesses narrowed
  have doneOwned := done.borrowed_accesses narrowed
  obtain ⟨innerScope, outerScope⟩ := finish_nested_scopes caller body
  let frontEvents := rangeEvents (saveCode .finish) s ++
      rangeEvents (finishInnerProfileCode fast os) (enteredFrame .finish s)
  let middleEvents := ((rangeEvents ((decodeRange finish 0x21 3).getD []) body.afterInner ++
      rangeEvents ((decodeRange finish 0x3b 1).getD []) body.header) ++
      rangeEvents (padCode true 8) body.mask) ++ rangeEvents (finishOuterProfileCode fast os) body.outerList
  let firstTick := tick + frontEvents.length
  let middleTick := firstTick + body.innerEvents.length
  let secondTick := middleTick + middleEvents.length
  let endTick := secondTick + body.outerEvents.length
  obtain ⟨startMemory, firstStep, firstKeeps⟩ :=
    before.schedule env beforeOwned tick s.mem (KeepsBorrowed.refl _ _)
  obtain ⟨innerMemory, innerStep, innerKeeps, innerOwned⟩ :=
    finish_hash_schedule body.innerEntry body.innerHash scope innerScope.1 innerScope.2 env firstTick startMemory firstKeeps
  obtain ⟨secondMemory, middleStep, middleKeeps⟩ :=
    between.schedule env betweenOwned middleTick innerMemory innerKeeps
  obtain ⟨outerMemory, outerStep, outerKeeps, outerOwned⟩ :=
    finish_hash_schedule body.outerEntry body.outerHash scope outerScope.1 outerScope.2 env secondTick secondMemory middleKeeps
  obtain ⟨final, lastStep, lastKeeps⟩ := done.schedule env doneOwned endTick outerMemory outerKeeps
  let out := {serial with mem := final}
  have stable {a b : Cpu} (same : platformState a = platformState b) :
      FinishSHAPlatform a = FinishSHAPlatform b :=
    congrArg (fun p => (p.1, p.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2)) same
  have digest : memoryBytes32 (byteView out.mem) (s.regs.get .rdx) = (hmacFinish inner key).map UInt8.toBitVec := by
    rw [← result.digest]
    apply Vector.ext
    intro i hi
    simp only [memoryBytes32, Vector.getElem_ofFn, byteView_read]
    have hit := caller_region_contains_offset (finishMac s) caller.macValid i hi
    exact lastKeeps _ (Or.inr (show scope.exclusive _ from Or.inr hit))
  refine ⟨after, body, out, frontEvents ++ body.innerEvents ++ middleEvents ++ body.outerEvents ++ rangeEvents (returnCode 136#64 7) after, ⟨?_, ?_, ⟨result.pc, result.stack, result.live, result.status, result.saved, digest⟩,
    ?_, ?_⟩, ?_⟩
  · let entered := {profileInnerCall os fast base (enteredFrame .finish s) with mem := startMemory}
    let path (start : Cpu) := ProfileScheduledSteps (x86Finish os fast) base
      (profileFinishAuthority fast os base s extent authority) env tick start frontEvents entered
    have head : path s := Eq.mp (congrArg path (replace_self s)) firstStep
    exact ⟨_, _, _, _, _, _, _, _, _, head, innerStep, middleStep, outerStep, lastStep, rfl⟩
  · intro e he
    simp only [List.mem_append] at he
    rcases he with ((((h | h) | h) | h) | h)
    · exact beforeOwned e h
    · exact innerOwned e h
    · exact betweenOwned e h
    · exact outerOwned e h
    · exact doneOwned e h
  · exact (stable done.platform).trans (body.outerResult.platform.trans
      ((stable between.platform).trans (body.innerResult.platform.trans (stable before.platform))))
  · exact fun p hp stack output => (lastKeeps p hp).trans (frame p stack output)

  · rw [← localRun.frontPublic, ← localRun.middlePublic, ← localRun.tailPublic]


def finishHashSteps (fast : Bool) (input : ByteList) : Nat :=
  if fast then (Crypto.X86_64.SHA.nativeCallCode input.bytes).length else callSteps input.bytes.size

theorem finish_hash_length {fast base s out input extent authority trace}
    (run : FinishSHAExecution fast base s out input extent authority trace) :
    trace.length = finishHashSteps fast input := by
  cases fast
  · have serial : NativeSerial base s out input extent authority trace := run
    rw [serial.publicTrace, callEvents_length]
    rfl
  · obtain ⟨events, _, instructions, rfl⟩ := run
    have tape := congrArg List.length instructions
    simpa only [List.length_map, finishHashSteps, if_true] using tape

theorem profile_finish_instruction_count {fast os base s after inner key extent authority trace}
    (body : ProfileFinishBody fast os base (enteredFrame .finish s) after inner key extent authority)
    (linked : trace = finishProfileFront fast os base s ++ body.innerEvents ++ finishProfileMiddle fast os base s ++
      body.outerEvents ++ finishProfileTail base s) :
    trace.length = 50 + finishHashSteps fast inner + finishHashSteps fast (hmacOuter key (sha256 inner).2) := by
  have front : (finishProfileFront fast os base s).length = 11 := rfl
  have middle : (finishProfileMiddle fast os base s).length = 31 := by
    simp only [finishProfileMiddle, finishHeaderEvents, finishMaskEvents, finish_header_decoded,
      opad_mask_decoded, Option.getD_some]
    rfl
  have tail : (finishProfileTail base s).length = 8 := rfl
  rw [linked]
  simp only [List.length_append, front, middle, tail, finish_hash_length body.innerHash, finish_hash_length body.outerHash]
  omega

private theorem finish_hash_same_trace {fast base s t out other a b extent extent' auth auth' l r}
    (leftEntry : FinishSHAEntry fast base s a extent auth)
    (rightEntry : FinishSHAEntry fast base t b extent' auth')
    (left : FinishSHAExecution fast base s out a extent auth l)
    (right : FinishSHAExecution fast base t other b extent' auth' r)
    (sp : s.regs.get .rsp = t.regs.get .rsp)
    (src : s.regs.get .rdi = t.regs.get .rdi)
    (dst : s.regs.get .rsi = t.regs.get .rsi)
    (offset : a.offset = b.offset) (count : a.bytes.size = b.bytes.size)
    (link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)) :
    l = r := by
  cases fast with
  | false =>
    have leftRun : NativeSerial base s out a extent auth l := left
    have rightRun : NativeSerial base t other b extent' auth' r := right
    rw [leftRun.publicTrace, rightRun.publicTrace]
    exact call_events_same_arguments sp src dst offset count
  | true =>
    have first : Crypto.X86_64.SHA.CallerEntry base s a extent auth := leftEntry
    have second : Crypto.X86_64.SHA.CallerEntry base t b extent' auth' := rightEntry
    obtain ⟨leftEvents, leftRun, leftTape, rfl⟩ := left
    obtain ⟨rightEvents, rightRun, rightTape, rfl⟩ := right
    obtain ⟨leftOut, newLeft, checkedLeft, _, leftResult, _, _⟩ := Crypto.X86_64.SHA.native_typed_first_return first
    obtain ⟨rightOut, newRight, checkedRight, _, rightResult, _, _⟩ := Crypto.X86_64.SHA.native_typed_first_return second
    have fst := congrArg Prod.fst (Option.some.inj (checkedLeft.symm.trans leftRun))
    have snd := congrArg Prod.fst (Option.some.inj (checkedRight.symm.trans rightRun))
    change leftOut = out at fst
    change rightOut = other at snd
    have sameOffset : s.mem.readSize .q (s.regs.get .rdi + 8) = t.mem.readSize .q (t.regs.get .rdi + 8) := by
      rw [first.offset, second.offset, offset]
    exact congrArg (List.map finishSHAEvent)
      (Crypto.X86_64.SHA.native_observed_trace_eq first.native second.native ⟨sp, src, dst, sameOffset, link⟩ count
        leftRun rightRun leftTape rightTape (fst ▸ leftResult) (snd ▸ rightResult))

theorem ProfileFinishBody.same_nested_trace {fast os base s t out other a b k0 k1 e f auth auth'}
    (left : ProfileFinishBody fast os base (enteredFrame .finish s) out a k0 e auth)
    (right : ProfileFinishBody fast os base (enteredFrame .finish t) other b k1 f auth')
    (same : FinishPublic s t a b) :
    left.innerEvents = right.innerEvents ∧ left.outerEvents = right.outerEvents := by
  let l := enteredFrame .finish s
  let r := enteredFrame .finish t
  have lSP : l.regs.get .rsp = finishAfterPrologue s := by
    rw [entered_frame_stack, HmacRoutine.locals, BitVec.sub_sub]
    rfl
  have rSP : r.regs.get .rsp = finishAfterPrologue t := by
    rw [entered_frame_stack, HmacRoutine.locals, BitVec.sub_sub]
    rfl
  have sp : l.regs.get .rsp = r.regs.get .rsp :=
    lSP.trans ((congrArg (· - 184#64) same.stack).trans rSP.symm)
  obtain ⟨lInput, lOutput, _, _, lCallSP, _⟩ := inner_call_registers l
  obtain ⟨rInput, rOutput, _, _, rCallSP, _⟩ := inner_call_registers r
  obtain ⟨lOuterInput, lOuterOutput, lOuterSP, _⟩ := outer_call_registers left.outerList
  obtain ⟨rOuterInput, rOuterOutput, rOuterSP, _⟩ := outer_call_registers right.outerList
  have ls := (left.outerListSP.trans sp).trans right.outerListSP.symm
  have li := lInput.trans (entered_frame_register .finish s .rdi (by decide))
  have ri := rInput.trans (entered_frame_register .finish t .rdi (by decide))
  have lo := lOuterOutput.trans (left.outerListMac.trans (entered_frame_register .finish s .rdx (by decide)))
  have ro := rOuterOutput.trans (right.outerListMac.trans (entered_frame_register .finish t .rdx (by decide)))
  have innerLink := (left.innerResult.pc.symm.trans left.innerReturn).trans
    (right.innerResult.pc.symm.trans right.innerReturn).symm
  have outerLink := (left.outerResult.pc.symm.trans left.outerReturn).trans
    (right.outerResult.pc.symm.trans right.outerReturn).symm
  exact ⟨finish_hash_same_trace left.innerEntry right.innerEntry left.innerHash right.innerHash
    (lCallSP.trans ((congrArg (· - 8#64) sp).trans rCallSP.symm))
    (li.trans (same.input.trans ri.symm))
    (lOutput.trans ((congrArg (· + 88#64) sp).trans rOutput.symm)) same.offset same.count innerLink,
    finish_hash_same_trace left.outerEntry right.outerEntry left.outerHash right.outerHash
      (lOuterSP.trans ((congrArg (· - 8#64) ls).trans rOuterSP.symm))
      (lOuterInput.trans (ls.trans rOuterInput.symm))
      (lo.trans (same.output.trans ro.symm)) rfl (by rw [hmacOuter_length, hmacOuter_length]) outerLink⟩

end Crypto.HMACSHA256.X86_64
