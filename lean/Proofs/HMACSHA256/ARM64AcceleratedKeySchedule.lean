import Proofs.HMACSHA256.ARM64AcceleratedKeyAccess
import Proofs.ARM64.SHAAuthorizedTrace
import Proofs.HMACSHA256.ARM64AcceleratedKeyLong

namespace Crypto.HMACSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline
open KeyProfile

def AcceleratedKeySamePublic (s t : Arm64.State) (input other : ByteList) : Prop :=
  s.sp = t.sp ∧ s.readReg64 .lr = t.readReg64 .lr ∧ s.readReg64 .x0 = t.readReg64 .x0 ∧
    s.readReg64 .x1 = t.readReg64 .x1 ∧ input.offset = other.offset ∧ input.bytes.size = other.bytes.size

theorem accelerated_key_short_public (base : Addr) {s t : Arm64.State} {input other : ByteList}
    (same : AcceleratedKeySamePublic s t input other) :
    acceleratedKeyShortTrace base s input = acceleratedKeyShortTrace base t other := by
  obtain ⟨sp, link, source, dest, offset, count⟩ := same
  simp only [acceleratedKeyShortTrace, acceleratedKeyClearTrace, keyShortEvents,
    acceleratedKeyReturnTrace, sp, link, source, dest, offset, count]

structure AcceleratedKeyResult (s out : Crypto.ARM64.CallFrame.State) (input : ByteList) : Prop where
  stack : out.cpu.sp = s.cpu.sp
  returnPC : out.cpu.pc = s.cpu.readReg64 .lr
  live : out.cpu.status = .Running
  status : out.cpu.readReg64 .x0 = 0
  fpcr : out.fpcr = s.fpcr
  x18 : out.cpu.readReg64 (.gpr 18#5) = s.cpu.readReg64 (.gpr 18#5)
  vectors : Crypto.ARM64.SHA.PreservedVectors s.cpu out.cpu
  fpsr : out.cpu.fpsr = s.cpu.fpsr
  tls : out.cpu.tpidrEl0 = s.cpu.tpidrEl0
  saved : ∀ i : Fin 12, out.cpu.readReg64 (savedRegister i.val) = s.cpu.readReg64 (savedRegister i.val)
  bytes : ∀ i : Fin 64, out.cpu.mem.read8 (s.cpu.readReg64 .x1 + BitVec.ofNat 64 i.val) =
    (hmacKey input)[i.val].toBitVec

def ProfileKeyFrameResult (fast : Bool) (os : System) (base : Addr) (extent : Nat) (s out : Arm64.State) : Prop :=
  ∀ p, (profileKeyScope fast os base s extent).protected p →
    ¬ (profileKeyFrame fast s).Contains p → ¬ (keyOutput s).Contains p → out.mem.cells p = s.mem.cells p

theorem profile_key_frame_resume {fast : Bool} {os : System} {base : Addr} {extent : Nat}
    {s serial out : Arm64.State}
    (serialFrame : ∀ p, ¬ (profileKeyFrame fast s).Contains p → ¬ (keyOutput s).Contains p →
      serial.mem.cells p = s.mem.cells p)
    (cells : SameCellsOn (profileKeyScope fast os base s extent).protected serial.mem out.mem) :
    ProfileKeyFrameResult fast os base extent s out := by
  intro p owned offStack offOut
  exact (cells p owned).symm.trans (serialFrame p offStack offOut)

theorem AcceleratedKeyResult.resume {fast : Bool} {os : System} {base : Addr} {extent : Nat}
    {s serial out : Crypto.ARM64.CallFrame.State} {input : ByteList} {authority : Authority}
    (result : AcceleratedKeyResult s serial input)
    (caller : ProfileKeyCaller fast os base s.cpu input extent authority)
    (cpu : CPUProjection serial.cpu = CPUProjection out.cpu)
    (cells : SameCellsOn (profileKeyScope fast os base s.cpu extent).protected serial.cpu.mem out.cpu.mem)
    (fpcr : serial.fpcr = out.fpcr) : AcceleratedKeyResult s out input := by
  refine ⟨?_, ?_, ?_, ?_, fpcr.symm.trans result.fpcr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (congrArg Arm64.State.sp cpu).symm.trans result.stack
  · exact (congrArg Arm64.State.pc cpu).symm.trans result.returnPC
  · exact (congrArg Arm64.State.status cpu).symm.trans result.live
  · exact (congrArg (·.readReg64 .x0) cpu).symm.trans result.status
  · exact (congrArg (·.readReg64 (.gpr 18#5)) cpu).symm.trans result.x18
  · intro r lo hi
    exact (congrArg (·.readVReg128 r) cpu).symm.trans (result.vectors r lo hi)
  · exact (congrArg Arm64.State.fpsr cpu).symm.trans result.fpsr
  · exact (congrArg Arm64.State.tpidrEl0 cpu).symm.trans result.tls
  · intro i
    exact (congrArg (fun s : Arm64.State => s.readReg64 (savedRegister i.val)) cpu).symm.trans (result.saved i)
  · intro i
    have owned := caller_region_contains_offset (keyOutput s.cpu) caller.outputValid i.val i.isLt
    have agree := cells _ (.inr (.inl owned))
    change serial.cpu.mem.cells (s.cpu.readReg64 .x1 + BitVec.ofNat 64 i.val) = out.cpu.mem.cells (s.cpu.readReg64 .x1 + BitVec.ofNat 64 i.val) at agree
    unfold Arm64.Memory.read8
    rw [← agree]
    exact result.bytes i

theorem profile_key_short_scheduled (fast : Bool) (os : System) (base : Addr)
    (s : Crypto.ARM64.CallFrame.State) (input : ByteList) (extent : Nat) (authority : Authority)
    (caller : ProfileKeyCaller fast os base s.cpu input extent authority) (short : input.bytes.size ≤ 64)
    (env : BorrowEnvironment (profileKeyScope fast os base s.cpu extent) (fun _ => True)) (tick : Nat) :
    ∃ out : Crypto.ARM64.CallFrame.State, ∃ events,
      RoutineScheduledSteps (programAt (armKey os fast) base) env tick s.cpu events out.cpu ∧
      events = acceleratedKeyShortTrace base s.cpu input ∧
      (∀ e ∈ events, CallAccess (profileKeyScope fast os base s.cpu extent) (observedAccessEvent e)) ∧
      events.length = 28 + 6 * (input.bytes.size / 8) + 5 * (input.bytes.size % 8) ∧
      AcceleratedKeyResult s out input ∧ ProfileKeyFrameResult fast os base extent s.cpu out.cpu := by
  obtain ⟨serial, events, run, steps, rfl, stack, pc, live, status, fpcr, platform, saved, bytes, frame⟩ :=
    profile_key_short_first_return fast os base s input extent authority caller short
  have ready : AcceleratedKeyResult s serial input :=
    ⟨stack, pc, live, status, fpcr, congrArg Prod.fst platform,
      (fun r _ _ => congrArg (fun p => p.2.1.read r) platform),
      congrArg (fun p => p.2.2.1) platform, congrArg (fun p => p.2.2.2) platform, saved, bytes⟩
  have owned := profile_key_short_owned fast os base s.cpu serial.cpu input extent authority caller short run
  obtain ⟨actual, scheduled, cpu, cells⟩ := run.schedule env owned live tick s.cpu rfl (fun _ _ => rfl)
  exact ⟨⟨actual, serial.fpcr⟩, _, scheduled, rfl, owned, steps, ready.resume caller cpu cells rfl, profile_key_frame_resume frame cells⟩

abbrev AcceleratedKeyFrameResult := ProfileKeyFrameResult true
abbrev accelerated_key_short_scheduled := profile_key_short_scheduled true

theorem accelerated_key_short_scheduled_pair (os : System) (base : Addr)
    (s t : Crypto.ARM64.CallFrame.State) (input other : ByteList) (extent otherExtent : Nat)
    (authority otherAuthority : Authority)
    (caller : AcceleratedKeyCaller os base s.cpu input extent authority)
    (otherCaller : AcceleratedKeyCaller os base t.cpu other otherExtent otherAuthority)
    (same : AcceleratedKeySamePublic s.cpu t.cpu input other) (short : input.bytes.size ≤ 64)
    (env : BorrowEnvironment (acceleratedKeyScope os base s.cpu extent) (fun _ => True))
    (otherEnv : BorrowEnvironment (acceleratedKeyScope os base t.cpu otherExtent) (fun _ => True))
    (tick otherTick : Nat) :
    ∃ out otherOut : Crypto.ARM64.CallFrame.State, ∃ events,
      RoutineScheduledSteps (programAt (armKey os true) base) env tick s.cpu events out.cpu ∧
      (∀ e ∈ events, CallAccess (acceleratedKeyScope os base s.cpu extent) (observedAccessEvent e)) ∧
      RoutineScheduledSteps (programAt (armKey os true) base) otherEnv otherTick t.cpu events otherOut.cpu ∧
      (∀ e ∈ events, CallAccess (acceleratedKeyScope os base t.cpu otherExtent) (observedAccessEvent e)) ∧
      events.length = 28 + 6 * (input.bytes.size / 8) + 5 * (input.bytes.size % 8) ∧
      AcceleratedKeyResult s out input ∧ AcceleratedKeyResult t otherOut other ∧
      AcceleratedKeyFrameResult os base extent s.cpu out.cpu ∧
      AcceleratedKeyFrameResult os base otherExtent t.cpu otherOut.cpu := by
  have short' := same.2.2.2.2.2 ▸ short
  obtain ⟨out, _, path, rfl, owned, steps, result, frame⟩ :=
    accelerated_key_short_scheduled os base s input extent authority caller short env tick
  obtain ⟨otherOut, _, otherPath, rfl, otherOwned, _, otherResult, otherFrame⟩ :=
    accelerated_key_short_scheduled os base t other otherExtent otherAuthority otherCaller short' otherEnv otherTick
  rw [← accelerated_key_short_public base same] at otherPath
  rw [← accelerated_key_short_public base same] at otherOwned
  exact ⟨out, otherOut, _, path, owned, otherPath, otherOwned, steps, result, otherResult, frame, otherFrame⟩

private theorem nested_scope (os : System) (base : Addr) (s tested : Arm64.State)
    (input : ByteList) (extent : Nat) (authority : Authority)
    (caller : AcceleratedKeyCaller os base s input extent authority)
    (stack : tested.sp = s.sp - 96#64) (src : tested.readReg64 .x0 = s.readReg64 .x0)
    (dst : tested.readReg64 .x1 = s.readReg64 .x1) :
    let target := relocatedKeyTarget os true base
    let start := relocatedKeyCall os true base tested
    let nested := Crypto.ARM64.SHA.callMemory target start extent
    let scope := acceleratedKeyScope os base s extent
    (∀ p, nested.scope.protected p → scope.protected p) ∧
    (∀ p, nested.scope.exclusive p → scope.exclusive p) := by
  let start := relocatedKeyCall os true base tested
  let work := acceleratedKeyFrame s
  let inner := Crypto.ARM64.SHA.callMemory (relocatedKeyTarget os true base) start extent
  have src' : start.readReg64 .x0 = s.readReg64 .x0 := by
    simpa (config := {decide := true}) [start, relocatedKeyCall, reg_write_gpr, Arm64.Reg.lr, Arm64.Reg.x0] using src
  have dst' : start.readReg64 .x1 = s.readReg64 .x1 := by
    simpa (config := {decide := true}) [start, relocatedKeyCall, reg_write_gpr, Arm64.Reg.lr, Arm64.Reg.x1] using dst
  have srcMem : inner.input = keyInput s extent := by
    change (⟨start.readReg64 .x0, extent⟩ : Region) = _
    rw [src']
    rfl
  have outMem : inner.digest = regionSlice (keyOutput s) 0 32 := by
    change (⟨start.readReg64 .x1, 32⟩ : Region) = _
    simp [dst', regionSlice, keyOutput]
  have frameMem : inner.frame = regionSlice work 0 128 := by
    change (⟨tested.sp - 128#64, 128⟩ : Region) = _
    rw [stack, BitVec.sub_sub]
    exact (stackRegion_slice _ 224 0 128 (by decide)).symm
  have exclusive (p : Addr) (inside : inner.scope.exclusive p) :
      (acceleratedKeyScope os base s extent).exclusive p := by
    rcases inside with output | frame
    · exact .inl (regionSlice_inside _ 0 32 caller.outputValid (by change 32 ≤ 64; decide) p (outMem ▸ output))
    · exact .inr (regionSlice_inside _ 0 128 (stackRegion_valid _ _ caller.available)
        (by change 128 ≤ 224; decide) p (frameMem ▸ frame))
  refine ⟨?_, exclusive⟩
  rintro p ((source | code) | work)
  · exact .inl (.inl (srcMem ▸ source))
  · exact .inl (.inr (.inr code))
  · exact .inr (exclusive p work)

private theorem lift_sha_access {inner outer : BorrowScope} {event : AccessEvent}
    (access : CallAccess inner event)
    (covered : ∀ p, inner.protected p → outer.protected p)
    (exclusive : ∀ p, inner.exclusive p → outer.exclusive p) : CallAccess outer event :=
  ⟨fun p hit => covered p (access.1 p hit), fun p hit => exclusive p (access.2.1 p hit), access.2.2⟩

def acceleratedKeySHAEnvironment {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True)) : Crypto.ARM64.SHA.Environment scope.protected where
  resume := env.advance
  registers := fun tick s => (env.cpu tick s).symm
  protectedCells := fun tick s => env.cells tick s trivial

theorem accelerated_key_long_scheduled (os : System) (base : Addr)
    (s : Crypto.ARM64.CallFrame.State) (input : ByteList) (extent : Nat) (authority : Authority)
    (caller : AcceleratedKeyCaller os base s.cpu input extent authority) (long : 64 < input.bytes.size)
    (env : BorrowEnvironment (acceleratedKeyScope os base s.cpu extent) (fun _ => True)) (tick : Nat) :
    let p := programAt (armKey os true) base
    let front := acceleratedKeyLongPrefix base s.cpu ++ [acceleratedKeyBLTrace os base (s.cpu.sp - 96#64)]
    let suffix := acceleratedKeyReturnTrace base s.cpu
    let target := relocatedKeyTarget os true base
    ∃ (tested serialSHA serialAfter actualSHA actualAfter : Arm64.State)
        (out : Crypto.ARM64.CallFrame.State) (shaEvents : List Crypto.ARM64.SHA.Event),
      tested.sp = s.cpu.sp - 96#64 ∧ tested.readReg64 .x0 = s.cpu.readReg64 .x0 ∧
      tested.readReg64 .x1 = s.cpu.readReg64 .x1 ∧ tested.pc = base + 0x74#64 ∧
      serialSHA = relocatedKeyCall os true base tested ∧
      Crypto.ARM64.SHA.CallerEntry target serialSHA input extent authority ∧
      Crypto.ARM64.SHA.ObservedSteps target serialSHA serialAfter shaEvents true ∧
      RoutineScheduledSteps p env tick s.cpu front actualSHA ∧ front.length = 15 ∧
      (∀ e ∈ front, CallAccess (acceleratedKeyScope os base s.cpu extent) (observedAccessEvent e)) ∧
      Crypto.ARM64.SHA.runScheduled target (acceleratedKeySHAEnvironment env) shaEvents.length
        (tick + front.length) actualSHA = some (actualAfter, shaEvents) ∧
      (∀ e ∈ shaEvents, CallAccess (acceleratedKeyScope os base s.cpu extent) e.report) ∧
      RoutineScheduledSteps p env (tick + front.length + shaEvents.length) actualAfter suffix out.cpu ∧
      suffix.length = 7 ∧
      (∀ e ∈ suffix, CallAccess (acceleratedKeyScope os base s.cpu extent) (observedAccessEvent e)) ∧
      AcceleratedKeyResult s out input ∧
      AcceleratedKeyFrameResult os base extent s.cpu out.cpu := by
  obtain ⟨tested, serialSHA, after, serial, front, suffix, shaEvents, prefixed, prefixLen, rfl, pc, stk, src, dst,
    loaded, rfl, entry, _, observed, hashLive, _, epilogue, suffixLen, rfl,
    stack, returnPC, live, status, fpcr, saved, x18, vectors, fpsr, tls, bytes, frame⟩ :=
    accelerated_key_long_first_return os base s input extent authority caller long
  let front := acceleratedKeyLongPrefix base s.cpu ++ [acceleratedKeyBLTrace os base (s.cpu.sp - 96#64)]
  let serialSHA := relocatedKeyCall os true base tested
  have bl := accelerated_key_bl_local os base tested pc entry.running loaded
  have blAccess := accelerated_key_bl_owned os base s.cpu tested extent stk caller.keyValid bl
  have first : RoutineLocalSteps (programAt (armKey os true) base) s.cpu front serialSHA := by
    simpa only [front, stk] using prefixed.append bl
  have firstAccess : ∀ e ∈ front, CallAccess (acceleratedKeyScope os base s.cpu extent) (observedAccessEvent e) := by
    intro e member
    rcases List.mem_append.mp member with guard | call
    · exact accelerated_key_long_prefix_owned os base s.cpu tested input extent authority caller prefixed e guard
    · obtain rfl := List.mem_singleton.mp call
      exact blAccess
  obtain ⟨actualSHA, firstRun, firstCPU, firstCells⟩ :=
    first.schedule env firstAccess entry.running tick s.cpu rfl (fun _ _ => rfl)
  have geometry := nested_scope os base s.cpu tested input extent authority caller stk src dst
  have directional := Crypto.ARM64.SHA.native_directional_trace entry observed
  have hashAccess (e : Crypto.ARM64.SHA.Event) (member : e ∈ shaEvents) :
      CallAccess (acceleratedKeyScope os base s.cpu extent) e.report :=
    lift_sha_access (Crypto.ARM64.SHA.directional_call_access entry directional member) geometry.1 geometry.2
  have hashInside : Crypto.ARM64.SHA.Footprint (acceleratedKeyScope os base s.cpu extent).protected shaEvents := by
    intro e member
    have own := hashAccess e member
    refine ⟨fun i h => own.1 _ (.inl ⟨i, h, rfl⟩), ?_⟩
    intro a mem i h
    cases kind : a.write
    · exact own.1 _ (.inr ⟨a, mem, kind, i, h, rfl⟩)
    · exact .inr (own.2.1 _ ⟨a, mem, kind, i, h, rfl⟩)
  obtain ⟨actualAfter, hashRun, hashCPU, hashCells⟩ := observed.run_scheduled hashInside
    (acceleratedKeySHAEnvironment env) (tick + front.length) actualSHA firstCPU firstCells
  have lastAccess := accelerated_key_return_owned os base s.cpu after.cpu serial.cpu input extent authority caller epilogue
  obtain ⟨out, lastRun, outCPU, outCells⟩ := epilogue.schedule env lastAccess
    live (tick + front.length + shaEvents.length) actualAfter hashCPU hashCells
  have serialResult : AcceleratedKeyResult s serial input :=
    ⟨stack, returnPC, live, status, fpcr, x18, vectors, fpsr, tls, saved, bytes⟩
  have frontLen : front.length = 15 := by simp only [front, List.length_append, prefixLen]; rfl
  exact ⟨tested, serialSHA, after.cpu, actualSHA, actualAfter, ⟨out, serial.fpcr⟩, shaEvents,
    stk, src, dst, pc, rfl, entry, observed, firstRun, frontLen, firstAccess, hashRun, hashAccess, lastRun, suffixLen, lastAccess,
    serialResult.resume caller outCPU outCells rfl, profile_key_frame_resume frame outCells⟩

/-- The internal key helper's observations retain the linked SHA instruction
labels, alongside the fetched local instruction and data addresses. -/
inductive AcceleratedKeyTrace where
  | short (events : List InstructionObservation)
  | long (front : List InstructionObservation) (sha : List Crypto.ARM64.SHA.Event)
      (suffix : List InstructionObservation)

def AcceleratedKeyTrace.length : AcceleratedKeyTrace → Nat
  | .short events => events.length
  | .long front sha suffix => front.length + sha.length + suffix.length

def AcceleratedKeyExecution (os : System) (base : Addr) (s : Arm64.State) (extent : Nat)
    (env : BorrowEnvironment (acceleratedKeyScope os base s extent) (fun _ => True))
    (tick : Nat) (out : Arm64.State) : AcceleratedKeyTrace → Prop
  | .short events =>
      RoutineScheduledSteps (programAt (armKey os true) base) env tick s events out ∧
      (∀ e ∈ events, CallAccess (acceleratedKeyScope os base s extent) (observedAccessEvent e))
  | .long front sha suffix =>
      ∃ entered returned,
        RoutineScheduledSteps (programAt (armKey os true) base) env tick s front entered ∧
        (∀ e ∈ front, CallAccess (acceleratedKeyScope os base s extent) (observedAccessEvent e)) ∧
        Crypto.ARM64.SHA.runScheduled (relocatedKeyTarget os true base) (acceleratedKeySHAEnvironment env)
          sha.length (tick + front.length) entered = some (returned, sha) ∧
        (∀ e ∈ sha, CallAccess (acceleratedKeyScope os base s extent) e.report) ∧
        RoutineScheduledSteps (programAt (armKey os true) base) env
          (tick + front.length + sha.length) returned suffix out ∧
        (∀ e ∈ suffix, CallAccess (acceleratedKeyScope os base s extent) (observedAccessEvent e))

private theorem long_front_public (os : System) (base : Addr)
    {s t : Arm64.State} {a b : ByteList} (same : AcceleratedKeySamePublic s t a b) :
    acceleratedKeyLongPrefix base s ++ [acceleratedKeyBLTrace os base (s.sp - 96#64)] =
      acceleratedKeyLongPrefix base t ++ [acceleratedKeyBLTrace os base (t.sp - 96#64)] := by
  obtain ⟨sp, _, source, dest, _, _⟩ := same
  simp only [acceleratedKeyLongPrefix, acceleratedKeyClearTrace, sp, source, dest]

private theorem long_suffix_public (base : Addr) {s t : Arm64.State} {a b : ByteList}
    (same : AcceleratedKeySamePublic s t a b) :
    acceleratedKeyReturnTrace base s = acceleratedKeyReturnTrace base t := by
  simp only [acceleratedKeyReturnTrace, same.1, same.2.1]

private theorem nested_public (os : System) (base : Addr) (s t sl sr : Arm64.State)
    (a b : ByteList) (extentA extentB : Nat) (authA authB : Authority)
    (same : AcceleratedKeySamePublic s t a b)
    (stackL : sl.sp = s.sp - 96#64) (stackR : sr.sp = t.sp - 96#64)
    (srcL : sl.readReg64 .x0 = s.readReg64 .x0) (srcR : sr.readReg64 .x0 = t.readReg64 .x0)
    (dstL : sl.readReg64 .x1 = s.readReg64 .x1) (dstR : sr.readReg64 .x1 = t.readReg64 .x1)
    (pcL : sl.pc = base + 0x74#64) (pcR : sr.pc = base + 0x74#64)
    (entryL : Crypto.ARM64.SHA.CallerEntry (relocatedKeyTarget os true base)
      (relocatedKeyCall os true base sl) a extentA authA)
    (entryR : Crypto.ARM64.SHA.CallerEntry (relocatedKeyTarget os true base)
      (relocatedKeyCall os true base sr) b extentB authB) :
    Crypto.ARM64.SHA.PublicInputs (relocatedKeyCall os true base sl) (relocatedKeyCall os true base sr) := by
  obtain ⟨sp, _, src, dst, offset, _⟩ := same
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change sl.sp = sr.sp
    rw [stackL, stackR, sp]
  · simpa (config := {decide := true}) [relocatedKeyCall, Arm64.Reg.lr, Arm64.Reg.x0, reg_write_gpr, srcL, srcR] using src
  · simpa (config := {decide := true}) [relocatedKeyCall, Arm64.Reg.lr, Arm64.Reg.x1, reg_write_gpr, dstL, dstR] using dst
  · exact entryL.encoded.offset.trans ((congrArg (BitVec.ofNat 64) offset).trans entryR.encoded.offset.symm)
  · simp [relocatedKeyCall, Arm64.Reg.lr, pcL, pcR]

theorem accelerated_key_paired_first_return (os : System) (base : Addr)
    (s t : Crypto.ARM64.CallFrame.State) (a b : ByteList) (extentA extentB : Nat)
    (authA authB : Authority)
    (callerA : AcceleratedKeyCaller os base s.cpu a extentA authA)
    (callerB : AcceleratedKeyCaller os base t.cpu b extentB authB)
    (same : AcceleratedKeySamePublic s.cpu t.cpu a b)
    (envA : BorrowEnvironment (acceleratedKeyScope os base s.cpu extentA) (fun _ => True))
    (envB : BorrowEnvironment (acceleratedKeyScope os base t.cpu extentB) (fun _ => True))
    (tickA tickB : Nat) :
    ∃ outA outB : Crypto.ARM64.CallFrame.State, ∃ trace,
      AcceleratedKeyExecution os base s.cpu extentA envA tickA outA.cpu trace ∧
      AcceleratedKeyExecution os base t.cpu extentB envB tickB outB.cpu trace ∧
      AcceleratedKeyResult s outA a ∧ AcceleratedKeyResult t outB b ∧
      AcceleratedKeyFrameResult os base extentA s.cpu outA.cpu ∧
      AcceleratedKeyFrameResult os base extentB t.cpu outB.cpu := by
  by_cases short : a.bytes.size ≤ 64
  · obtain ⟨outA, outB, events, left, leftOwned, right, rightOwned, _, resultA, resultB, frameA, frameB⟩ :=
      accelerated_key_short_scheduled_pair os base s t a b extentA extentB authA authB
        callerA callerB same short envA envB tickA tickB
    exact ⟨outA, outB, .short events, ⟨left, leftOwned⟩, ⟨right, rightOwned⟩, resultA, resultB, frameA, frameB⟩
  · have count := same.2.2.2.2.2
    have longA := Nat.lt_of_not_ge short
    have longB : 64 < b.bytes.size := count ▸ longA
    obtain ⟨testedA, shaA, afterA, enteredA, returnedA, outA, traceA, stkA, srcA, dstA, pcA, rfl,
      entryA, serialA, frontA, lenA, foreA, hashA, accessedA, suffixA, _, aftA, resultA, frameA⟩ :=
      accelerated_key_long_scheduled os base s a extentA authA callerA longA envA tickA
    obtain ⟨testedB, shaB, afterB, enteredB, returnedB, outB, traceB, stkB, srcB, dstB, pcB, rfl,
      entryB, serialB, frontB, lenB, foreB, hashB, accessedB, suffixB, _, aftB, resultB, frameB⟩ :=
      accelerated_key_long_scheduled os base t b extentB authB callerB longB envB tickB
    have publicSHA := nested_public os base s.cpu t.cpu testedA testedB a b extentA extentB authA authB
      same stkA stkB srcA srcB dstA dstB pcA pcB entryA entryB
    obtain ⟨_, _, ⟨common, left, right⟩, _, _⟩ := Crypto.ARM64.SHA.native_paired entryA.native entryB.native publicSHA count
    have sameHash := (serialA.first_return_unique left).2.trans (serialB.first_return_unique right).2.symm
    subst traceB
    have sameFront := long_front_public os base same
    have sameSuffix := long_suffix_public base same
    let events := AcceleratedKeyTrace.long
      (acceleratedKeyLongPrefix base s.cpu ++ [acceleratedKeyBLTrace os base (s.cpu.sp - 96#64)])
      traceA (acceleratedKeyReturnTrace base s.cpu)
    refine ⟨outA, outB, events, ?_, ?_, resultA, resultB, frameA, frameB⟩
    · exact ⟨enteredA, returnedA, frontA, foreA, hashA, accessedA, suffixA, aftA⟩
    · unfold AcceleratedKeyExecution events
      rw [sameFront, sameSuffix]
      exact ⟨enteredB, returnedB, frontB, foreB, hashB, accessedB, suffixB, aftB⟩

theorem accelerated_key_public_instruction_count (os : System) (base : Addr)
    (s : Crypto.ARM64.CallFrame.State) (a : ByteList) (extentA : Nat) (authA : Authority)
    (callerA : AcceleratedKeyCaller os base s.cpu a extentA authA) :
    ∃ steps : Nat,
      ∀ (t : Crypto.ARM64.CallFrame.State) (b : ByteList) (extentB : Nat) (authB : Authority)
        (callerB : AcceleratedKeyCaller os base t.cpu b extentB authB)
        (_ : AcceleratedKeySamePublic s.cpu t.cpu a b)
        (envB : BorrowEnvironment (acceleratedKeyScope os base t.cpu extentB) (fun _ => True)) (tickB : Nat),
        ∃ out : Crypto.ARM64.CallFrame.State, ∃ trace,
          AcceleratedKeyExecution os base t.cpu extentB envB tickB out.cpu trace ∧ trace.length = steps := by
  by_cases short : a.bytes.size ≤ 64
  · refine ⟨28 + 6 * (a.bytes.size / 8) + 5 * (a.bytes.size % 8), ?_⟩
    intro t b extentB authB callerB same envB tickB
    have count := same.2.2.2.2.2
    have shortB : b.bytes.size ≤ 64 := count ▸ short
    obtain ⟨out, events, run, _, owned, len, _, _⟩ := accelerated_key_short_scheduled os base t b extentB authB callerB shortB envB tickB
    exact ⟨out, .short events, ⟨run, owned⟩, by change events.length = _; rw [len, ← count]⟩
  · have longA := Nat.lt_of_not_ge short
    obtain ⟨testedA, shaA, afterA, _, _, _, traceA, _, _, _, pcA, stkA, srcA, dstA, _, rfl, entryA, _, serialA, _⟩ :=
      accelerated_key_long_first_return os base s a extentA authA callerA longA
    refine ⟨15 + traceA.length + 7, ?_⟩
    intro t b extentB authB callerB same envB tickB
    have count := same.2.2.2.2.2
    have longB : 64 < b.bytes.size := count ▸ longA
    obtain ⟨testedB, shaB, afterB, enteredB, returnedB, outB, traceB, stkB, srcB, dstB, pcB, rfl,
      entryB, serialB, frontB, lenB, foreB, hashB, accessB, suffixB, suffixLenB, aftB, _, _⟩ :=
      accelerated_key_long_scheduled os base t b extentB authB callerB longB envB tickB
    have publicSHA := nested_public os base s.cpu t.cpu testedA testedB a b extentA extentB authA authB
      same stkA stkB srcA srcB dstA dstB pcA pcB entryA entryB
    obtain ⟨_, _, ⟨common, left, right⟩, _, _⟩ := Crypto.ARM64.SHA.native_paired entryA.native entryB.native publicSHA count
    have sameSHA := (serialA.first_return_unique left).2.trans (serialB.first_return_unique right).2.symm
    refine ⟨outB, .long _ traceB _, ⟨enteredB, returnedB, frontB, foreB, hashB, accessB, suffixB, aftB⟩, ?_⟩
    simp only [AcceleratedKeyTrace.length, lenB, suffixLenB, sameSHA]

end Crypto.HMACSHA256.ARM64
