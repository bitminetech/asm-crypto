import Proofs.HKDFSHA256.X86ExtractCall
import Proofs.HMACSHA256.X86Equal

namespace Crypto.HKDFSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset memoryBytes32)
open Crypto.HMACSHA256 (BorrowedNative regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.X86_64 (EntryPublic ScopedAuthority LinkedSchedule CostedLinkedSchedule LinkedTimingProfile instructionUnits
  entryStepBound entry_native_step_bound entry_native_events_equal entryNativeEvents
  entryWorkspace entryInputKey entryMessage entryScratch entryMac linkedCode routineAddress
  staticEvents rangeEvents localAccesses releaseFrame release_step)

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

def extractBorrow (base : Val) (s : Cpu) (saltExtent ikmExtent capacity : Nat) : BorrowScope where
  shared p := linkedCode base p ∨ (extractCodeRegion base).Contains p ∨ (extractReturnSlot s).Contains p ∨
    (entryInputKey (extractCallee base s) saltExtent).Contains p ∨
    (entryMessage (extractCallee base s) ikmExtent).Contains p
  exclusive p := (extractFrame s).Contains p ∨ (entryWorkspace (extractCallee base s)).Contains p ∨
    (entryScratch (extractCallee base s) capacity).Contains p ∨ (entryMac (extractCallee base s)).Contains p

structure ExtractInvocation (base : Val) where
  state : Cpu
  salt : ByteList
  ikm : ByteList
  saltExtent : Nat
  ikmExtent : Nat
  capacity : Nat
  authority : Authority
  caller : ExtractCall base state salt ikm saltExtent ikmExtent capacity authority
  rights : ScopedAuthority (extractBorrow base state saltExtent ikmExtent capacity) authority

def ExtractInvocation.scope {base : Val} (c : ExtractInvocation base) : BorrowScope :=
  extractBorrow base c.state c.saltExtent c.ikmExtent c.capacity

def extractEntryEvents (pc sp : Val) : List Event :=
  staticEvents pc extractEntryCode [[], [⟨true, sp - 16#64, 8⟩]]

def extractReturnEvents (pc sp : Val) : List Event :=
  staticEvents pc extractReturnCode [[], [⟨false, sp + 8#64, 8⟩]]

private theorem entry_events (s : Cpu) (live : s.ms = none) :
    rangeEvents extractEntryCode s = extractEntryEvents s.rip (s.regs.get .rsp) := by
  have address : (enterStack s).regs.get .rsp - 8#64 = s.regs.get .rsp - 16#64 := by
    rw [enterStack_rsp s live, BitVec.sub_sub]
    rfl
  change [(s.rip, extractEntryCode[0]!, []),
    ((enterStack s).rip, extractEntryCode[1]!, ([⟨true, (enterStack s).regs.get .rsp - 8#64, 8⟩] : List DataAccess))] = _
  rw [address, enterStack_PC s live]
  rfl

private theorem return_events (s : Cpu) (live : s.ms = none) :
    rangeEvents extractReturnCode s = extractReturnEvents s.rip (s.regs.get .rsp) := by
  let middle := step ⟨.bin .add .q (.reg .rsp) (.imm 8#64), 4⟩ s
  change [(s.rip, extractReturnCode[0]!, []),
    (middle.rip, extractReturnCode[1]!, ([⟨false, middle.regs.get .rsp, 8⟩] : List DataAccess))] = _
  dsimp only [middle]
  rw [release_step _ _ _ live]
  simp [extractReturnEvents, staticEvents, extractReturnCode, releaseFrame, Regs.get_set_same,
    Crypto.HMACSHA256.X86_64.rangeAddresses]

def ExtractInvocation.events {base : Val} (c : ExtractInvocation base) : List Event :=
  extractEntryEvents (routineAddress base extract) (c.state.regs.get .rsp) ++
    entryNativeEvents base (extractCallee base c.state) c.salt c.ikm c.capacity ++
      extractReturnEvents (routineAddress base extract + 9#64) (c.state.regs.get .rsp - 8#64)

theorem extract_execution_concurrent {base : Val} (c : ExtractInvocation base) (env : Environment c.scope) :
    ∃ out, LinkedSchedule base c.authority env 0 c.state c.events out ∧
      ExtractResult base c.state out c.salt c.ikm c.capacity c.scope.protected ∧
      platformState out = platformState c.state ∧
      (∀ e ∈ c.events, CallAccess c.scope (ReportedAccess e.1 e.2.1 e.2.2)) := by
  let s := c.state
  let entering := extractCallee base s
  obtain ⟨serial, middle, ran, result, stack, resume, live⟩ := extract_serial c.caller
  unfold extractEvents at ran
  rw [entry_events s c.caller.live, return_events middle live, c.caller.pc, stack, resume] at ran
  have access := ran.borrowed_accesses c.rights
  obtain ⟨mem, schedule, same⟩ := ran.schedule env access 0 s.mem (KeepsBorrowed.refl c.scope _)
  refine ⟨{serial with mem := mem}, schedule, ⟨result.status, result.live, result.stack, result.link, result.saved,
    ?_, ?_, ?_, ?_⟩, ran.platform, access⟩
  · intro short p held offFrame offSave
    exact (same p held).trans (result.failure short p trivial offFrame offSave)
  · intro enough
    rw [← result.mac enough]
    apply Vector.ext
    intro i hi
    have belongs := caller_region_contains_offset (entryMac entering) c.caller.callee.resources.macValid i hi
    rw [show (entryMac entering).base = s.regs.get .rcx from
      extractCallee_reg base s .rcx (by decide) c.caller.live] at belongs
    simp only [memoryBytes32, Vector.getElem_ofFn, byteView_read]
    exact same _ (.inr (.inr (.inr (.inr belongs))))
  · intro enough
    have fits : 8 + (c.capacity - 8) ≤ c.capacity := by have := c.caller.callee.minCap; omega
    have scratch : entryScratch entering c.capacity = entryScratch s c.capacity := by
      unfold entryScratch
      rw [show entering.regs.get .rdx = s.regs.get .rdx from extractCallee_reg base s .rdx (by decide) c.caller.live]
    have valid : (entryScratch s c.capacity).Valid := scratch ▸ c.caller.callee.resources.scratchValid
    apply (result.scratch enough).preserved (hmacInner_layout _ _ _ enough) (extent := c.capacity - 8)
      (by rfl) (regionSlice_valid _ _ _ valid fits)
    intro p inside
    have belongs := regionSlice_inside _ _ _ valid fits p inside
    exact congrArg (fun byte => some (none, byte))
      (same p (.inr (.inr (.inr (.inl (scratch.symm ▸ belongs))))))
  · intro p held offFrame offStack offScratch offMac
    exact (same p held).trans (result.frame p trivial offFrame offStack offScratch offMac)

private theorem callee_public (base : Val) {s t : Cpu} {saltA saltB ikmA ikmB : ByteList}
    (l : s.ms = none) (r : t.ms = none) (same : EntryPublic s t saltA saltB ikmA ikmB) :
    EntryPublic (extractCallee base s) (extractCallee base t) saltA saltB ikmA ikmB := by
  refine ⟨?_, ?_, ?_, ?_, ?_, same.keyOffset, same.keyCount, same.messageOffset, same.messageCount⟩
  · rw [extractCallee_stack base s l, extractCallee_stack base t r, same.stack]
  · rw [extractCallee_reg base s .rdi (by decide) l, extractCallee_reg base t .rdi (by decide) r, same.key]
  · rw [extractCallee_reg base s .rsi (by decide) l, extractCallee_reg base t .rsi (by decide) r, same.message]
  · rw [extractCallee_reg base s .rdx (by decide) l, extractCallee_reg base t .rdx (by decide) r, same.scratch]
  · rw [extractCallee_reg base s .rcx (by decide) l, extractCallee_reg base t .rcx (by decide) r, same.output]

def extractSpecification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := ExtractInvocation
  Environment := fun c => Environment c.scope
  Profile := LinkedTimingProfile
  scope := ExtractInvocation.scope
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := fun {base} c out => ExtractResult base c.state out c.salt c.ikm c.capacity c.scope.protected ∧
    platformState out = platformState c.state
  stepBound c := entryStepBound c.salt.bytes.size c.ikm.bytes.size + 4
  scheduled := fun {base} c env events out => LinkedSchedule base c.authority env 0 c.state events out
  costed c env profile events out cost := CostedLinkedSchedule profile c.authority env 0 c.state events out cost
  samePublic a b := a.capacity = b.capacity ∧ EntryPublic a.state b.state a.salt b.salt a.ikm b.ikm ∧
    a.state.mem.readSize .q (a.state.regs.get .rsp) = b.state.mem.readSize .q (b.state.regs.get .rsp)

namespace hkdf_extract

def requirements : Stateless.Requirements := extractSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine extractSpecification.equal ?_ ?_ instructionUnits ?_
  · intro base c env
    obtain ⟨out, ran, result, platform, access⟩ := extract_execution_concurrent c env
    refine ⟨out, c.events, ran, ?_, ⟨result, platform⟩, ?_⟩
    · have bound := entry_native_step_bound base (extractCallee base c.state) c.salt c.ikm c.capacity
      simp [ExtractInvocation.events, extractEntryEvents, extractReturnEvents, extractSpecification, staticEvents,
        extractEntryCode, extractReturnCode, Crypto.HMACSHA256.X86_64.rangeAddresses]
      omega
    · intro e member a seen
      obtain rfl : a = ReportedAccess e.1 e.2.1 e.2.2 := List.mem_singleton.mp seen
      exact access e member
  · intro base a b envA envB same profile
    obtain ⟨outA, ranA, resultA, _, _⟩ := extract_execution_concurrent a envA
    obtain ⟨outB, ranB, resultB, _, _⟩ := extract_execution_concurrent b envB
    have publicInfo : EntryPublic a.state b.state a.salt b.salt a.ikm b.ikm := same.2.1
    have cap : a.capacity = b.capacity := same.1
    have link := resultA.link.trans (same.2.2.trans resultB.link.symm)
    have trace := entry_native_events_equal (base := base) (capacity := b.capacity) (callee_public base a.caller.live b.caller.live publicInfo)
    have events : a.events = b.events := by simp only [ExtractInvocation.events, cap, publicInfo.stack, trace]
    have matched : LinkedSchedule base b.authority envB 0 b.state a.events outB := events.symm ▸ ranB
    refine ⟨outA, outB, a.events, _, ranA.costed profile, ?_⟩
    rw [link]
    exact matched.costed profile
  · intro base c env profile events out cost ran
    exact CostedLinkedSchedule.erase ran

end hkdf_extract
end Crypto.HKDFSHA256.X86_64
