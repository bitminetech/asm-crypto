import Proofs.HKDFSHA256.ARM64ExtractCall
import Proofs.HMACSHA256.ARM64Equal

namespace Crypto.HKDFSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (Addr NativeEnvironment ScheduledExecution CostedScheduledExecution
  EntryPublic entryWorkspace entryKeyInput entryMessage entryScratch entryMac linkedCode
  entryStepBound entry_trace_step_bound LinkedTimingProfile instructionUnits routineAddress)

def extractBorrow (base : Addr) (s : Arm64.State) (saltExtent ikmExtent capacity : Nat) : BorrowScope where
  shared p := linkedCode base p ∨ (extractCodeRegion base).Contains p ∨
    (entryKeyInput (extractCallee base s) saltExtent).Contains p ∨
    (entryMessage (extractCallee base s) ikmExtent).Contains p
  exclusive p := (extractFrame s).Contains p ∨ (entryWorkspace (extractCallee base s)).Contains p ∨
    (entryScratch (extractCallee base s) capacity).Contains p ∨ (entryMac (extractCallee base s)).Contains p

structure ExtractInvocation (base : Addr) where
  state : Arm64.State
  salt : ByteList
  ikm : ByteList
  saltExtent : Nat
  ikmExtent : Nat
  capacity : Nat
  caller : ExtractCall base state salt ikm saltExtent ikmExtent capacity

def ExtractInvocation.scope {base : Addr} (c : ExtractInvocation base) : BorrowScope :=
  extractBorrow base c.state c.saltExtent c.ikmExtent c.capacity

def ExtractInvocation.events {base : Addr} (c : ExtractInvocation base)
    (inner : List InstructionObservation) : List InstructionObservation :=
  extractEntryEvents base c.state.sp ++
    (inner ++ extractReturnEvents (routineAddress base extract + 12#64) (extractStack c.state)
      (c.state.readReg64 .lr))

theorem extract_execution_concurrent {base : Addr} (c : ExtractInvocation base)
    (env : NativeEnvironment c.scope c.state) :
    ∃ out inner,
      ScheduledExecution base env.schedule 0 c.state (c.events inner) out ∧
      ExtractResult base c.state out c.salt c.ikm c.capacity c.scope.protected ∧
      (∀ e ∈ c.events inner, CallAccess c.scope (observedAccessEvent e)) ∧
      Crypto.HMACSHA256.ARM64.EntryTrace base (extractCallee base c.state) c.salt c.ikm c.capacity inner := by
  let s := c.state
  let scope := c.scope
  let entering := extractCallee base s
  obtain ⟨serial, middle, inner, ran, value, trace, stack, link, returnWord, _, aligned, rd0, rd8⟩ :=
    extract_serial c.caller
  have alignment : (extractStack s).toNat % 16 = 0 :=
    Crypto.HMACSHA256.stackRegion_aligned s.sp 16 c.caller.stackAligned (by decide)
      (Nat.le_trans (by decide : 16 ≤ 816) c.caller.stackAvailable)
  have first := extract_entry_events base s c.caller.pc
    (by
      change ((c.state.sp &&& 15#64) == 0#64) = true
      rw [Crypto.HMACSHA256.ARM64.stack_mask _ c.caller.stackAligned]
      rfl)
    (Crypto.HMACSHA256.ARM64.stack_mask _ alignment) c.caller.writeFirst c.caller.writeSecond
  have last := extract_return_events middle aligned rd0 rd8
  change Crypto.HMACSHA256.ARM64.NativeExecution base s
    (Crypto.HMACSHA256.ARM64.decodedEvents extractEntryCode s ++
      (inner ++ Crypto.HMACSHA256.ARM64.decodedEvents extractReturnCode middle)) serial at ran
  rw [first, last, returnWord, stack, link] at ran
  obtain ⟨out, scheduled, projected, cells⟩ := ran.scheduled env.schedule env.permissions 0 s
    rfl (fun _ _ => rfl)
  have reg (r : Arm64.Reg) : out.readReg64 r = serial.readReg64 r :=
    (congrArg (fun t : Arm64.State => t.readReg64 r) projected).symm
  refine ⟨out, inner, scheduled, ⟨(reg _).trans value.status,
    (congrArg Arm64.State.sp projected).symm.trans value.sp,
    (congrArg Arm64.State.pc projected).symm.trans value.link,
    (congrArg Arm64.State.status projected).symm.trans value.live,
    fun i => (reg _).trans (value.saved i), ?_, ?_, ?_, ?_⟩, ran.borrowed_accesses env.permissions, trace⟩
  · intro small p held offFrame offSpill
    exact (cells p held).symm.trans (value.smallFrame small p trivial offFrame offSpill)
  · intro enough
    rw [← value.mac enough]
    apply Vector.ext
    intro i hi
    have belongs : (entryMac entering).Contains (s.readReg64 .x3 + BitVec.ofNat 64 i) := by
      have point := caller_region_contains_offset _ c.caller.callee.resources.macValid i hi
      simpa [entryMac, entering, extractCallee, Arm64.Reg.x3] using point
    simp only [memoryBytes32, Vector.getElem_ofFn, Arm64.Memory.read8]
    rw [cells _ (.inr (.inr (.inr (.inr belongs))))]
  · intro enough
    have fits : 8 + (c.capacity - 8) ≤ c.capacity := by
      have := c.caller.callee.capacityMinimum
      omega
    have capValid : (entryScratch s c.capacity).Valid := by
      simpa [entryScratch, extractCallee, Arm64.Reg.x2] using c.caller.callee.resources.scratchValid
    apply (value.scratch enough).preserved (hmacInner_layout _ _ _ enough) (extent := c.capacity - 8)
      (by rfl) (regionSlice_valid _ _ _ capValid fits)
    intro p hit
    have belongs : (entryScratch entering c.capacity).Contains p := by
      have point := regionSlice_inside (entryScratch s c.capacity) 8 (c.capacity - 8) capValid fits p hit
      simpa [entryScratch, entering, extractCallee, Arm64.Reg.x2] using point
    exact (cells _ (.inr (.inr (.inr (.inl belongs))))).symm
  · intro p held offFrame offStack offScratch offMac
    exact (cells p held).symm.trans (value.frame p trivial offFrame offStack offScratch offMac)

def extractSpecification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := ExtractInvocation
  Environment := fun c => NativeEnvironment c.scope c.state
  Profile := fun _ => LinkedTimingProfile
  scope := ExtractInvocation.scope
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.schedule.event
  permittedEnvironment env tick state := env.schedule.accesses tick state trivial
  result := fun {base} c out => ExtractResult base c.state out c.salt c.ikm c.capacity c.scope.protected
  stepBound c := entryStepBound c.salt.bytes.size c.ikm.bytes.size + 5
  scheduled := fun {base} c env events out => ScheduledExecution base env.schedule 0 c.state events out
  costed := fun {base} c env profile events out cost => CostedScheduledExecution base profile env.schedule 0 c.state events out cost
  samePublic a b := a.capacity = b.capacity ∧ EntryPublic a.state b.state a.salt b.salt a.ikm b.ikm

private theorem callee_public (base : Addr) {s t : Arm64.State} {a b c d : ByteList}
    (same : EntryPublic s t a b c d) : EntryPublic (extractCallee base s) (extractCallee base t) a b c d := by
  refine ⟨rfl, congrArg (· - 16#64) same.sp, rfl, ?_, ?_, ?_, ?_,
    same.keyOffset, same.keyCount, same.messageOffset, same.messageCount⟩
  · simpa [extractCallee, Arm64.Reg.x0] using same.key
  · simpa [extractCallee, Arm64.Reg.x1] using same.message
  · simpa [extractCallee, Arm64.Reg.x2] using same.scratch
  · simpa [extractCallee, Arm64.Reg.x3] using same.mac

namespace hkdf_extract

def requirements : Stateless.Requirements := extractSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine extractSpecification.equal ?_ ?_ (fun _ => instructionUnits) ?_
  · intro base c env
    obtain ⟨out, inner, ran, result, accesses, trace⟩ := extract_execution_concurrent c env
    refine ⟨out, c.events inner, ran, ?_, result, ?_⟩
    · have bound := entry_trace_step_bound trace
      simp [ExtractInvocation.events, extractEntryEvents, extractReturnEvents, extractSpecification]
      omega
    · intro e member access seen
      obtain rfl : access = observedAccessEvent e := List.mem_singleton.mp seen
      exact accesses e member
  · intro base a b envA envB same profile
    obtain ⟨outA, traceA, ranA, _, _, innerA⟩ := extract_execution_concurrent a envA
    obtain ⟨outB, traceB, ranB, _, _, innerB⟩ := extract_execution_concurrent b envB
    have publicInfo : EntryPublic a.state b.state a.salt b.salt a.ikm b.ikm := same.2
    have cap : a.capacity = b.capacity := same.1
    have b' : Crypto.HMACSHA256.ARM64.EntryTrace base (extractCallee base b.state)
        b.salt b.ikm a.capacity traceB := cap.symm ▸ innerB
    have inner := innerA.same_trace b' (callee_public base publicInfo)
    have observations : a.events traceA = b.events traceB := by
      simp only [ExtractInvocation.events, extractStack, publicInfo.sp, publicInfo.link, inner]
    have matched : ScheduledExecution base envB.schedule 0 b.state (a.events traceA) outB := observations.symm ▸ ranB
    exact ⟨outA, outB, a.events traceA, _, ranA.costed profile, matched.costed profile⟩
  · intro base c env profile events out cost ran
    exact CostedScheduledExecution.erase ran

end hkdf_extract
end Crypto.HKDFSHA256.ARM64
