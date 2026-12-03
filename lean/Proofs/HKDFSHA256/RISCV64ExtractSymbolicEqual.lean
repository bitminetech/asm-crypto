import Proofs.HKDFSHA256.RISCV64ExtractCall
import Proofs.HMACSHA256.RISCV64SymbolicEqual

namespace Crypto.HKDFSHA256.RISCV64

open Crypto.RISCV64 Crypto.Reference Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset memoryBytes32 perm_write8)
open Crypto.HMACSHA256 (BorrowedNative regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.RISCV64 (NativeEnvironment LinkedTimingProfile ScheduledExecution CostedScheduledExecution
  EntryPublic EntryTrace entry_same_trace entryStepBound routineAddress linkedCode runOpsEvents
  allPerm_eq_of_perm shaAddress entryWorkspace entryKeyInput entryMessageInput entryScratch entryMac scheduled_equal_timing instructionUnits)

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

def extractBorrow (base : Addr) (s : CPU) (saltExtent ikmExtent capacity : Nat) : BorrowScope where
  shared p := linkedCode base p ∨ (extractCodeRegion base).Contains p ∨
    (entryKeyInput (extractCallee base s) saltExtent).Contains p ∨
    (entryMessageInput (extractCallee base s) ikmExtent).Contains p
  exclusive p := (extractFrame s).Contains p ∨ (entryWorkspace (extractCallee base s)).Contains p ∨
    (entryScratch (extractCallee base s) capacity).Contains p ∨ (entryMac (extractCallee base s)).Contains p

structure ExtractInvocation (base : Addr) where
  state : CPU
  salt : ByteList
  ikm : ByteList
  saltExtent : Nat
  ikmExtent : Nat
  capacity : Nat
  caller : ExtractCall base state salt ikm saltExtent ikmExtent capacity

def ExtractInvocation.scope {base : Addr} (c : ExtractInvocation base) : BorrowScope :=
  extractBorrow base c.state c.saltExtent c.ikmExtent c.capacity

def extractEntryEvents (pc sp : Addr) : List (List Access) :=
  [[.fetch pc 2], [.fetch (pc + 2#64) 2, .write (sp - 16#64) .double], [.fetch (pc + 4#64) 4]]

def extractReturnEvents (pc sp : Addr) : List (List Access) :=
  [[.fetch pc 2, .read sp .double], [.fetch (pc + 2#64) 2], [.fetch (pc + 4#64) 2]]

private theorem entry_events (s : CPU) :
    runOpsEvents extractEntryCode s = extractEntryEvents s.pc (s.reg 2#5) := by
  simp (config := {decide := true}) [extractEntryCode, extractEntryEvents, runOpsEvents,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.width, Crypto.RISCV64.Op.accesses,
    Instruction.step, reg_put, BitVec.add_assoc, BitVec.sub_eq_add_neg]

private theorem return_events (s : CPU) :
    runOpsEvents extractReturnCode s = extractReturnEvents s.pc (s.reg 2#5) := by
  simp (config := {decide := true}) [extractReturnCode, extractReturnEvents, runOpsEvents,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.width, Crypto.RISCV64.Op.accesses,
    Instruction.step, Width.load, BitVec.add_assoc]

def ExtractInvocation.events {base : Addr} (c : ExtractInvocation base) (inner : List (List Access)) :
    List (List Access) :=
  extractEntryEvents (routineAddress base extract) (c.state.reg 2#5) ++ inner ++
    extractReturnEvents (routineAddress base extract + 8#64) (extractStack c.state)

theorem extract_execution_concurrent {base : Addr} (c : ExtractInvocation base)
    (env : NativeEnvironment c.scope c.state) :
    ∃ out inner, ScheduledExecution base env.schedule 0 c.state (c.events inner) out ∧
      (c.events inner).length ≤ entryStepBound c.salt.bytes.size c.ikm.bytes.size c.capacity + 6 ∧
      ExtractResult base c.state out c.salt c.ikm c.capacity c.scope.protected ∧
      (∀ e ∈ c.events inner, ∀ a ∈ e, CallAccess c.scope (memoryEvent a)) ∧
      EntryTrace base (extractCallee base c.state) c.salt c.ikm c.capacity inner := by
  let s := c.state
  let entering := extractCallee base s
  obtain ⟨serial, middle, inner, ran, result, trace, stack, link, bound⟩ := extract_serial c.caller
  change Crypto.HMACSHA256.RISCV64.ProgramExecution base s
    (runOpsEvents extractEntryCode s ++ inner ++ runOpsEvents extractReturnCode middle) serial at ran
  rw [entry_events, return_events, c.caller.pc, stack, link] at ran
  have perm (p : Addr) : entering.mem.perm p = s.mem.perm p := by
    change (s.mem.write64 (extractStack s) (s.reg 1#5)).perm p = _
    simp only [Arm64.Memory.write64, perm_write8]
  have executable : s.mem.canExec (shaAddress base) codeEnd = true :=
    (allPerm_eq_of_perm perm _ _ _).symm.trans c.caller.callee.shaCode.executable
  obtain ⟨out, schedule, same⟩ := ran.scheduled_borrowed c.scope env.permissions executable env.schedule 0
  have reg (r : Reg) : out.reg r = serial.reg r := by simp only [CPU.reg, ← same.registers]
  refine ⟨out, inner, schedule, ?_, ⟨(reg _).trans result.status, (reg _).trans result.sp,
    same.pc.symm.trans result.link, fun i => (reg _).trans (result.saved i), ?_, ?_, ?_, ?_⟩,
    ran.borrowed_accesses c.scope env.permissions, trace⟩
  · simp [ExtractInvocation.events, extractEntryEvents, extractReturnEvents]
    omega
  · intro short p owned offFrame offNested
    exact (same.memory p owned).symm.trans (result.smallFrame short p trivial offFrame offNested)
  · intro enough
    rw [← result.mac enough]
    apply Vector.ext
    intro i hi
    simp only [memoryBytes32, Vector.getElem_ofFn]
    apply read8_same
    have owned := caller_region_contains_offset (entryMac entering) c.caller.callee.resources.macValid i hi
    rw [show (entryMac entering).base = s.reg 13#5 from extractCallee_reg base s 13#5
      (by decide) (by decide) (by decide)] at owned
    exact (same.memory _ (.inr (.inr (.inr (.inr owned))))).symm
  · intro enough
    have fits : 8 + (c.capacity - 8) ≤ c.capacity := by have := c.caller.callee.capacityMin; omega
    have g : entryScratch entering c.capacity = entryScratch s c.capacity := by
      unfold entryScratch
      rw [show entering.reg 12#5 = s.reg 12#5 from extractCallee_reg base s 12#5
        (by decide) (by decide) (by decide)]
    have scratchValid : (entryScratch s c.capacity).Valid := g ▸ c.caller.callee.resources.scratchValid
    apply (result.scratch enough).preserved (hmacInner_layout _ _ _ enough) (extent := c.capacity - 8)
      (by rfl) (regionSlice_valid _ _ _ scratchValid fits)
    intro p inside
    have member := regionSlice_inside (entryScratch s c.capacity) 8 (c.capacity - 8) scratchValid fits p inside
    exact (same.memory p (.inr (.inr (.inr (.inl (g.symm ▸ member)))))).symm
  · intro enough p owned offFrame offStack offScratch offMac
    exact (same.memory p owned).symm.trans (result.frame enough p trivial offFrame offStack offScratch offMac)

private theorem callee_public (base : Addr) {s t : CPU} {saltA saltB ikmA ikmB : ByteList}
    (same : EntryPublic s t saltA saltB ikmA ikmB) :
    EntryPublic (extractCallee base s) (extractCallee base t) saltA saltB ikmA ikmB := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_,
    same.keyOffset, same.keyCount, same.messageOffset, same.messageCount⟩
  · simp only [extractCallee_sp, extractStack, same.sp]
  · simp only [extractCallee_link]
  · simpa only [extractCallee_reg base _ 10#5 (by decide) (by decide) (by decide)] using same.key
  · simpa only [extractCallee_reg base _ 11#5 (by decide) (by decide) (by decide)] using same.message
  · simpa only [extractCallee_reg base _ 12#5 (by decide) (by decide) (by decide)] using same.scratch
  · simpa only [extractCallee_reg base _ 13#5 (by decide) (by decide) (by decide)] using same.mac

def extractSpecification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := ExtractInvocation
  Environment := fun c => NativeEnvironment c.scope c.state
  Profile := LinkedTimingProfile
  scope := ExtractInvocation.scope
  accesses event := event.map memoryEvent
  environmentAccess env := env.effect
  permittedEnvironment env := env.allowed
  result := fun {base} c out => ExtractResult base c.state out c.salt c.ikm c.capacity c.scope.protected
  stepBound c := entryStepBound c.salt.bytes.size c.ikm.bytes.size c.capacity + 6
  scheduled := fun {base} c env events out => ScheduledExecution base env.schedule 0 c.state events out
  costed c env profile events out cost := CostedScheduledExecution profile env.schedule 0 c.state events out cost
  samePublic a b := a.capacity = b.capacity ∧ EntryPublic a.state b.state a.salt b.salt a.ikm b.ikm

theorem extract_timing_owned {base : Addr} (a b : ExtractInvocation base)
    (envA : extractSpecification.Environment a) (envB : extractSpecification.Environment b)
    (same : extractSpecification.samePublic a b) (profile : extractSpecification.Profile base) :
    ∃ (outA outB : CPU) (events : List (List Access)) (cost : Nat),
      extractSpecification.costed a envA profile events outA cost ∧
      extractSpecification.costed b envB profile events outB cost ∧
      (∀ e ∈ events, ∀ access ∈ e, CallAccess a.scope (memoryEvent access)) ∧
      (∀ e ∈ events, ∀ access ∈ e, CallAccess b.scope (memoryEvent access)) := by
  obtain ⟨outA, traceA, ranA, _, resultA, ownedA, innerA⟩ := extract_execution_concurrent a envA
  obtain ⟨outB, traceB, ranB, _, resultB, ownedB, innerB⟩ := extract_execution_concurrent b envB
  have publicInfo : EntryPublic a.state b.state a.salt b.salt a.ikm b.ikm := same.2
  have cap : a.capacity = b.capacity := same.1
  have b' : EntryTrace base (extractCallee base b.state) b.salt b.ikm a.capacity traceB := cap.symm ▸ innerB
  have inner := entry_same_trace innerA b' (callee_public base publicInfo)
  have events : a.events traceA = b.events traceB := by
    simp only [ExtractInvocation.events, extractStack, publicInfo.sp, inner]
  have matched : ScheduledExecution base envB.schedule 0 b.state (a.events traceA) outB := events.symm ▸ ranB
  obtain ⟨cost, left, right⟩ := scheduled_equal_timing ranA matched
    (resultA.link.trans (publicInfo.link.trans resultB.link.symm)) profile
  exact ⟨outA, outB, a.events traceA, cost, left, right, ownedA, events.symm ▸ ownedB⟩

namespace hkdf_extract

def symbolicRequirements : Stateless.Requirements := extractSpecification.requirements

theorem legacyEqual : Stateless.Equal symbolicRequirements := by
  refine extractSpecification.equal ?_ ?_ instructionUnits ?_
  · intro base c env
    obtain ⟨out, inner, ran, bound, result, access, _⟩ := extract_execution_concurrent c env
    refine ⟨out, c.events inner, ran, bound, result, ?_⟩
    intro event seen report member
    obtain ⟨operand, observed, rfl⟩ := List.mem_map.mp member
    exact access event seen operand observed
  · intro base a b envA envB same profile
    obtain ⟨outA, outB, events, cost, left, right, _, _⟩ := extract_timing_owned a b envA envB same profile
    exact ⟨outA, outB, events, cost, left, right⟩
  · intro base c env profile events out cost ran
    exact CostedScheduledExecution.erase ran

end hkdf_extract
end Crypto.HKDFSHA256.RISCV64
