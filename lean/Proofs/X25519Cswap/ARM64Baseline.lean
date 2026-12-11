import Proofs.BorrowedState
import Proofs.Ed25519FeMul.ARM64AmbientSchedule
import Proofs.ARM64.ImportedABI
import Proofs.X25519Cswap.ARM64Serial
import Proofs.AES128CTR.ARM64Timing
import Proofs.Poly1305.ARM64MacTraceModel
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.X25519Cswap.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (routineImage)
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells decodedEvents)
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution localInstruction fragment_replay checkStraightLine_permitted)
open Crypto.AES128CTR.ARM64 (TimingProfile instructionUnits PublicRegisters RegisterFrame replay_public
  checkPublicFragment needsFlags)

def scope (base : Addr) (s : Arm64.State) : BorrowScope where
  shared p := (⟨base, 104⟩ : Region).Contains p
  exclusive p := (fieldRegion (s.readReg64 .x0)).Contains p ∨ (fieldRegion (s.readReg64 .x1)).Contains p

structure Invocation (base : Addr) where
  cpu : Arm64.State
  swap : Bool
  pc : cpu.pc = base
  live : cpu.status = .Running
  loaded : (image base).CodeLoaded cpu.mem
  codeValid : (⟨base, 104⟩ : Region).Valid
  stackAligned : cpu.sp.toNat % 16 = 0
  leftAligned : (cpu.readReg64 .x0).toNat % 8 = 0
  rightAligned : (cpu.readReg64 .x1).toNat % 8 = 0
  access : FieldAccess cpu
  mask : cpu.readReg64 .x2 = maskWord swap
  codeLeft : (fieldRegion (cpu.readReg64 .x0)).Disjoint ⟨base, 104⟩
  codeRight : (fieldRegion (cpu.readReg64 .x1)).Disjoint ⟨base, 104⟩
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0

open Crypto.BlsFp12Mul.ARM64 (view view_mem view_scoped code_view restrict_byte_read restrict_byte_write)

private noncomputable def Invocation.clipped {base : Addr} (c : Invocation base) : Invocation base := by
  let sc := scope base c.cpu
  refine { c with cpu := view sc c.cpu, loaded := ?_, access := ?_ }
  · rw [view_mem]
    apply code_view c.loaded
    intro i hi
    have length : (image base).code.length = 104 := by change (image 0).code.length = 104; decide +kernel
    exact .inl (caller_region_contains_offset _ c.codeValid i (by simpa [length, image, routineImage] using hi))
  · refine ⟨c.access.layout, ?_, ?_, ?_, ?_⟩
    · intro p h
      exact restrict_byte_read (.inr (.inl h)) (c.access.leftRead p h)
    · intro p h
      exact restrict_byte_read (.inr (.inr h)) (c.access.rightRead p h)
    · intro p h
      exact restrict_byte_write (.inl h) (c.access.leftWrite p h)
    · intro p h
      exact restrict_byte_write (.inr h) (c.access.rightWrite p h)

private theorem Invocation.clippedRights {base : Addr} (c : Invocation base) :
    ScopedPermissions (scope base c.cpu) c.clipped.cpu.mem := view_scoped _ _

def Invocation.Environment {base : Addr} (call : Invocation base) :=
  BorrowEnvironment (scope base call.cpu) (fun _ => True)

structure Result {base : Addr} (call : Invocation base) (out : Arm64.State) : Prop where
  status : out.readReg64 .x0 = 0
  returns : out.pc = call.cpu.readReg64 .lr
  live : out.status = .Running
  stack : out.sp = call.cpu.sp
  registers : RegisterFrame Crypto.AES128CTR.ARM64.nativeSaved call.cpu out
  left : ∀ i : Fin 4, memoryWord out.mem (call.cpu.readReg64 .x0) i.val = (referenceOutput call.cpu call.swap).1 i
  right : ∀ i : Fin 4, memoryWord out.mem (call.cpu.readReg64 .x1) i.val = (referenceOutput call.cpu call.swap).2 i
  permissions : ∀ p, (scope base call.cpu).protected p → out.mem.perm p = call.cpu.mem.perm p
  field : Crypto.Reference.X25519Cswap.ProjectsSwap call.swap
    (fun i => memoryWord call.cpu.mem (call.cpu.readReg64 .x0) i.val)
    (fun i => memoryWord call.cpu.mem (call.cpu.readReg64 .x1) i.val)
    (fun i => memoryWord out.mem (call.cpu.readReg64 .x0) i.val)
    (fun i => memoryWord out.mem (call.cpu.readReg64 .x1) i.val)
  frame : ∀ p, (scope base call.cpu).protected p → ¬(fieldRegion (call.cpu.readReg64 .x0)).Contains p →
    ¬(fieldRegion (call.cpu.readReg64 .x1)).Contains p → out.mem.cells p = call.cpu.mem.cells p

inductive Costed (program : Arm64.Program) (profile : Crypto.AES128CTR.ARM64.TimingProfile) {borrow : BorrowScope}
    (env : BorrowEnvironment borrow (fun _ => True)) :
    Nat → Arm64.State → List InstructionObservation → Arm64.State → Nat → Prop where
  | nil (tick : Nat) (s : Arm64.State) : Costed program profile env tick s [] s 0
  | step {tick : Nat} {s out : Arm64.State} {op : Arm64.Instr}
      {rest : List InstructionObservation} {cost : Nat}
      (allowed : localInstruction op = true)
      (running : (env.advance tick s).status = .Running)
      (fetch : program.fetchMem (env.advance tick s).mem (env.advance tick s).pc = some op)
      (global : GlobalTail (Crypto.ChaCha20.ARM64.execute op (env.advance tick s)) = GlobalTail (env.advance tick s))
      (safe : ¬DataRace (observedAccessEvent (instructionObservation op (env.advance tick s))) (env.event tick s))
      (tail : Costed program profile env (tick + 1) (Crypto.ChaCha20.ARM64.execute op (env.advance tick s)) rest out cost) :
      Costed program profile env tick s (instructionObservation op (env.advance tick s) :: rest) out
        (profile.cost op (env.advance tick s) + cost)

private theorem costed {program : Arm64.Program} {borrow : BorrowScope} {env : BorrowEnvironment borrow (fun _ => True)}
    {tick : Nat} {s out : Arm64.State} {events : List InstructionObservation}
    (run : ScheduledExecution program env tick s events out) (profile : Crypto.AES128CTR.ARM64.TimingProfile) :
    Costed program profile env tick s events out (profile.traceCost events) := by
  induction run with
  | nil => exact .nil _ _
  | step allowed running fetched global safe _ ih =>
    simp only [Crypto.AES128CTR.ARM64.TimingProfile.traceCost, List.map_cons, List.sum_cons, ← profile.law _ _ (.localStep allowed)]
    exact .step allowed running fetched global safe ih

private theorem Costed.erase {program : Arm64.Program} {borrow : BorrowScope} {env : BorrowEnvironment borrow (fun _ => True)}
    {tick : Nat} {s out : Arm64.State} {events : List InstructionObservation} {profile : Crypto.AES128CTR.ARM64.TimingProfile} {cost : Nat}
    (run : Costed program profile env tick s events out cost) :
    ScheduledExecution program env tick s events out := by
  induction run with
  | nil => exact .nil _ _
  | step allowed running fetched global safe _ ih => exact .step allowed running fetched global safe ih

open Crypto.Poly1305.ARM64 (local_permissions)

private theorem native_permissions {image : Arm64.Program} {scope : BorrowScope}
    {env : Crypto.ARM64.Imported.BorrowEnvironment scope (fun _ => True)}
    {tick start trace out} (run : ScheduledExecution image env tick start trace out) :
    ∀ p, scope.protected p → out.mem.perm p = start.mem.perm p := by
  induction run with
  | nil => exact fun _ _ => rfl
  | @step tick s out i rest allowed running fetched global safe tail ih =>
    intro p held
    have keeps := env.cells tick s trivial p held
    exact (ih p held).trans ((local_permissions i allowed (env.advance tick s) p).trans
      (by simp only [Arm64.Memory.perm, keeps]))

attribute [local irreducible] execute code

set_option maxRecDepth 8192 in
theorem run_call {base : Addr} (call : Invocation base) (env : call.Environment) :
    ∃ serial out events, Replay (image base) call.cpu code events serial ∧
      ScheduledExecution (image base) env 0 call.cpu events out ∧ events.length ≤ 26 ∧ Result call out ∧
      ∀ e ∈ events, CallAccess (scope base call.cpu) (observedAccessEvent e) := by
  have effect := serial_result call.cpu call.swap call.access call.live call.mask
  have entry : call.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using call.pc
  have done : (runDecoded code call.cpu).status = .Running := by rw [← execute]; exact effect.live
  obtain ⟨events, replay⟩ := fragment_replay image_checked entry call.loaded done
  rw [← execute] at replay
  have rights := checkStraightLine_permitted image_checked
  let narrow := call.clipped
  have smallEffect := serial_result narrow.cpu narrow.swap narrow.access narrow.live narrow.mask
  have smallEntry : narrow.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using narrow.pc
  have smallDone : (runDecoded code narrow.cpu).status = .Running := by rw [← execute]; exact smallEffect.live
  obtain ⟨smallEvents, smallPath⟩ := fragment_replay image_checked smallEntry narrow.loaded smallDone
  have same : PublicRegisters [0#5, 1#5, 30#5] narrow.cpu call.cpu := ⟨rfl, rfl, fun _ _ => rfl⟩
  have noFlags : needsFlags code = true → narrow.cpu.pstate = call.cpu.pstate := fun _ => rfl
  have trace := (replay_public smallPath replay same noFlags (by decide +kernel)).1
  have owned : ∀ e ∈ events, CallAccess (scope base call.cpu) (observedAccessEvent e) := by
    rw [← trace]
    exact smallPath.borrowed_accesses rights call.clippedRights
  obtain ⟨out, ran, cpu, memory⟩ := Crypto.Ed25519.FeMul.ARM64.scheduled_owned replay rights env owned
    0 call.cpu rfl (fun _ _ => rfl)
  have count : events.length ≤ 26 := replay.event_count.le.trans (by decide +kernel)
  have regs := effect.registers
  have preserved (r : Arm64.Reg) : out.readReg64 r = (execute call.cpu).readReg64 r :=
    (congrArg (·.readReg64 r) cpu).symm
  have sameWord (p : Addr) (i : Fin 4)
      (owned : ∀ j : Fin 8, (scope base call.cpu).protected (wordOffset p i.val + BitVec.ofNat 64 j.val)) :
      memoryWord out.mem p i.val = memoryWord (execute call.cpu).mem p i.val :=
    read64_eq_of_cells _ (fun j => (memory _ (owned j)).symm)
  have inside (p : Addr) (valid : (fieldRegion p).Valid) (i : Fin 4) (j : Fin 8) :
      (fieldRegion p).Contains (wordOffset p i.val + BitVec.ofNat 64 j.val) := by
    rw [wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by change _ < 32; have := i.isLt; have := j.isLt; omega)
  have left (i : Fin 4) : memoryWord out.mem (call.cpu.readReg64 .x0) i.val =
      (referenceOutput call.cpu call.swap).1 i := by
    exact (sameWord _ i (fun j => .inr (.inl (inside _ call.access.layout.leftValid i j)))).trans (effect.left i)
  have right (i : Fin 4) : memoryWord out.mem (call.cpu.readReg64 .x1) i.val =
      (referenceOutput call.cpu call.swap).2 i := by
    exact (sameWord _ i (fun j => .inr (.inr (inside _ call.access.layout.rightValid i j)))).trans (effect.right i)
  refine ⟨_, out, events, replay, ran, count,
    ⟨(preserved _).trans effect.status,
      (congrArg Arm64.State.pc cpu).symm.trans effect.returns,
      (congrArg Arm64.State.status cpu).symm.trans effect.live,
      (congrArg Arm64.State.sp cpu).symm.trans effect.stack,
      ⟨fun r h => (preserved _).trans (regs.regs r h),
        (congrArg Arm64.State.vregs cpu).symm.trans regs.vectors,
        (congrArg Arm64.State.fpsr cpu).symm.trans regs.fpsr,
        (congrArg Arm64.State.tpidrEl0 cpu).symm.trans regs.threadPointer⟩, left, right, native_permissions ran, Crypto.Reference.X25519Cswap.projectsSwap_of_words _ _ _ _ _ left right, ?_⟩,
    owned⟩
  · intro p owned left right
    exact (memory p owned).symm.trans (effect.frame p left right)

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Crypto.AES128CTR.ARM64.TimingProfile
  scope := fun {base} call => scope base call.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound _ := 26
  scheduled := fun {base} call env events out => ScheduledExecution (image base) env 0 call.cpu events out
  costed := fun {base} call env profile events out cost => Costed (image base) profile env 0 call.cpu events out cost
  samePublic a b := PublicRegisters [0#5, 1#5, 30#5] a.cpu b.cpu

namespace x25519_cswap

def requirements : BorrowedState.Requirements :=
  ⟨specification, fun out => out.readReg64 .x0, fun _ => 0⟩

private theorem nativeEqual : Stateless.Equal specification.requirements := by
  refine specification.equal ?_ ?_ (fun _ => instructionUnits) ?_
  · intro base call env
    obtain ⟨_, out, events, _, ran, bound, result, access⟩ := run_call call env
    exact ⟨out, events, ran, bound, result, fun e hit a selected =>
      (List.mem_singleton.mp selected).symm ▸ access e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨_, outA, eventsA, replayA, runA, _, _, _⟩ := run_call a envA
    obtain ⟨_, outB, eventsB, replayB, runB, _, _, _⟩ := run_call b envB
    have noFlags : needsFlags code = true → a.cpu.pstate = b.cpu.pstate := by
      intro flags
      rw [show needsFlags code = false by decide +kernel] at flags
      cases flags
    have traces := (replay_public replayA replayB same noFlags (by decide +kernel)).1
    rw [← traces] at runB
    exact ⟨outA, outB, eventsA, _, costed runA profile, costed runB profile⟩
  · intro base call env profile events out cost run
    exact run.erase

theorem equal : BorrowedState.Equal requirements := ⟨nativeEqual, fun _ _ r => r.status⟩

end x25519_cswap
end Crypto.X25519Cswap.ARM64
