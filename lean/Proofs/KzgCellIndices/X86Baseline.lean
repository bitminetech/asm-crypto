import Proofs.KzgCellIndices.X86Trace
import Proofs.KzgCellIndices.ReadFootprint
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.KzgCellIndices.X86_64

open X86 Crypto.Baseline
open Crypto.Reference.KzgCellIndices
open Crypto.X86_64 (Event Environment ReportedAccess platformState savedReg byteView)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority PermittedAccesses)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Poly1305.X86_64 (Replay ScheduledExecution LocalForm CodeAuthority DataPermitted loaded localAccesses)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)

def inputCount (s : Cpu) : Nat := (s.regs.get .rsi).toNat

private theorem countValue (s : Cpu) :
    s.regs.get .rsi = BitVec.ofNat 64 (inputCount s) := by
  apply BitVec.eq_of_toNat_eq
  unfold inputCount
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (s.regs.get .rsi).isLt]

def publicInput (s : Cpu) : List IndexBytes :=
  inputs (s.mem.readSize .q) (s.regs.get .rdi) (inputCount s)

def returnRegion (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩

def scope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (⟨base, 36⟩ : Region).Contains p ∨ (returnRegion s).Contains p ∨
    (indicesRegion (s.regs.get .rdi) (inputCount s)).Contains p
  exclusive _ := False

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  live : cpu.ms = none
  pc : cpu.rip = base
  codeValid : (⟨base, 36⟩ : Region).Valid
  image : loaded instructions base cpu
  executable : CodeAuthority instructions base authority
  rights : ScopedAuthority (scope base cpu) authority
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  aligned : inputCount cpu ≠ 0 → (cpu.regs.get .rdi).toNat % 8 = 0
  extent : (indicesRegion (cpu.regs.get .rdi) (inputCount cpu)).Valid
  inputReadable : ∀ p, (indicesRegion (cpu.regs.get .rdi) (inputCount cpu)).Contains p →
    canonical p = true ∧ authority.readable p
  retValid : (returnRegion cpu).Valid
  retReadable : DataPermitted authority ⟨false, cpu.regs.get .rsp, 8⟩
  link : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true

def Invocation.Environment {base : Val} (call : Invocation base) :=
  Crypto.X86_64.Environment (scope base call.cpu)

structure Result {base : Val} (call : Invocation base) (out : Cpu) : Prop where
  value : out.regs.get .rax = BitVec.ofNat 64 (check (publicInput call.cpu)).number
  returns : out.rip = call.cpu.mem.readSize .q (call.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = call.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = call.cpu.regs.get (savedReg i)
  platform : platformState out = platformState call.cpu
  frame : ∀ p, (scope base call.cpu).protected p → out.mem.read p = call.cpu.mem.read p

structure TimingProfile where
  cost : Instr → Cpu → List DataAccess → Nat
  observedCost : Event → Nat
  law : ∀ i s accesses, LocalForm i → cost i s accesses = observedCost (s.rip, i, accesses)

def units : TimingProfile := ⟨fun _ _ _ => 1, fun _ => 1, fun _ _ _ _ => rfl⟩

def TimingProfile.traceCost (profile : TimingProfile) (events : List Event) : Nat :=
  (events.map profile.observedCost).sum

inductive Costed (base : Val) (authority : Authority) (profile : TimingProfile) {borrow : BorrowScope}
    (env : Environment borrow) : Nat → Cpu → List Event → Cpu → Nat → Prop where
  | nil (tick : Nat) (s : Cpu) : Costed base authority profile env tick s [] s 0
  | step {tick : Nat} {s out : Cpu} {i : Instr} {events : List Event} {data : List DataAccess} {cost : Nat}
      (live : s.ms = none) (fetched : Crypto.Poly1305.X86_64.fetch instructions base {s with mem := env.memory tick s} = some i)
      (form : LocalForm i) (observed : localAccesses s i = some data)
      (grants : PermittedAccesses authority s i data)
      (later : Costed base authority profile env (tick + 1) (X86.step i {s with mem := env.memory tick s}) events out cost) :
      Costed base authority profile env tick s ((s.rip, i, data) :: events) out
        (profile.cost i {s with mem := env.memory tick s} data + cost)

private theorem costed {base : Val} {authority : Authority} {borrow : BorrowScope} {env : Environment borrow}
    {tick : Nat} {s out : Cpu} {events : List Event}
    (run : ScheduledExecution instructions base authority env tick s events out) (profile : TimingProfile) :
    Costed base authority profile env tick s events out (profile.traceCost events) := by
  induction run with
  | nil => exact .nil _ _
  | @step tick s out i events data live fetched form seen grants _ ih =>
    have cost := profile.law i {s with mem := env.memory tick s} data form
    change profile.cost i {s with mem := env.memory tick s} data = profile.observedCost (s.rip, i, data) at cost
    simp only [TimingProfile.traceCost, List.map_cons, List.sum_cons, ← cost]
    exact .step live fetched form seen grants ih

private theorem Costed.erase {base : Val} {authority : Authority} {borrow : BorrowScope} {env : Environment borrow}
    {tick : Nat} {s out : Cpu} {events : List Event} {profile : TimingProfile} {cost : Nat}
    (run : Costed base authority profile env tick s events out cost) :
    ScheduledExecution instructions base authority env tick s events out := by
  induction run with
  | nil => exact .nil _ _
  | step live fetched form seen grants _ ih => exact .step live fetched form seen grants ih

private theorem image_bytes : Crypto.Keccak256.byteLength instructions = 36 := by decide +kernel

private theorem code_right {base : Val} (call : Invocation base) (j : Nat) (inside : j < 36) :
    canonical (base + BitVec.ofNat 64 j) = true :=
  (call.executable.code j (by rwa [image_bytes])).1

private theorem reads_all {base : Val} (call : Invocation base) (j : Nat) (inside : j < inputCount call.cpu) :
    DataPermitted call.authority ⟨false, call.cpu.regs.get .rdi + BitVec.ofNat 64 (8 * j), 8⟩ := by
  intro p byte
  obtain ⟨i, fit, rfl⟩ := byte
  change i < 8 at fit
  apply call.inputReadable
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ call.extent _ (by change 8 * j + i < 8 * inputCount call.cpu; omega)

theorem run_call {base : Val} (call : Invocation base) (env : call.Environment) :
    ∃ serial out events, Replay instructions base call.authority call.cpu (invocationCode (publicInput call.cpu)) events serial ∧
      ScheduledExecution instructions base call.authority env 0 call.cpu events out ∧
      events.length ≤ 5 * inputCount call.cpu + 4 ∧ Result call out ∧
      ∀ e ∈ events, CallAccess (scope base call.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  let s := call.cpu
  obtain ⟨events, replay, result, platform, saved⟩ := native s call.authority (inputCount s) call.pc
    (s.regs.get .rsi).isLt (countValue s) call.live call.image call.executable
    (code_right call 5 (by decide)) (code_right call 24 (by decide)) (code_right call 30 (by decide))
    call.link call.retReadable (reads_all call)
  have kept (j : Nat) (inside : j < Crypto.Keccak256.byteLength instructions) :
      (scope base s).protected (base + BitVec.ofNat 64 j) :=
    .inl (.inl (caller_region_contains_offset _ call.codeValid j (by rwa [image_bytes] at inside)))
  obtain ⟨mem, actual, agreement⟩ := replay.scheduled env call.rights kept 0 s.mem (KeepsBorrowed.refl _ _)
  have initial : ({s with mem := s.mem} : Cpu) = s := by cases s; rfl
  rw [initial] at actual
  have steps : events.length ≤ 5 * inputCount s + 4 := by
    rw [replay.event_count]
    simpa only [publicInput, inputs_length] using invocation_bound (publicInput s)
  refine ⟨_, _, events, replay, actual, steps,
    ⟨result.value, result.returnTo, result.stack, result.running, saved, platform, ?_⟩,
    replay.borrowed_accesses call.rights⟩
  intro p owner
  exact (agreement p owner).trans (congrArg (·.read p) result.memory)

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => TimingProfile
  scope := fun {base} call => scope base call.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := Result
  stepBound call := 5 * inputCount call.cpu + 4
  scheduled := fun {base} call env events out => ScheduledExecution instructions base call.authority env 0 call.cpu events out
  costed := fun {base} call env profile events out cost => Costed base call.authority profile env 0 call.cpu events out cost
  samePublic a b := a.cpu.regs.get .rdi = b.cpu.regs.get .rdi ∧
    a.cpu.regs.get .rsp = b.cpu.regs.get .rsp ∧
    a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp) ∧
    publicInput a.cpu = publicInput b.cpu

namespace kzg_check_cell_indices

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => units) ?_
  · intro base call env
    obtain ⟨_, out, events, _, run, bound, result, owns⟩ := run_call call env
    exact ⟨out, events, run, bound, result, fun e hit access selected =>
      (List.mem_singleton.mp selected).symm ▸ owns e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨_, outA, eventsA, replayA, runA, _, _, _⟩ := run_call a envA
    obtain ⟨_, outB, eventsB, replayB, runB, _, _, _⟩ := run_call b envB
    have trace : eventsA = eventsB := by
      rw [replayA.observations_eq, replayB.observations_eq]
      unfold publicInput
      rw [invocation_observes base (inputCount a.cpu) a.cpu a.pc (a.cpu.regs.get .rsi).isLt
          (countValue a.cpu) a.live (code_right a 5 (by decide)) (code_right a 24 (by decide)) (code_right a 30 (by decide)),
        invocation_observes base (inputCount b.cpu) b.cpu b.pc (b.cpu.regs.get .rsi).isLt
          (countValue b.cpu) b.live (code_right b 5 (by decide)) (code_right b 24 (by decide)) (code_right b 30 (by decide)),
        a.pc, b.pc]
      change invocationTrace base (a.cpu.regs.get .rdi) (a.cpu.regs.get .rsp) (publicInput a.cpu) =
        invocationTrace base (b.cpu.regs.get .rdi) (b.cpu.regs.get .rsp) (publicInput b.cpu)
      rw [same.1, same.2.1, show publicInput a.cpu = publicInput b.cpu from same.2.2.2]
    rw [← trace] at runB
    exact ⟨outA, outB, eventsA, _, costed runA profile, costed runB profile⟩
  · intro base call env profile events out cost run
    exact run.erase

end kzg_check_cell_indices
end Crypto.KzgCellIndices.X86_64
