import Proofs.X25519Cswap.X86Replay
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.X25519Cswap.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess platformState savedReg byteView)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority PermittedAccesses)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Poly1305.X86_64 (Replay ScheduledExecution LocalForm CodeAuthority loaded localAccesses)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.AES128CTR.X86_64 (PublicRegisters)

def scope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (⟨base, 121⟩ : Region).Contains p ∨ (returnRegion s).Contains p
  exclusive p := (fieldRegion (s.regs.get .rdi)).Contains p ∨ (fieldRegion (s.regs.get .rsi)).Contains p

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  swap : Bool
  live : cpu.ms = none
  pc : cpu.rip = base
  codeValid : (⟨base, 121⟩ : Region).Valid
  image : loaded instructions base cpu
  executable : CodeAuthority instructions base authority
  access : Access authority cpu
  rights : ScopedAuthority (scope base cpu) authority
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  leftAligned : (cpu.regs.get .rdi).toNat % 8 = 0
  rightAligned : (cpu.regs.get .rsi).toNat % 8 = 0
  mask : cpu.regs.get .rdx = maskWord swap
  link : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true

def Invocation.Environment {base : Val} (call : Invocation base) :=
  Crypto.X86_64.Environment (scope base call.cpu)

structure Result {base : Val} (call : Invocation base) (out : Cpu) : Prop where
  returns : out.rip = call.cpu.mem.readSize .q (call.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = call.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = call.cpu.regs.get (savedReg i)
  platform : platformState out = platformState call.cpu
  left : ∀ i : Fin 4, memoryWord (byteView out.mem) (call.cpu.regs.get .rdi) i.val =
    (referenceOutput call.cpu call.swap).1 i
  right : ∀ i : Fin 4, memoryWord (byteView out.mem) (call.cpu.regs.get .rsi) i.val =
    (referenceOutput call.cpu call.swap).2 i
  frame : ∀ p, (scope base call.cpu).protected p → ¬(fieldRegion (call.cpu.regs.get .rdi)).Contains p →
    ¬(fieldRegion (call.cpu.regs.get .rsi)).Contains p → out.mem.read p = call.cpu.mem.read p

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

set_option maxRecDepth 8192 in
theorem run_call {base : Val} (call : Invocation base) (env : call.Environment) :
    ∃ serial out events, Replay instructions base call.authority call.cpu code events serial ∧
      ScheduledExecution instructions base call.authority env 0 call.cpu events out ∧
      events.length ≤ 37 ∧ Result call out ∧
      ∀ e ∈ events, CallAccess (scope base call.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  let s := call.cpu
  obtain ⟨events, replay⟩ := native call.authority s call.swap call.access call.pc call.live call.mask call.link
    call.image call.executable
  have serial := serial_result s call.swap call.access.toGeometry call.live call.mask call.link
  generalize execute code s = final at replay serial
  have kept (j : Nat) (inside : j < Crypto.Keccak256.byteLength instructions) :
      (scope base s).protected (base + BitVec.ofNat 64 j) :=
    .inl (.inl (caller_region_contains_offset _ call.codeValid j (by change j < 121; rwa [← image_length])))
  obtain ⟨mem, actual, memory⟩ := replay.scheduled env call.rights kept 0 s.mem (KeepsBorrowed.refl _ _)
  have same : ({s with mem := s.mem} : Cpu) = s := by cases s; rfl
  rw [same] at actual
  have compare (ptr : Val) (i : Fin 4)
      (inside : ∀ j : Fin 8, (scope base s).protected (wordOffset ptr i.val + BitVec.ofNat 64 j.val)) :
      memoryWord (byteView mem) ptr i.val = memoryWord (byteView final.mem) ptr i.val := by
    apply read64_eq_of_cells
    intro j
    exact congrArg (fun b : BitVec 8 => some ((none : Option Arm64.Perm), b)) (memory _ (inside j))
  have fieldByte (p : Val) (valid : (fieldRegion p).Valid) (i : Fin 4) (j : Fin 8) :
      (fieldRegion p).Contains (wordOffset p i.val + BitVec.ofNat 64 j.val) := by
    rw [wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by change _ < 32; have := i.isLt; have := j.isLt; omega)
  refine ⟨_, _, events, replay, actual, replay.event_count.le.trans (by decide +kernel),
    ⟨serial.returns, serial.stack, serial.live, serial.saved, serial.platform, ?_, ?_, ?_⟩,
    replay.borrowed_accesses call.rights⟩
  · intro i
    exact (compare _ i (fun j => .inr (.inl (fieldByte _ call.access.fields.leftValid i j)))).trans (serial.left i)
  · intro i
    exact (compare _ i (fun j => .inr (.inr (fieldByte _ call.access.fields.rightValid i j)))).trans (serial.right i)
  · intro p held offA offB
    exact (memory p held).trans (serial.frame p offA offB)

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
  stepBound _ := 37
  scheduled := fun {base} call env events out => ScheduledExecution instructions base call.authority env 0 call.cpu events out
  costed := fun {base} call env profile events out cost => Costed base call.authority profile env 0 call.cpu events out cost
  samePublic a b := PublicRegisters [.rdi, .rsi, .rsp] a.cpu b.cpu ∧
    a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)

namespace x25519_cswap

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => units) ?_
  · intro base call env
    obtain ⟨_, out, events, _, run, bound, result, owns⟩ := run_call call env
    exact ⟨out, events, run, bound, result, fun e hit access selected =>
      (List.mem_singleton.mp selected).symm ▸ owns e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨_, outA, events, replayA, runA, _, _, _⟩ := run_call a envA
    obtain ⟨_, outB, _, replayB, runB, _, _, _⟩ := run_call b envB
    have traces := public_trace replayA replayB same.1
      (serial_result a.cpu a.swap a.access.toGeometry a.live a.mask a.link).live
      (serial_result b.cpu b.swap b.access.toGeometry b.live b.mask b.link).live
    rw [← traces] at runB
    exact ⟨outA, outB, events, _, costed runA profile, costed runB profile⟩
  · intro base call env profile events out cost run
    exact run.erase

end x25519_cswap
end Crypto.X25519Cswap.X86_64
