import Proofs.BlsFp6MulVStandard.X86Arithmetic
import Proofs.BlsFp6MulVStandard.X86Trace
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp6MulVStandard.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event ReportedAccess savedReg platformState byteView)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken)
open Crypto.P256.ModAdd.X86_64 (Replay)
open Crypto.BlsFp6Neg (readFp6 fullRegion)
open Crypto.BlsFp12Conjugate (readFp6_agree readFp6_common)
open Crypto.HMACSHA256.X86_64 (returnCode)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
attribute [local irreducible] afterChild complete

abbrev Call.Environment {sha : Bool} {base : Val} (c : Call sha base) :=
  Crypto.X86_64.Environment (scope sha c.cpu)

def stepCount : Nat := prepare.length + 1 + Crypto.BlsFp2MulNrStandard.X86_64.stepCount +
  (Phase.high.setup ++ copy).length + (Phase.middle.setup ++ copy).length +
  (Phase.low.setup ++ copy).length + (returnCode 104#64 4).length

private theorem replay_length {code : List (Array UInt8)} {base : Val} {a : Authority} {s t : Cpu}
    {ops : List Instr} {events : List Event} (r : Replay code base a s ops events t) :
    events.length = ops.length := by
  induction r <;> simp_all

theorem Route.cost {sha : Bool} {base : Val} {c : Call sha base} {t : Trace}
    (r : Route c t) : (t.events sha c.cpu).length = stepCount := by
  obtain ⟨_, _, _, _, _, child, events⟩ := r.nested
  simp only [Trace.events, stepCount, List.length_append, List.length_singleton, replay_length r.entry,
    replay_length r.high, replay_length r.middle, replay_length r.low, replay_length r.finish, events,
    child.event_count]

private theorem widen {sha : Bool} {base : Val} {a b : Authority} {sc : BorrowScope}
    {env : Environment sc} {tick : Nat} {s t : Cpu} {trace : List Event}
    (rights : Subset a b) (run : LinkedSchedule (family sha base) a env tick s trace t) :
    LinkedSchedule (family sha base) b env tick s trace t := by
  induction run with
  | nil => exact .nil _ _
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (permits_weaken rights grants) ih

structure Result {sha : Bool} {base : Val} (c : Call sha base) (out : Cpu) : Prop where
  value : (readFp6 (byteView out.mem) (output c.cpu)).values =
    ethlibReference (readFp6 (byteView c.cpu.mem) (input c.cpu)).bytes
  decoded : decodeFp6 (readFp6 (byteView out.mem) (output c.cpu)).values =
    multiplyByV (readFp6 (byteView c.cpu.mem) (input c.cpu)).values
  canonical : (readFp6 (byteView out.mem) (output c.cpu)).canonical
  status : out.regs.get .rax = 0#64
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  returns : out.rip = c.cpu.mem.readSize .q (outerLink c.cpu).base
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu

structure VerifiedRun {sha : Bool} {base : Val} (c : Call sha base) (env : c.Environment)
    (serial scheduled : Cpu) (obs : List Event) : Prop where
  instructionCount : obs.length = stepCount
  serialPath : Path sha c.cpu.rip (clipped c) c.cpu obs serial
  scheduledPath : LinkedSchedule (family sha c.cpu.rip) c.authority env 0 c.cpu obs scheduled
  serialOutput : Result c serial
  output : Result c scheduled
  serialFrame : ∀ p, ¬ (scope sha c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p
  scheduledFrame : ∀ p, (scope sha c.cpu).protected p → ¬ (scope sha c.cpu).exclusive p →
    scheduled.mem.read p = c.cpu.mem.read p
  accesses : ∀ e ∈ obs, CallAccess (scope sha c.cpu) (ReportedAccess e.1 e.2.1 e.2.2)

private theorem serial_result {sha : Bool} {base : Val} {c : Call sha base} {t : Trace}
    (r : Route c t) : Result c (complete (afterChild sha c.cpu)) := by
  have value := serial_values c t r
  exact ⟨value, (congrArg decodeFp6 value).trans (decoded_ethlib_agreement _ c.boundary.canonicalInput),
    output_canonical value, r.abi.status, r.abi.stack, r.abi.pc, r.abi.live, r.abi.saved, r.path.keeps_platform⟩

private theorem schedule {sha : Bool} {base : Val} {c : Call sha base} {t : Trace}
    (r : Route c t) (env : c.Environment) :
    ∃ m, VerifiedRun c env (complete (afterChild sha c.cpu)) {complete (afterChild sha c.cpu) with mem := m}
      (t.events sha c.cpu) := by
  let serial := complete (afterChild sha c.cpu)
  obtain ⟨m, scheduled, held⟩ := r.path.scheduled env (clipped_scoped c) (code_held c) 0 c.cpu.mem (fun _ _ => rfl)
  have same : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [same] at scheduled
  have frame p (h : ¬ (scope sha c.cpu).exclusive p) := r.path.keeps_unwritable p (fun wr => h wr.2)
  have unchanged : readFp6 (byteView m) (output c.cpu) = readFp6 (byteView serial.mem) (output c.cpu) := by
    rw [readFp6_common, readFp6_common]
    apply readFp6_agree _ _ _ c.boundary.outputValid
    intro p h
    exact congrArg (fun byte => some (none, byte)) (held p (.inr (.inr h)))
  have valid := serial_result r
  have out : Result c {serial with mem := m} := by
    refine ⟨?_, ?_, ?_, valid.status, valid.stack, valid.returns, valid.live, valid.saved, valid.platform⟩
    · change (readFp6 (byteView m) (output c.cpu)).values = _
      rw [unchanged]; exact valid.value
    · change decodeFp6 (readFp6 (byteView m) (output c.cpu)).values = _
      rw [unchanged]; exact valid.decoded
    · change (readFp6 (byteView m) (output c.cpu)).canonical
      rw [unchanged]; exact valid.canonical
  exact ⟨m, r.cost, r.path, widen (clipped_subset c) scheduled, valid, out, frame,
    fun p owner h => (held p owner).trans (frame p h), r.path.borrowed_accesses (clipped_scoped c)⟩

theorem paired_equal {sha : Bool} {base : Val} (a b : Call sha base)
    (ea : a.Environment) (eb : b.Environment) (same : SamePublic a.cpu b.cpu) :
    ∃ sa sb ta tb obs, VerifiedRun a ea sa ta obs ∧ VerifiedRun b eb sb tb obs := by
  obtain ⟨left, l⟩ := run a
  obtain ⟨right, r⟩ := run b
  obtain ⟨_, v⟩ := schedule l ea
  obtain ⟨_, w⟩ := schedule r eb
  exact ⟨_, _, _, _, _, v, (public_trace l r same).symm ▸ w⟩

def Executed {sha : Bool} {base : Val} (c : Call sha base) (env : c.Environment)
    (events : List Event) (out : Cpu) : Prop :=
  LinkedSchedule (family sha c.cpu.rip) c.authority env 0 c.cpu events out ∧
  ∃ serial, Path sha c.cpu.rip (clipped c) c.cpu events serial ∧ Result c serial ∧
    (∀ p, ¬ (scope sha c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p) ∧
    (∀ p, (scope sha c.cpu).protected p → ¬ (scope sha c.cpu).exclusive p →
      out.mem.read p = c.cpu.mem.read p)

def VerifiedRun.executed {sha : Bool} {base : Val} {c : Call sha base} {env : c.Environment}
    {serial out events} (r : VerifiedRun c env serial out events) : Executed c env events out :=
  ⟨r.scheduledPath, serial, r.serialPath, r.serialOutput, r.serialFrame, r.scheduledFrame⟩

def specification (sha : Bool) : Crypto.HMACSHA256.BorrowedNative where
  State := Cpu
  Event := Event
  Call := Call sha
  Environment := Call.Environment
  Profile := fun _ => Event → Nat
  scope c := scope sha c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := Result
  stepBound := fun _ => stepCount
  scheduled := Executed
  costed := fun c env profile events out cost => Executed c env events out ∧ cost = (events.map profile).sum
  samePublic a b := SamePublic a.cpu b.cpu

namespace bls_fp6_mul_v

def requirements (sha : Bool) : Stateless.Requirements := (specification sha).requirements

theorem equal (sha : Bool) : Stateless.Equal (requirements sha) := by
  refine (specification sha).equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base c env
    obtain ⟨trace, path⟩ := run c
    obtain ⟨_, r⟩ := schedule path env
    exact ⟨_, _, r.executed, Nat.le_of_eq r.instructionCount, r.output,
      fun e he a ha => (List.mem_singleton.mp ha).symm ▸ r.accesses e he⟩
  · intro base a b ea eb same profile
    obtain ⟨_, _, _, _, events, ra, rb⟩ := paired_equal a b ea eb same
    exact ⟨_, _, events, _, ⟨ra.executed, rfl⟩, ⟨rb.executed, rfl⟩⟩

end bls_fp6_mul_v

theorem bls_fp6_mul_v.baseline : Stateless.Equal (bls_fp6_mul_v.requirements false) := bls_fp6_mul_v.equal false

theorem bls_fp6_mul_v.accelerated : Stateless.Equal (bls_fp6_mul_v.requirements true) := bls_fp6_mul_v.equal true

#print axioms bls_fp6_mul_v.equal

end Crypto.BlsFp6MulVStandard.X86_64
