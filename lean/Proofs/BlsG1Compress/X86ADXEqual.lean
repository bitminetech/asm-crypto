import Proofs.BlsG1Compress.X86ADXComplete
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsG1Compress.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess platformState savedReg)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpMul.X86_64 (readLimbs)

def Caller.Environment {base : Val} (c : Caller base) := Crypto.X86_64.Environment (scope base c.cpu)

def callAuthority {base : Val} (c : Caller base) : Authority :=
  ⟨fun p => c.authority.readable p ∧ (scope base c.cpu).protected p,
   fun p => c.authority.writable p ∧ (scope base c.cpu).exclusive p,
   fun p => c.authority.executable p ∧ imageMember base c.cpu p⟩

private def clip {base : Val} (c : Caller base) : Invocation base := by
  refine {
    c with
    authority := callAuthority c
    permissions := ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl (.inl h.2)⟩
    codeRights := ?_
    readInput := fun p h => ⟨(c.readInput p h).1, (c.readInput p h).2, .inl (.inr (.inr (.inr h)))⟩
    readOutput := fun p h => ⟨(c.readOutput p h).1, (c.readOutput p h).2, .inr (.inl h)⟩
    writeOutput := fun p h => ⟨(c.writeOutput p h).1, (c.writeOutput p h).2, .inl h⟩
    readFrame := fun p h => ⟨(c.readFrame p h).1, (c.readFrame p h).2, .inr (.inr h)⟩
    writeFrame := fun p h => ⟨(c.writeFrame p h).1, (c.writeFrame p h).2, .inr h⟩
    readReturn := fun p h => ⟨(c.readReturn p h).1, (c.readReturn p h).2, .inl (.inr (.inr (.inl h)))⟩
    readConstants := fun p h => ⟨(c.readConstants p h).1, (c.readConstants p h).2, .inl (.inr (.inl h))⟩ }
  intro i
  refine ⟨?_, fun p x w => c.noCodeWrite p w.2 x.2⟩
  intro j fits
  exact ⟨((c.codeRights i).code j fits).1, ((c.codeRights i).code j fits).2,
    i, caller_region_contains_offset _ (c.validCode i) j fits⟩

def Scheduled {base : Val} (c : Caller base) (env : c.Environment) (events : List Event) (out : Cpu) : Prop :=
  LinkedSchedule (linked base (affineEntry c.cpu)) (callAuthority c) env 0 c.cpu events out ∧
    ∃ serial, LinkedReplay (linked base (affineEntry c.cpu)) (callAuthority c) c.cpu events serial ∧
      ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p

structure Result {base : Val} (c : Caller base) (out : Cpu) : Prop where
  bytes : (readLimbs out.mem (output c.cpu).base).bytes = reference (point c.cpu)
  status : out.regs.get .rax = 0#64
  returns : out.rip = c.cpu.mem.readSize .q (stack c.cpu)
  stack : Crypto.BlsG1Compress.X86_64.ADX.stack out = Crypto.BlsG1Compress.X86_64.ADX.stack c.cpu + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  live : out.ms = none
  frame : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p → out.mem.read p = c.cpu.mem.read p

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6800000 in
private theorem realize {base : Val} (c : Caller base) (env : c.Environment) {s : Cpu} {events : List Event}
    (run : LinkedReplay (linked base (affineEntry c.cpu)) (callAuthority c) c.cpu events s) (serial : SerialResult c.cpu s) :
    ∃ out, Scheduled c env events out ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (scope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨m, walk, held⟩ := run.scheduled env (clip c).permissions (code_held (clip c)) 0 c.cpu.mem (fun _ _ => rfl)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at walk
  have bytes : readLimbs m (output c.cpu).base = readLimbs s.mem (output c.cpu).base :=
    limbs_agree _ c.validOutput (fun p hit => held p (.inr (.inl hit)))
  refine ⟨_, ⟨walk, s, run, fun p away => run.keeps_unwritable p (fun w => away w.2)⟩, ⟨?_, serial.status, serial.returns, serial.stack, serial.saved, serial.platform, serial.live, ?_⟩,
    run.borrowed_accesses (clip c).permissions⟩
  · change (readLimbs m (output c.cpu).base).bytes = _
    rw [bytes]
    exact serial.value
  · intro p heldByte away
    exact (held p heldByte).trans (run.keeps_unwritable p (fun write => away write.2))

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Caller
  Environment := Caller.Environment
  Profile := fun _ => Event → Nat
  scope := fun {base} c => scope base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := Scheduled
  costed := fun c env profile events out cost =>
    Scheduled c env events out ∧ cost = (events.map profile).sum
  samePublic := fun a b => SamePublic a.cpu b.cpu

namespace bls_g1_compress

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun p => p.1)
  · intro base c env
    obtain ⟨_, _, events, bound, run, _, result, _⟩ := completed_pair (clip c) (clip c) ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨out, scheduled, checked, allowed⟩ := realize c env run result
    exact ⟨out, events, scheduled, bound, checked,
      fun e hit ac included => (List.mem_singleton.mp included).symm ▸ allowed e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨_, _, events, _, runA, runB, resA, resB⟩ := completed_pair (clip a) (clip b) same
    obtain ⟨outA, scheduledA, _, _⟩ := realize a envA runA resA
    obtain ⟨outB, scheduledB, _, _⟩ := realize b envB runB resB
    exact ⟨outA, outB, events, (events.map profile).sum, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩

#print axioms equal

end bls_g1_compress
end Crypto.BlsG1Compress.X86_64.ADX
