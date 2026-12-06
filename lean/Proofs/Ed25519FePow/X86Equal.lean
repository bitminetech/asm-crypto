import Proofs.Ed25519FePow.X86Trace
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.FePow.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event ReportedAccess byteView platformState savedReg)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PublicKey.X86_64 (fieldAt fieldAt_agrees)
open Crypto.HMACSHA256 (BorrowedNative)

structure Result {base : Val} (call : Invocation base) (out : Cpu) : Prop where
  value : RepresentsPower (fieldAt call.cpu (call.cpu.regs.get .rdi)) (fieldAt call.cpu (call.cpu.regs.get .rsi))
    (fieldAt out (call.cpu.regs.get .rdx))
  status : out.regs.get .rax = 0#64
  pc : out.rip = call.cpu.mem.readSize .q (call.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = call.cpu.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = call.cpu.regs.get (savedReg i)
  live : out.ms = none
  platform : platformState out = platformState call.cpu
  shared : ∀ p, (scope base call.cpu).shared p → ¬(scope base call.cpu).exclusive p →
    out.mem.read p = call.cpu.mem.read p

private def Invocation.environment {base : Val} (call : Invocation base) := Environment (scope base call.cpu)

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := Invocation.environment
  Profile := fun _ => Unit
  scope := fun {base} call => scope base call.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := fun {base} call env events out => LinkedSchedule base call.auth env 0 call.cpu events out
  costed := fun {base} call env _ events out units => LinkedSchedule base call.auth env 0 call.cpu events out ∧ units = events.length
  samePublic := SamePublic

private theorem borrowed_code {base : Val} (call : Invocation base) (routine : Routine)
    (j : Nat) (inCode : j < Crypto.Keccak256.byteLength routine.bytes) :
    (scope base call.cpu).protected (routine.address base + BitVec.ofNat 64 j) := by
  cases routine
  · exact .inl (.inl (caller_region_contains_offset _ call.codeValid j inCode))
  · exact .inl (.inr (.inl (caller_region_contains_offset _ call.multiplierValid j inCode)))

set_option maxRecDepth 8192 in
private theorem lift_result {base : Val} (call : Invocation base) (env : call.environment)
    (finished : Finished call) {events}
    (path : LinkedReplay base call.auth call.cpu events (powerReturned (powerFinished base call.cpu))) :
    ∃ out, LinkedSchedule base call.auth env 0 call.cpu events out ∧ Result call out := by
  let serial := powerReturned (powerFinished base call.cpu)
  obtain ⟨memory, run, held⟩ := path.scheduled call.permissions (borrowed_code call) env 0 call.cpu.mem
    (KeepsBorrowed.refl _ _)
  let out : Cpu := {serial with mem := memory}
  have dest : fieldAt out (call.cpu.regs.get .rdx) = fieldAt serial (call.cpu.regs.get .rdx) := by
    apply fieldAt_agrees
    intro j
    exact congrArg (fun b : BitVec 8 => some (none, b))
      (held _ (.inr (.inr (caller_region_contains_offset _ call.outputValid j.val j.isLt)))).symm
  have shared (p : Val) (read : (scope base call.cpu).shared p) (outside : ¬(scope base call.cpu).exclusive p) :
      out.mem.read p = call.cpu.mem.read p :=
    (held p (.inl read)).symm.trans (path.keeps_unwritable p (fun write => outside (call.permissions.write p write)))
  exact ⟨out, run, dest.symm ▸ finished.value, finished.status, finished.abi.pc,
    finished.abi.rsp, finished.abi.registers, finished.abi.live, path.platform, shared⟩

attribute [local irreducible] powerFinished powerReturned

set_option maxRecDepth 8192 in
private theorem complete : specification.Complete := by
  intro base call env
  have self : SamePublic call call := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have finished := finish call
  obtain ⟨events, path, _, bound⟩ := matched_call self finished finished
  obtain ⟨out, ran, valid⟩ := lift_result call env finished path
  exact ⟨out, events, ran, bound, valid, fun e present _ member =>
    (List.mem_singleton.mp member).symm ▸ path.borrowed call.permissions e present⟩

set_option maxRecDepth 8192 in
private theorem timing : specification.Timing := by
  intro base a b envA envB same _
  obtain ⟨events, left, right, _⟩ := matched_call same (finish a) (finish b)
  obtain ⟨_, runA, _⟩ := left.scheduled a.permissions (borrowed_code a) envA 0 a.cpu.mem (KeepsBorrowed.refl _ _)
  obtain ⟨_, runB, _⟩ := right.scheduled b.permissions (borrowed_code b) envB 0 b.cpu.mem (KeepsBorrowed.refl _ _)
  exact ⟨_, _, events, events.length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

namespace ed25519_fe_pow

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete timing (fun _ => ()) (fun h => h.1)

#print axioms equal

end ed25519_fe_pow
end Crypto.Ed25519.FePow.X86_64
