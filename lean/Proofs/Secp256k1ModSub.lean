import Proofs.Poly1305.ARM64InitEqual
import Proofs.Secp256k1ModSub.ARM64Ambient
import Proofs.Secp256k1ModSub.X86Ambient
import Proofs.Secp256k1ModSub.RISCV64Ambient

namespace Crypto.Secp256k1.ModSub.ARM64.secp256k1_mod_sub

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Secp256k1.ModSub.ARM64.Standard (Result specification equal_of_extent)

structure Call (base : Address) where
  input : Standard.Invocation 104 base
  fpcr : BitVec 32

def framed : BorrowedNative where
  State := FramedState
  Event := InstructionObservation
  Call := Call
  Environment c := c.input.Environment
  Profile := fun _ => Unit
  scope c := (specification 104).scope c.input
  accesses := (specification 104).accesses
  environmentAccess env tick state := env.event tick state.cpu
  permittedEnvironment env tick state := env.accesses tick state.cpu trivial
  result c out := Result c.input out.cpu ∧ out.fpcr = c.fpcr
  stepBound _ := 23
  scheduled := fun {base} c env events out =>
    ScheduledExecution (Crypto.Secp256k1.ModSub.ARM64.program base) env 0 c.input.cpu events out.cpu ∧
    FramedInitSchedule (Crypto.Secp256k1.ModSub.ARM64.program base) env initFramedStep (initFramedAmbient env) 0 ⟨c.input.cpu, c.fpcr⟩ events out
  costed := fun {base} c env _ events out cost =>
    ScheduledExecution (Crypto.Secp256k1.ModSub.ARM64.program base) env 0 c.input.cpu events out.cpu ∧
    FramedInitSchedule (Crypto.Secp256k1.ModSub.ARM64.program base) env initFramedStep (initFramedAmbient env) 0 ⟨c.input.cpu, c.fpcr⟩ events out ∧
    cost = events.length
  samePublic a b := (specification 104).samePublic a.input b.input

def requirements := framed.requirements

theorem equal : Stateless.Equal requirements := by
  have complete : (specification 104).Complete := (equal_of_extent 104).referenceAndSafety
  have timing : (specification 104).Timing := (equal_of_extent 104).instructionTiming
  refine framed.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨out, events, path, bound, result, allowed⟩ := complete c.input env
    have run : ScheduledExecution (Crypto.Secp256k1.ModSub.ARM64.program base) env 0 c.input.cpu events out := path
    exact ⟨⟨out, c.fpcr⟩, events, ⟨run, run.initFramed c.fpcr⟩, bound, ⟨result, rfl⟩, allowed⟩
  · intro base a b envA envB same _
    obtain ⟨x, y, obs, cost, first, second⟩ := timing a.input b.input envA envB same ()
    have lhs : ScheduledExecution (Crypto.Secp256k1.ModSub.ARM64.program base) envA 0 a.input.cpu obs x := first.1
    have rhs : ScheduledExecution (Crypto.Secp256k1.ModSub.ARM64.program base) envB 0 b.input.cpu obs y := second.1
    exact ⟨⟨x, a.fpcr⟩, ⟨y, b.fpcr⟩, obs, cost,
      ⟨lhs, lhs.initFramed a.fpcr, first.2⟩, ⟨rhs, rhs.initFramed b.fpcr, second.2⟩⟩
  · intro base c env profile events out cost run
    exact ⟨run.1, run.2.1⟩

end Crypto.Secp256k1.ModSub.ARM64.secp256k1_mod_sub

namespace Crypto.Secp256k1.ModSub.X86_64.secp256k1_mod_sub

def requirements : Crypto.Baseline.Stateless.Requirements := (Crypto.Secp256k1.ModSub.X86_64.Standard.specification 104).requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements :=
  Crypto.Secp256k1.ModSub.X86_64.Standard.equal_for 104

end Crypto.Secp256k1.ModSub.X86_64.secp256k1_mod_sub

namespace Crypto.Secp256k1.ModSub.RISCV64.secp256k1_mod_sub

def requirements : Crypto.Baseline.Stateless.Requirements := (Crypto.Secp256k1.ModSub.RISCV64.Standard.sailTransfer 104).specification.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements :=
  Crypto.Secp256k1.ModSub.RISCV64.Standard.equal_for 104

end Crypto.Secp256k1.ModSub.RISCV64.secp256k1_mod_sub
