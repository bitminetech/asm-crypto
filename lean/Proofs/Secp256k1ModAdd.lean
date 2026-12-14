import Proofs.Poly1305.ARM64InitEqual
import Proofs.Ed25519ScalarAdd.ARM64Ambient
import Proofs.Ed25519ScalarAdd.X86Ambient
import Proofs.Ed25519ScalarAdd.RISCV64Ambient

/- The shared modular addition instruction images take the modulus record's
   extent as a parameter. The secp256k1 records contain 104 bytes. -/

namespace Crypto.Secp256k1.ModAdd.ARM64.secp256k1_mod_add

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Ed25519.ScalarAdd.ARM64.Standard (Invocation Result specification equal_of_extent)

structure Call (base : Address) where
  input : Invocation 104 base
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
  stepBound _ := 24
  scheduled := fun {base} c env events out =>
    ScheduledExecution (Crypto.Ed25519.ScalarAdd.ARM64.program base) env 0 c.input.cpu events out.cpu ∧
    FramedInitSchedule (Crypto.Ed25519.ScalarAdd.ARM64.program base) env initFramedStep (initFramedAmbient env) 0 ⟨c.input.cpu, c.fpcr⟩ events out
  costed := fun {base} c env _ events out cost =>
    ScheduledExecution (Crypto.Ed25519.ScalarAdd.ARM64.program base) env 0 c.input.cpu events out.cpu ∧
    FramedInitSchedule (Crypto.Ed25519.ScalarAdd.ARM64.program base) env initFramedStep (initFramedAmbient env) 0 ⟨c.input.cpu, c.fpcr⟩ events out ∧
    cost = events.length
  samePublic a b := (specification 104).samePublic a.input b.input

def requirements := framed.requirements

theorem equal : Stateless.Equal requirements := by
  have complete : (specification 104).Complete := (equal_of_extent 104).referenceAndSafety
  have timing : (specification 104).Timing := (equal_of_extent 104).instructionTiming
  refine framed.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨out, events, path, bound, result, allowed⟩ := complete c.input env
    have run : ScheduledExecution (Crypto.Ed25519.ScalarAdd.ARM64.program base) env 0 c.input.cpu events out := path
    exact ⟨⟨out, c.fpcr⟩, events, ⟨run, run.initFramed c.fpcr⟩, bound, ⟨result, rfl⟩, allowed⟩
  · intro base a b envA envB same _
    obtain ⟨x, y, obs, cost, first, second⟩ := timing a.input b.input envA envB same ()
    have lhs : ScheduledExecution (Crypto.Ed25519.ScalarAdd.ARM64.program base) envA 0 a.input.cpu obs x := first.1
    have rhs : ScheduledExecution (Crypto.Ed25519.ScalarAdd.ARM64.program base) envB 0 b.input.cpu obs y := second.1
    exact ⟨⟨x, a.fpcr⟩, ⟨y, b.fpcr⟩, obs, cost,
      ⟨lhs, lhs.initFramed a.fpcr, first.2⟩, ⟨rhs, rhs.initFramed b.fpcr, second.2⟩⟩
  · intro base c env profile events out cost run
    exact ⟨run.1, run.2.1⟩

end Crypto.Secp256k1.ModAdd.ARM64.secp256k1_mod_add

namespace Crypto.Secp256k1.ModAdd.X86_64.secp256k1_mod_add

def requirements : Crypto.Baseline.Stateless.Requirements := (Crypto.Ed25519.ScalarAdd.X86_64.Standard.specification 104).requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements :=
  Crypto.Ed25519.ScalarAdd.X86_64.Standard.equal_for 104

end Crypto.Secp256k1.ModAdd.X86_64.secp256k1_mod_add

namespace Crypto.Secp256k1.ModAdd.RISCV64.secp256k1_mod_add

def requirements : Crypto.Baseline.Stateless.Requirements := (Crypto.Ed25519.ScalarAdd.RISCV64.Standard.sailTransfer 104).specification.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements :=
  Crypto.Ed25519.ScalarAdd.RISCV64.Standard.equal_for 104

end Crypto.Secp256k1.ModAdd.RISCV64.secp256k1_mod_add
