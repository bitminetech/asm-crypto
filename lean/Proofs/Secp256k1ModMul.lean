import Proofs.Poly1305.ARM64InitEqual
import Proofs.Ed25519ScalarMul.ARM64Ambient
import Proofs.Ed25519ScalarMul.X86Ambient
import Proofs.Ed25519ScalarMul.RISCV64Ambient

/- The shared Montgomery multiplication instruction images take the modulus record's
   extent as a parameter. The secp256k1 records contain 104 bytes. -/

local instance : Crypto.Ed25519.ScalarMul.ModulusLayout := Crypto.Ed25519.ScalarMul.secp256k1Layout

namespace Crypto.Secp256k1.ModMul.ARM64.secp256k1_mod_mul

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Ed25519.ScalarMul.ARM64.Standard (Invocation Result specification equal_of_extent)

structure Call (base : Address) where
  input : Invocation base
  fpcr : BitVec 32

def framed : BorrowedNative where
  State := FramedState
  Event := InstructionObservation
  Call := Call
  Environment c := c.input.Environment
  Profile := fun _ => Unit
  scope c := specification.scope c.input
  accesses := specification.accesses
  environmentAccess env tick state := env.event tick state.cpu
  permittedEnvironment env tick state := env.accesses tick state.cpu trivial
  result c out := Result c.input out.cpu ∧ out.fpcr = c.fpcr
  stepBound _ := 224
  scheduled := fun {base} c env events out =>
    ScheduledExecution (Crypto.Ed25519.ScalarMul.ARM64.program base) env 0 c.input.cpu events out.cpu ∧
    FramedInitSchedule (Crypto.Ed25519.ScalarMul.ARM64.program base) env initFramedStep (initFramedAmbient env) 0 ⟨c.input.cpu, c.fpcr⟩ events out
  costed := fun {base} c env _ events out cost =>
    ScheduledExecution (Crypto.Ed25519.ScalarMul.ARM64.program base) env 0 c.input.cpu events out.cpu ∧
    FramedInitSchedule (Crypto.Ed25519.ScalarMul.ARM64.program base) env initFramedStep (initFramedAmbient env) 0 ⟨c.input.cpu, c.fpcr⟩ events out ∧
    cost = events.length
  samePublic a b := specification.samePublic a.input b.input

def requirements := framed.requirements

theorem equal : Stateless.Equal requirements := by
  have complete : specification.Complete := equal_of_extent.referenceAndSafety
  have timing : specification.Timing := equal_of_extent.instructionTiming
  refine framed.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨out, events, path, bound, result, allowed⟩ := complete c.input env
    have run : ScheduledExecution (Crypto.Ed25519.ScalarMul.ARM64.program base) env 0 c.input.cpu events out := path
    exact ⟨⟨out, c.fpcr⟩, events, ⟨run, run.initFramed c.fpcr⟩, bound, ⟨result, rfl⟩, allowed⟩
  · intro base a b envA envB same _
    obtain ⟨x, y, obs, cost, first, second⟩ := timing a.input b.input envA envB same ()
    have lhs : ScheduledExecution (Crypto.Ed25519.ScalarMul.ARM64.program base) envA 0 a.input.cpu obs x := first.1
    have rhs : ScheduledExecution (Crypto.Ed25519.ScalarMul.ARM64.program base) envB 0 b.input.cpu obs y := second.1
    exact ⟨⟨x, a.fpcr⟩, ⟨y, b.fpcr⟩, obs, cost,
      ⟨lhs, lhs.initFramed a.fpcr, first.2⟩, ⟨rhs, rhs.initFramed b.fpcr, second.2⟩⟩
  · intro base c env profile events out cost run
    exact ⟨run.1, run.2.1⟩

end Crypto.Secp256k1.ModMul.ARM64.secp256k1_mod_mul

namespace Crypto.Secp256k1.ModMul.X86_64.secp256k1_mod_mul

def requirements : Crypto.Baseline.Stateless.Requirements := (Crypto.Ed25519.ScalarMul.X86_64.Standard.specification).requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements :=
  Crypto.Ed25519.ScalarMul.X86_64.Standard.equal

end Crypto.Secp256k1.ModMul.X86_64.secp256k1_mod_mul

namespace Crypto.Secp256k1.ModMul.RISCV64.secp256k1_mod_mul

def requirements : Crypto.Baseline.Stateless.Requirements := (Crypto.Ed25519.ScalarMul.RISCV64.Standard.sailTransfer).specification.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements :=
  Crypto.Ed25519.ScalarMul.RISCV64.Standard.sailTransfer.equal
    Crypto.Ed25519.ScalarMul.RISCV64.Standard.symbolic_equal (fun _ => ()) (fun checked => checked.1)

end Crypto.Secp256k1.ModMul.RISCV64.secp256k1_mod_mul
