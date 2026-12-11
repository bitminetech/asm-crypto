import Proofs.Ed25519Sub.ARM64Ambient
import Proofs.X25519SubStandard.FieldResult

namespace Crypto.X25519.Sub.Standard.ARM64

open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Poly1305.ARM64 (ScheduledExecution local_permissions)

abbrev Invocation := Crypto.Ed25519.Sub.ARM64.Standard.Invocation

structure Result {base : Address} (call : Invocation base) (out : Arm64.State) : Prop where
  native : Crypto.Ed25519.Sub.ARM64.Standard.Result call out
  field : FieldResult (Crypto.Ed25519.Sub.ARM64.Standard.inputs call.cpu).1.bytes (Crypto.Ed25519.Sub.ARM64.Standard.inputs call.cpu).2.bytes
    (Crypto.Ed25519.Sub.ARM64.readWords out.mem (Crypto.Ed25519.Sub.ARM64.Standard.resultAddr call.cpu)).bytes
  permissions : ∀ p, (Crypto.Ed25519.Sub.ARM64.Standard.subScope base call.cpu).protected p → out.mem.perm p = call.cpu.mem.perm p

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

abbrev shared : BorrowedNative := Crypto.Ed25519.Sub.ARM64.Standard.specification

/-- The assembler emits the same instruction sequence as the shared
    field-subtraction implementation. The X25519 native symbol has its own
    independent linked-image check and field reference. -/
def specification : BorrowedNative :=
  { shared with
    result := Result
    Profile := fun _ => shared.Event → Nat
    costed := fun call env weight trace out cost =>
      shared.scheduled call env trace out ∧ cost = traceCost weight trace
  }

namespace x25519_sub

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base call env
    obtain ⟨out, trace, run, steps, result, owned⟩ :=
      Crypto.Ed25519.Sub.ARM64.Standard.ed25519_fe_sub.equal.referenceAndSafety call env
    exact ⟨out, trace, run, steps,
      ⟨result, FieldResult.of_exact _ _ _ result.exactRepresentative, native_permissions run⟩, owned⟩
  · intro base a b envA envB same weight
    obtain ⟨left, right, trace, runA, runB⟩ :=
      Crypto.Ed25519.Sub.ARM64.Standard.ed25519_fe_sub.equal.publicControlAndAddresses a b envA envB same
    exact ⟨left, right, trace, traceCost weight trace, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end x25519_sub
end Crypto.X25519.Sub.Standard.ARM64
