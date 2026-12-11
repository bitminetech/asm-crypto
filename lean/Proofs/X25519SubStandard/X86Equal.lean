import Proofs.Ed25519Sub.X86Ambient
import Proofs.X25519SubStandard.FieldResult

namespace Crypto.X25519.Sub.Standard.X86_64

open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open X86

abbrev Invocation := Crypto.Ed25519.Sub.X86_64.Standard.Invocation

structure Result {base : Val} (call : Invocation base) (out : X86.Cpu) : Prop where
  native : Crypto.Ed25519.Sub.X86_64.Standard.Result call out
  field : FieldResult (Crypto.Ed25519.Sub.X86_64.Standard.inputA call.cpu).bytes (Crypto.Ed25519.Sub.X86_64.Standard.inputB call.cpu).bytes
    (Crypto.X25519.Add.X86_64.memoryWords out (Crypto.Ed25519.Sub.X86_64.resultAddr call.cpu)).bytes

abbrev shared : BorrowedNative := Crypto.Ed25519.Sub.X86_64.Standard.specification

/-- The assembler emits the same instruction sequence as the shared
    field-subtraction implementation. The X25519 native symbol has its own
    independent linked-image check and field reference. -/
def specification : BorrowedNative :=
  { shared with
    result := Result
    Profile := fun _ => shared.Event → Nat
    costed := fun call env weight trace out cost =>
      shared.scheduled call env trace out ∧ cost = traceCost weight trace
    samePublic a b := shared.samePublic a b ∧
      a.cpu.mem.readSize .q (Crypto.Ed25519.Sub.X86_64.stackAddr a.cpu) =
        b.cpu.mem.readSize .q (Crypto.Ed25519.Sub.X86_64.stackAddr b.cpu)
  }

namespace x25519_sub

def requirements : Stateless.Requirements := specification.requirements

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base call env
    obtain ⟨out, trace, run, steps, result, owned⟩ :=
      Crypto.Ed25519.Sub.X86_64.Standard.ed25519_fe_sub.equal.referenceAndSafety call env
    exact ⟨out, trace, run, steps,
      ⟨result, FieldResult.of_exact _ _ _ result.exactRepresentative⟩, owned⟩
  · intro base a b envA envB same weight
    obtain ⟨left, right, trace, runA, runB⟩ :=
      Crypto.Ed25519.Sub.X86_64.Standard.ed25519_fe_sub.equal.publicControlAndAddresses a b envA envB same.1
    exact ⟨left, right, trace, traceCost weight trace, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end x25519_sub
end Crypto.X25519.Sub.Standard.X86_64
