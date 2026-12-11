import Proofs.Ed25519Sub.RISCV64Ambient
import Proofs.X25519SubStandard.FieldResult

namespace Crypto.X25519.Sub.Standard.RISCV64

open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.RISCV64 (Addr CPU MemorySchedule)
open Crypto.Poly1305.RISCV64 (ScheduledExecution Op)

abbrev Invocation := Crypto.Ed25519.Sub.RISCV64.Standard.Invocation

structure Result {base : Addr} (call : Invocation base) (out : Crypto.RISCV64.CPU × Crypto.RISCV64.SailPort.Machine) : Prop where
  native : Crypto.Ed25519.Sub.RISCV64.Standard.Result call out.1
  field : FieldResult (Crypto.Ed25519.Sub.RISCV64.Standard.inputA call.cpu).bytes (Crypto.Ed25519.Sub.RISCV64.Standard.inputB call.cpu).bytes
    (Crypto.X25519.Add.RISCV64.memoryWords out.1 (Crypto.Ed25519.Sub.RISCV64.Standard.resultAddr call.cpu)).bytes
  permissions : ∀ p, (Crypto.Ed25519.Sub.RISCV64.Standard.callScope base call.cpu).protected p → out.1.mem.perm p = call.cpu.mem.perm p

private theorem native_permissions {bytes : List (Array UInt8)} {base : Addr} {P : Addr → Prop}
    {env : MemorySchedule P} {tick start ops trace out} (run : ScheduledExecution bytes base env tick start ops trace out) :
    ∀ p, P p → out.mem.perm p = start.mem.perm p := by
  induction run with
  | nil => exact fun _ _ => rfl
  | @step tick s out op ops trace fetched granted tail ih =>
    intro p held
    have keeps := env.preserves tick s p held
    exact (ih p held).trans ((op.permissions (s.write (env.advance tick s)) p).trans
      (by
        change (env.advance tick s).perm p = s.mem.perm p
        simp only [Arm64.Memory.perm, keeps]))

abbrev shared : BorrowedNative := Crypto.Ed25519.Sub.RISCV64.Standard.sailTransfer.specification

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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base call env
    obtain ⟨out, trace, run, steps, result, owned⟩ :=
      Crypto.Ed25519.Sub.RISCV64.Standard.ed25519_fe_sub.equal.referenceAndSafety call env
    exact ⟨out, trace, run, steps,
      ⟨result, FieldResult.of_exact _ _ _ result.exactRepresentative, native_permissions run.1⟩, owned⟩
  · intro base a b envA envB same weight
    obtain ⟨left, right, trace, runA, runB⟩ :=
      Crypto.Ed25519.Sub.RISCV64.Standard.ed25519_fe_sub.equal.publicControlAndAddresses a b envA envB same
    exact ⟨left, right, trace, traceCost weight trace, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end x25519_sub
end Crypto.X25519.Sub.Standard.RISCV64
