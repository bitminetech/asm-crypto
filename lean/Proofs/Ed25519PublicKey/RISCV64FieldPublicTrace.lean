import Proofs.Ed25519PublicKey.RISCV64FieldSail
import Proofs.Poly1305.RISCV64TraceFlow

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (Op execute PublicFlow publicPath public_path observations)
open Crypto.SHA512Block.RISCV64 (SegmentAccess)

def fieldPublicRegisters : List Reg := [1, 2, 10, 11, 12]

theorem observePoly_eq (code : List Op) (s : CPU) :
    observePolyCode code s = observations code s := by
  induction code generalizing s with
  | nil => rfl
  | cons op tail ih =>
    exact congrArg (List.cons (op.accesses s)) (ih (op.step s))

set_option maxRecDepth 32768 in
private theorem field_publicFlow (op : FieldOperation) :
    (publicPath op.program fieldPublicRegisters).isSome = true := by cases op <;> decide +kernel

theorem field_sailTracePublic_count {s t : CPU} {a b : BorrowScope} (op : FieldOperation)
    (first : SegmentAccess op.image op.program s (execute op.program s))
    (second : SegmentAccess op.image op.program t (execute op.program t))
    (rightsS : ScopedPermissions a s.mem) (rightsT : ScopedPermissions b t.mem)
    (same : PublicFlow fieldPublicRegisters s t) :
    ∃ events, BorrowedSailTrace a.protected s events (execute op.program s) ∧
      BorrowedSailTrace b.protected t events (execute op.program t) ∧
      (execute op.program s).pc = (execute op.program t).pc ∧ events.length = op.program.length := by
  obtain ⟨_, shape⟩ := Option.isSome_iff_exists.mp (field_publicFlow op)
  obtain ⟨obs, out⟩ := public_path shape same
  have trace := (observePoly_eq op.program s).trans (obs.trans (observePoly_eq op.program t).symm)
  exact ⟨_, field_borrowedObserved op s first rightsS,
    trace.symm ▸ field_borrowedObserved op t second rightsT, out.pc, observePolyCode_length _ _⟩

set_option maxRecDepth 8192 in
theorem field_sailTracePublic {s t : CPU} {a b : BorrowScope} (op : FieldOperation)
    (first : SegmentAccess op.image op.program s (execute op.program s))
    (second : SegmentAccess op.image op.program t (execute op.program t))
    (rightsS : ScopedPermissions a s.mem) (rightsT : ScopedPermissions b t.mem)
    (same : PublicFlow fieldPublicRegisters s t) :
    ∃ events, BorrowedSailTrace a.protected s events (execute op.program s) ∧
      BorrowedSailTrace b.protected t events (execute op.program t) ∧
      (execute op.program s).pc = (execute op.program t).pc := by
  obtain ⟨es, a', b', pc, _⟩ := field_sailTracePublic_count op first second rightsS rightsT same
  exact ⟨es, a', b', pc⟩

end Crypto.Ed25519.PublicKey.RISCV64
