import Proofs.BlsG1Compress.RISCVPaired

namespace Crypto.BlsG1Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

local notation "AffineSail" => Crypto.BlsG1Affine.RISCV64.SailPath

private def Allowed (authority : BorrowScope) (events : List (List Access)) : Prop :=
  ∀ e ∈ events, ∀ a ∈ e, CallAccess authority (memoryEvent a)

private theorem Allowed.append {authority : BorrowScope} {a b : List (List Access)}
    (first : Allowed authority a) (last : Allowed authority b) : Allowed authority (a ++ b) := by
  intro e found access ha
  exact (List.mem_append.mp found).elim (fun h => first e h access ha) (fun h => last e h access ha)

private theorem BytesNative.allowed {base : Addr} {c : Invocation base}
    {child : Crypto.BlsFpToBytes.RISCV64.StandardCall.Invocation (Callee.toBytes.base base)}
    {entry p q r s out : CPU} {a b d e f : List (List Access)}
    (path : BytesNative child entry a b d e f p q r s out) (ctx : Context c entry) :
    Allowed (scope base c.cpu) (Crypto.BlsFpToBytes.RISCV64.StandardCall.events a b d e f) :=
  let cp := ctx.advancePoly path.start
  let cq := cp.advancePoly path.before
  let cr := cq.advancePoly path.product
  let cs := cr.advancePoly path.after
  (Allowed.append (path.start.borrowed_accesses ctx.authority) (path.before.borrowed_accesses cp.authority)).append
    (path.product.borrowed_accesses cq.authority) |>.append (path.after.borrowed_accesses cr.authority) |>.append
      (path.finish.borrowed_accesses cs.authority)

private theorem SignNative.allowed {base : Addr} {c : Invocation base}
    {child : Crypto.BlsFpSignBit.RISCV64.StandardCall.Invocation (Callee.signBit.base base)}
    {entry p q r s out : CPU} {a b d e f : List (List Access)}
    (path : SignNative child entry a b d e f p q r s out) (ctx : Context c entry) :
    Allowed (scope base c.cpu) (Crypto.BlsFpSignBit.RISCV64.StandardCall.events a b d e f) :=
  let cp := ctx.advancePoly path.start
  let cq := cp.advancePoly path.before
  let cr := cq.advancePoly path.product
  let cs := cr.advancePoly path.after
  (Allowed.append (path.start.borrowed_accesses ctx.authority) (path.before.borrowed_accesses cp.authority)).append
    (path.product.borrowed_accesses cq.authority) |>.append (path.after.borrowed_accesses cr.authority) |>.append
      (path.finish.borrowed_accesses cs.authority)

theorem SerialPath.borrowed {base : Addr} {c : Invocation base} {events : Events} {aff bytes sign : CPU}
    (run : SerialPath c events aff bytes sign) : Allowed (scope base c.cpu) events.all := by
  have a₀ : Allowed (scope base c.cpu) events.head := run.head.borrowed_accesses c.permissions
  have a₁ : Allowed (scope base c.cpu) events.affine := by
    have legal := run.affine.borrowed
    rw [affineInvocation_scope] at legal
    exact legal
  have a₂ : Allowed (scope base c.cpu) events.callBytes := run.bytesCall.borrowed_accesses run.affineContext.authority
  have a₃ : Allowed (scope base c.cpu) events.bytes := by
    obtain ⟨a, b, d, e, f, p, q, r, s, same, path⟩ := run.bytesPath
    rw [same]
    exact path.allowed (bytes_call_context run.affineFacts run.affineContext)
  have a₄ : Allowed (scope base c.cpu) events.callSign := run.signCall.borrowed_accesses run.bytesContext.authority
  have a₅ : Allowed (scope base c.cpu) events.sign := by
    obtain ⟨a, b, d, e, f, p, q, r, s, same, path⟩ := run.signPath
    rw [same]
    exact path.allowed (sign_call_context run.bytesFacts run.bytesContext)
  have a₆ : Allowed (scope base c.cpu) events.tail := run.tail.borrowed_accesses run.signContext.authority
  exact (((((a₀.append a₁).append a₂).append a₃).append a₄).append a₅).append a₆

end Crypto.BlsG1Compress.RISCV64
