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
    {child : Crypto.BlsFpToBytes.RISCV64.Invocation (Callee.toBytes.base base)}
    {entry p q r s out : CPU} {a b d e f : List (List Access)}
    (path : BytesNative child entry a b d e f p q r s out) (ctx : Context c entry) :
    Allowed (scope base c.cpu) (Crypto.BlsFpToBytes.RISCV64.events a b d e f) :=
  let cp := ctx.advancePoly path.start
  let cq := cp.advancePoly path.before
  let cr := cq.advancePoly path.product
  let cs := cr.advancePoly path.after
  (Allowed.append (path.start.borrowed_accesses ctx.authority) (path.before.borrowed_accesses cp.authority)).append
    (path.product.borrowed_accesses cq.authority) |>.append (path.after.borrowed_accesses cr.authority) |>.append
      (path.finish.borrowed_accesses cs.authority)

private theorem SignNative.allowed {base : Addr} {c : Invocation base}
    {child : Crypto.BlsFpSignBit.RISCV64.Invocation (Callee.signBit.base base)}
    {entry p q r s out : CPU} {a b d e f : List (List Access)}
    (path : SignNative child entry a b d e f p q r s out) (ctx : Context c entry) :
    Allowed (scope base c.cpu) (Crypto.BlsFpSignBit.RISCV64.events a b d e f) :=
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

def SailExecution {base : Addr} {c : Invocation base} (env : c.Environment) (events : List (List Access)) (out : CPU) : Prop :=
  ∃ (e : Events) (m₁ m₂ m₃ m₄ m₅ m₆ final : Machine) (s₁ s₂ s₃ s₄ s₅ s₆ : CPU),
    SailRun env.schedule 0 env.machine c.cpu e.head m₁ s₁ ∧
    AffineSail env.schedule (Callee.affine.base base) e.head.length m₁ s₁ e.affine m₂ s₂ ∧
    SailRun env.schedule (e.head.length + e.affine.length) m₂ s₂ e.callBytes m₃ s₃ ∧
    PolySailRun env.schedule (e.head.length + e.affine.length + e.callBytes.length) m₃ s₃ e.bytes m₄ s₄ ∧
    SailRun env.schedule (e.head.length + e.affine.length + e.callBytes.length + e.bytes.length) m₄ s₄ e.callSign m₅ s₅ ∧
    PolySailRun env.schedule (e.head.length + e.affine.length + e.callBytes.length + e.bytes.length + e.callSign.length)
      m₅ s₅ e.sign m₆ s₆ ∧
    SailRun env.schedule (e.head.length + e.affine.length + e.callBytes.length + e.bytes.length + e.callSign.length + e.sign.length)
      m₆ s₆ e.tail final out ∧ StateAgrees final out ∧ SystemRegistersAgree env.machine final ∧ events = e.all

private theorem transport {base : Addr} (c : Invocation base) {s t : CPU} (result : Result c s)
    (same : BorrowAgreement (scope base c.cpu).protected s t) : Result c t := by
  have reg (r : Reg) : t.reg r = s.reg r := by simp only [CPU.reg, same.registers]
  have bytes : readLimbs t.mem (output c.cpu).base = readLimbs s.mem (output c.cpu).base := by
    apply Crypto.BlsFp2Mul.read_field_agree _ c.outputWindow.extent
    exact fun p hit => (same.memory p (.inr (.inl hit))).symm
  exact ⟨(congrArg Crypto.BlsFpNeg.Words.bytes bytes).trans result.bytes, (reg _).trans result.status,
    same.pc.symm.trans result.pc, (reg _).trans result.stack, fun i => (reg _).trans (result.saved i),
    fun r h => (reg r).trans (result.fixed r h), fun p inside away =>
      (same.memory p inside).symm.trans (result.frame p inside away)⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5500000 in
theorem realize {base : Addr} (c : Invocation base) (env : c.Environment) {e : Events} {aff bytes sign : CPU}
    (run : SerialPath c e aff bytes sign) : ∃ out, SailExecution env e.all out ∧ Result c out := by
  obtain ⟨m₁, s₁, front, ok₁, sys₁, related₁⟩ := wrapper_retire run.head (context_initial c) env 0
    (BorrowAgreement.refl _ _) env.board env.initial
  obtain ⟨m₂, s₂, core, ok₂, sys₂, related₂⟩ := affine_retire c run.affine env e.head.length
    related₁ (env.board.of_system sys₁) ok₁
  have stable₂ := sys₁.trans sys₂
  obtain ⟨m₃, s₃, forward, ok₃, sys₃, related₃⟩ := wrapper_retire run.bytesCall run.affineContext env
    (e.head.length + e.affine.length) related₂ (env.board.of_system stable₂) ok₂
  have stable₃ := stable₂.trans sys₃
  obtain ⟨a, b, d, f, g, p, q, r, s, equalBytes, pathBytes⟩ := run.bytesPath
  obtain ⟨m₄, s₄, encode, ok₄, sys₄, related₄⟩ := pathBytes.retire
    (bytes_call_context run.affineFacts run.affineContext) env (e.head.length + e.affine.length + e.callBytes.length)
    related₃ (env.board.of_system stable₃) ok₃
  have stable₄ := stable₃.trans sys₄
  obtain ⟨m₅, s₅, next, ok₅, sys₅, related₅⟩ := wrapper_retire run.signCall run.bytesContext env
    (e.head.length + e.affine.length + e.callBytes.length + e.bytes.length) related₄ (env.board.of_system stable₄) ok₄
  have stable₅ := stable₄.trans sys₅
  obtain ⟨a, b, d, f, g, p, q, r, s, equalSign, pathSign⟩ := run.signPath
  obtain ⟨m₆, s₆, select, ok₆, sys₆, related₆⟩ := pathSign.retire
    (sign_call_context run.bytesFacts run.bytesContext) env
    (e.head.length + e.affine.length + e.callBytes.length + e.bytes.length + e.callSign.length)
    related₅ (env.board.of_system stable₅) ok₅
  have stable₆ := stable₅.trans sys₆
  obtain ⟨final, out, leave, ok, stable, done⟩ := wrapper_retire run.tail run.signContext env
    (e.head.length + e.affine.length + e.callBytes.length + e.bytes.length + e.callSign.length + e.sign.length)
    related₆ (env.board.of_system stable₆) ok₆
  rw [← equalBytes] at encode
  rw [← equalSign] at select
  exact ⟨out, ⟨e, m₁, m₂, m₃, m₄, m₅, m₆, final, s₁, s₂, s₃, s₄, s₅, s₆,
    front, core, forward, encode, next, select, leave, ok, stable₆.trans stable, rfl⟩, transport c run.result done⟩

end Crypto.BlsG1Compress.RISCV64
