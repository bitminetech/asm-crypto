import Proofs.BlsFpSqrt.X86Paired

namespace Crypto.BlsFpSqrt.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)

private def stackAuthority {base : Val} (c : Invocation base) : Authority :=
  { c.authority with writable := fun p => c.authority.writable p ∧ (frame c.cpu).Contains p }

private theorem stack_readable {base : Val} {c : Invocation base} {r : Region}
    (original : Crypto.BlsFpMul.X86_64.Readable r c.authority) :
    Crypto.BlsFpMul.X86_64.Readable r (stackAuthority c) :=
  ⟨original.extent, original.read⟩

private def failedInvocation {base : Val} (c : Invocation base) (failure : accepted c.cpu = false) :
    Invocation base :=
  { c with
  authority := stackAuthority c
  input := stack_readable c.input
  returnSlot := stack_readable c.returnSlot
  literal := stack_readable c.literal
  montgomeryOne := stack_readable c.montgomeryOne
  constants := stack_readable c.constants
  codeRights i := ⟨(c.codeRights i).code, fun p h write => (c.codeRights i).separate p h write.1⟩
  stackWrite p h := ⟨(c.stackWrite p h).1, (c.stackWrite p h).2, h⟩
  outputWrite _ h _ := by rw [failure] at h; contradiction
  permissions := ⟨c.permissions.read, fun _ h => c.permissions.write _ h.1, c.permissions.exec⟩
  }

private def stackScope (base : Val) (s : Cpu) : BorrowScope :=
  ⟨(scope base s).protected, (frame s).Contains⟩

private theorem stack_scoped {base : Val} {c : Invocation base} {a : Authority}
    (original : ScopedAuthority (scope base c.cpu) a)
    (writes : ∀ p, a.writable p → (frame c.cpu).Contains p) :
    ScopedAuthority (stackScope base c.cpu) a :=
  ⟨fun p h => .inl (original.read p h), writes, fun p h => .inl (original.exec p h)⟩

private theorem stack_events {base : Val} {c : Invocation base} {s t : Cpu} {events : List Event}
    (writeScope : ∀ p, c.authority.writable p → (frame c.cpu).Contains p)
    (path : Native c s events t) :
    ∀ e ∈ events, CallAccess (stackScope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction path with
  | done => simp
  | wrapper first rest ih =>
    intro e belongs
    rcases List.mem_append.mp belongs with began | later
    · exact first.borrowed (stack_scoped c.permissions writeScope) e began
    · exact ih e later
  | power first rest ih =>
    intro e belongs
    rcases List.mem_append.mp belongs with began | later
    · exact first.borrowed (stack_scoped (child_authority_parent c) (fun p h => child_write_in_frame c p h.2)) e began
    · exact ih e later
  | product grants bounded first rest ih =>
    intro e belongs
    rcases List.mem_append.mp belongs with began | later
    · exact first.borrowed_accesses (stack_scoped grants bounded) e began
    · exact ih e later

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem failure_paired {base : Val} (c : Invocation base) (failure : accepted c.cpu = false) :
    ∃ out events, Native c c.cpu events out ∧ SerialResult c out ∧ events.length ≤ instructionBound ∧
      ∀ e ∈ events, ∀ p, (outputArea c.cpu).Contains p → ¬(ReportedAccess e.1 e.2.1 e.2.2).writes p := by
  let shadow := failedInvocation c failure
  have same : SamePublic c shadow := ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨out, outShadow, events, bound, path, shadowPath, value, _⟩ := paired (c := c) (d := shadow) same
  refine ⟨out, events, path, value, bound, ?_⟩
  intro e member p output stores
  have bounded := stack_events (c := shadow) (fun _ h => h.2) shadowPath e member
  exact c.stackOutput p ⟨bounded.2.1 p stores, output⟩

end Crypto.BlsFpSqrt.X86_64
