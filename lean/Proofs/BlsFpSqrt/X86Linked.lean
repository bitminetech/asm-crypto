import Proofs.X25519Invert.X86Platform
import Proofs.BlsFpSqrt.X86PowerGeometry
import Proofs.BlsFpSqrt.X86Wrapper
import Proofs.BlsFpPow.X86Equal

namespace Crypto.BlsFpSqrt.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess platformState)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

inductive Native {base : Val} (c : Invocation base) : Cpu → List Event → Cpu → Prop where
  | done (s : Cpu) : Native c s [] s
  | wrapper {s t out : Cpu} {front back : List Event}
      (execute : WrapperReplay base c.authority s front t) (rest : Native c t back out) :
      Native c s (front ++ back) out
  | power {s t out : Cpu} {front back : List Event}
      (execute : Crypto.BlsFpPow.X86_64.Native (powerAt base) (powerAuthority c) s front t)
      (rest : Native c t back out) : Native c s (front ++ back) out
  | product {s t out : Cpu} {front back : List Event} {authority : Authority}
      (rights : ScopedAuthority (scope base c.cpu) authority)
      (frameOnly : ∀ p, authority.writable p → (frame c.cpu).Contains p)
      (execute : Crypto.BlsFpMul.X86_64.Replay (multiplyAt base) authority s Crypto.BlsFpMul.X86_64.code front t)
      (rest : Native c t back out) : Native c s (front ++ back) out

theorem Native.append {base : Val} {c : Invocation base} {s t u : Cpu} {front back : List Event}
    (before : Native c s front t) (after : Native c t back u) : Native c s (front ++ back) u := by
  induction before with
  | done => exact after
  | wrapper execute _ ih => rw [List.append_assoc]; exact .wrapper execute (ih after)
  | power run _ ih => rw [List.append_assoc]; exact .power run (ih after)
  | product cap frameOnly run _ ih => rw [List.append_assoc]; exact .product cap frameOnly run (ih after)

inductive Scheduled {base : Val} (c : Invocation base) (env : Environment (scope base c.cpu)) :
    Nat → Cpu → List Event → Cpu → Prop where
  | done (tick : Nat) (s : Cpu) : Scheduled c env tick s [] s
  | wrapper {tick : Nat} {s t out : Cpu} {front back : List Event}
      (execute : WrapperSchedule base c.authority env tick s front t)
      (rest : Scheduled c env (tick + front.length) t back out) : Scheduled c env tick s (front ++ back) out
  | power {tick : Nat} {s t out : Cpu} {front back : List Event}
      (execute : Crypto.BlsFpPow.X86_64.LinkedSchedule (powerAt base) (powerAuthority c) env tick s front t)
      (rest : Scheduled c env (tick + front.length) t back out) : Scheduled c env tick s (front ++ back) out
  | product {tick : Nat} {s t out : Cpu} {front back : List Event} {authority : Authority}
      (execute : Crypto.BlsFpMul.X86_64.ScheduledExecution (multiplyAt base) authority env tick s front t)
      (rest : Scheduled c env (tick + front.length) t back out) : Scheduled c env tick s (front ++ back) out

theorem code_held {base : Val} (c : Invocation base) (i : Image) (j : Nat)
    (fits : j < byteLength (instructions i)) :
    (scope base c.cpu).protected (imageBase base i + BitVec.ofNat 64 j) :=
  .inl (.inl ⟨i, caller_region_contains_offset (codeArea base i) (c.codeValid i) j fits⟩)

theorem Native.scheduled {base : Val} {c : Invocation base} {s out : Cpu} {events : List Event}
    (path : Native c s events out) (env : Environment (scope base c.cpu)) (tick : Nat)
    (m : Mem) (same : KeepsBorrowed (scope base c.cpu) s.mem.read m.read) :
    ∃ memory, Scheduled c env tick {s with mem := m} events {out with mem := memory} ∧
      KeepsBorrowed (scope base c.cpu) out.mem.read memory.read := by
  induction path generalizing tick m with
  | done => exact ⟨m, .done _ _, same⟩
  | @wrapper s t out front back first rest ih =>
    obtain ⟨middle, began, holds⟩ := first.scheduled env c.permissions (code_held c .sqrt) tick m same
    obtain ⟨final, finish, held⟩ := ih (tick + front.length) middle holds
    exact ⟨final, .wrapper began finish, held⟩
  | @power s t out front back first rest ih =>
    have callee : ∀ j < byteLength Crypto.BlsFpMul.x86Instructions,
        (scope base c.cpu).protected (Crypto.BlsFpPow.X86_64.calleeBase (powerAt base) + BitVec.ofNat 64 j) := by
      rw [product_base]
      exact code_held c .multiply
    obtain ⟨middle, began, holds⟩ :=
      first.scheduled env (child_authority_parent c) (code_held c .power) callee tick m same
    obtain ⟨final, finish, held⟩ := ih (tick + front.length) middle holds
    exact ⟨final, .power began finish, held⟩
  | @product s t out front back auth cap _ first rest ih =>
    obtain ⟨middle, began, holds⟩ := first.scheduled env cap (code_held c .multiply) tick m same
    obtain ⟨final, finish, held⟩ := ih (tick + front.length) middle holds
    exact ⟨final, .product began finish, held⟩

theorem Native.borrowed {base : Val} {c : Invocation base} {s out : Cpu} {events : List Event}
    (path : Native c s events out) :
    ∀ e ∈ events, CallAccess (scope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction path with
  | done => simp
  | wrapper began rest ih =>
    intro e found
    rcases List.mem_append.mp found with before | after
    · exact began.borrowed c.permissions e before
    · exact ih e after
  | power began rest ih =>
    intro e found
    rcases List.mem_append.mp found with before | after
    · exact began.borrowed (child_authority_parent c) e before
    · exact ih e after
  | product rights _ began rest ih =>
    intro e found
    rcases List.mem_append.mp found with before | after
    · exact began.borrowed_accesses rights e before
    · exact ih e after

private theorem wrapper_platform {base : Val} {a : Authority} {s t : Cpu} {events : List Event}
    (walk : WrapperReplay base a s events t) : platformState t = platformState s := by
  induction walk with
  | nil => rfl
  | @step s t op events data running code form observed grants tail ih =>
    cases form with
    | ordinary allowed => exact ih.trans (Crypto.X25519.Invert.X86_64.linked_platform allowed s running)

theorem Native.platform {base : Val} {c : Invocation base} {s t : Cpu} {events : List Event}
    (path : Native c s events t) : platformState t = platformState s := by
  induction path with
  | done => rfl
  | wrapper first rest ih => exact ih.trans (wrapper_platform first)
  | power first rest ih => exact ih.trans first.platform
  | product rights _ first rest ih => exact ih.trans first.platform

end Crypto.BlsFpSqrt.X86_64
