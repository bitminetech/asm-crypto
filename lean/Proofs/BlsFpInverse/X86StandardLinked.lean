import Proofs.X25519Invert.X86Platform
import Proofs.BlsFpInverse.X86StandardPowerGeometry
import Proofs.BlsFpInverse.X86StandardWrapper
import Proofs.BlsFpPow.X86StandardEqual
import Proofs.BlsFpPow.X86ADXEqual

namespace Crypto.BlsFpInverse.X86_64.Standard

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess platformState)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

inductive Native {fast : Bool} {base : Val} (c : Invocation fast base) : Cpu → List Event → Cpu → Prop where
  | done (s : Cpu) : Native c s [] s
  | wrapper {s t out : Cpu} {front back : List Event}
      (execute : WrapperReplay fast base c.authority s front t) (rest : Native c t back out) :
      Native c s (front ++ back) out
  | power {s t out : Cpu} {front back : List Event}
      (execute : Crypto.BlsFpPow.X86_64.Standard.Native fast (powAt fast base) (powerAuthority c) s front t)
      (rest : Native c t back out) : Native c s (front ++ back) out

theorem Native.append {fast : Bool} {base : Val} {c : Invocation fast base} {s t u : Cpu} {front back : List Event}
    (before : Native c s front t) (after : Native c t back u) : Native c s (front ++ back) u := by
  induction before with
  | done => exact after
  | wrapper execute _ ih => rw [List.append_assoc]; exact .wrapper execute (ih after)
  | power run _ ih => rw [List.append_assoc]; exact .power run (ih after)

inductive Scheduled {fast : Bool} {base : Val} (c : Invocation fast base) (env : Environment (scope fast base c.cpu)) :
    Nat → Cpu → List Event → Cpu → Prop where
  | done (tick : Nat) (s : Cpu) : Scheduled c env tick s [] s
  | wrapper {tick : Nat} {s t out : Cpu} {front back : List Event}
      (execute : WrapperSchedule fast base c.authority env tick s front t)
      (rest : Scheduled c env (tick + front.length) t back out) : Scheduled c env tick s (front ++ back) out
  | power {tick : Nat} {s t out : Cpu} {front back : List Event}
      (execute : Crypto.BlsFpPow.X86_64.Standard.LinkedSchedule fast (powAt fast base) (powerAuthority c) env tick s front t)
      (rest : Scheduled c env (tick + front.length) t back out) : Scheduled c env tick s (front ++ back) out

theorem code_held {fast : Bool} {base : Val} (c : Invocation fast base) (i : Image) (j : Nat)
    (fits : j < byteLength (imageInstructions fast i)) :
    (scope fast base c.cpu).protected (imageBase fast base i + BitVec.ofNat 64 j) :=
  .inl (.inl ⟨i, caller_region_contains_offset (codeArea fast base i) (c.codeValid i) j fits⟩)

theorem Native.scheduled {fast : Bool} {base : Val} {c : Invocation fast base} {s out : Cpu} {events : List Event}
    (path : Native c s events out) (env : Environment (scope fast base c.cpu)) (tick : Nat)
    (m : Mem) (same : KeepsBorrowed (scope fast base c.cpu) s.mem.read m.read) :
    ∃ memory, Scheduled c env tick {s with mem := m} events {out with mem := memory} ∧
      KeepsBorrowed (scope fast base c.cpu) out.mem.read memory.read := by
  induction path generalizing tick m with
  | done => exact ⟨m, .done _ _, same⟩
  | @wrapper s t out front back first rest ih =>
    obtain ⟨middle, began, holds⟩ := first.scheduled env c.permissions (code_held c .inverse) tick m same
    obtain ⟨final, finish, held⟩ := ih (tick + front.length) middle holds
    exact ⟨final, .wrapper began finish, held⟩
  | @power s t out front back first rest ih =>
    have baselineCode : fast = false → ∀ j < byteLength Crypto.BlsFpMul.Standard.x86Instructions,
        (scope fast base c.cpu).protected (Crypto.BlsFpPow.X86_64.Standard.calleeBase false (powAt fast base) + BitVec.ofNat 64 j) := by
      intro profile
      subst fast
      rw [product_base]
      exact code_held c .multiply
    have adxCode : fast = true → ∀ j < byteLength Crypto.BlsFpMul.Standard.x86ADXInstructions,
        (scope fast base c.cpu).protected (Crypto.BlsFpPow.X86_64.Standard.calleeBase true (powAt fast base) + BitVec.ofNat 64 j) := by
      intro profile
      subst fast
      rw [product_base]
      exact code_held c .multiply
    obtain ⟨middle, began, holds⟩ := first.scheduled env (child_authority_parent c) (code_held c .power) baselineCode adxCode tick m same
    obtain ⟨final, finish, held⟩ := ih (tick + front.length) middle holds
    exact ⟨final, .power began finish, held⟩

theorem Native.borrowed {fast : Bool} {base : Val} {c : Invocation fast base} {s out : Cpu} {events : List Event}
    (path : Native c s events out) :
    ∀ e ∈ events, CallAccess (scope fast base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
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

private theorem wrapper_platform {fast : Bool} {base : Val} {a : Authority} {s t : Cpu} {events : List Event}
    (walk : WrapperReplay fast base a s events t) : platformState t = platformState s := by
  induction walk with
  | nil => rfl
  | @step s t op events data running code form observed grants tail ih =>
    cases form with
    | ordinary allowed => exact ih.trans (Crypto.X25519.Invert.X86_64.linked_platform allowed s running)
    | idle same =>
      subst op
      rw [show nop = ⟨.nop none, 1⟩ from rfl, step_nop none (by simp [Live, Cpu.stopped, running]) rfl] at ih
      exact ih

theorem Native.platform {fast : Bool} {base : Val} {c : Invocation fast base} {s t : Cpu} {events : List Event}
    (path : Native c s events t) : platformState t = platformState s := by
  induction path with
  | done => rfl
  | wrapper first rest ih => exact ih.trans (wrapper_platform first)
  | power first rest ih => exact ih.trans first.platform

end Crypto.BlsFpInverse.X86_64.Standard
