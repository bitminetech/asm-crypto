import Proofs.BlsFpPow.X86StandardWrapper
import Proofs.BlsFpMul.X86StandardReplay
import Proofs.BlsFpMul.X86ADXReplay

namespace Crypto.BlsFpPow.X86_64.Standard
open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event ReportedAccess)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)

inductive Native : Bool → Val → Authority → Cpu → List Event → Cpu → Prop where
  | done (accelerated : Bool) (base : Val) (a : Authority) (s : Cpu) : Native accelerated base a s [] s
  | wrapper {accelerated base a s t out segment rest}
      (steps : WrapperReplay accelerated base a s segment t) (tail : Native accelerated base a t rest out) :
      Native accelerated base a s (segment ++ rest) out
  | baseline {base a s t out segment rest}
      (steps : Crypto.BlsFpMul.X86_64.StandardCall.Replay (calleeBase false base) a s
        Crypto.BlsFpMul.X86_64.StandardCall.stagedCode segment t)
      (tail : Native false base a t rest out) : Native false base a s (segment ++ rest) out
  | accelerated {base a s t out segment rest}
      (steps : Crypto.BlsFpMul.X86_64.ADX.Replay (calleeBase true base) a s
        Crypto.BlsFpMul.X86_64.ADX.stagedCode segment t)
      (tail : Native true base a t rest out) : Native true base a s (segment ++ rest) out

theorem Native.append {accelerated : Bool} {base : Val} {a : Authority} {s t out : Cpu} {head tail : List Event}
    (before : Native accelerated base a s head t) (after : Native accelerated base a t tail out) :
    Native accelerated base a s (head ++ tail) out := by
  induction before with
  | done => exact after
  | wrapper steps _ ih => rw [List.append_assoc]; exact .wrapper steps (ih after)
  | baseline steps _ ih => rw [List.append_assoc]; exact .baseline steps (ih after)
  | accelerated steps _ ih => rw [List.append_assoc]; exact .accelerated steps (ih after)

theorem Native.borrowed {accelerated : Bool} {base : Val} {a : Authority} {s t : Cpu} {events : List Event}
    (run : Native accelerated base a s events t) {scope : BorrowScope} (rights : ScopedAuthority scope a) :
    ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction run with
  | done => simp
  | wrapper steps _ ih =>
    intro e found
    rcases List.mem_append.mp found with here | later
    · exact steps.borrowed rights e here
    · exact ih rights e later
  | baseline steps _ ih =>
    intro e found
    rcases List.mem_append.mp found with here | later
    · exact steps.borrowed_accesses rights e here
    · exact ih rights e later
  | accelerated steps _ ih =>
    intro e found
    rcases List.mem_append.mp found with here | later
    · exact steps.borrowed_accesses rights e here
    · exact ih rights e later

inductive LinkedSchedule (accelerated : Bool) (base : Val) (a : Authority) {scope : BorrowScope} (env : Environment scope) :
    Nat → Cpu → List Event → Cpu → Prop where
  | done (tick : Nat) (s : Cpu) : LinkedSchedule accelerated base a env tick s [] s
  | wrapper {tick s t out segment rest}
      (steps : WrapperSchedule accelerated base a env tick s segment t)
      (tail : LinkedSchedule accelerated base a env (tick + segment.length) t rest out) :
      LinkedSchedule accelerated base a env tick s (segment ++ rest) out
  | baseline {tick s t out segment rest}
      (profile : accelerated = false)
      (steps : Crypto.BlsFpMul.X86_64.StandardCall.ScheduledExecution (calleeBase false base) a env tick s segment t)
      (tail : LinkedSchedule accelerated base a env (tick + segment.length) t rest out) :
      LinkedSchedule accelerated base a env tick s (segment ++ rest) out
  | accelerated {tick s t out segment rest}
      (profile : accelerated = true)
      (steps : Crypto.BlsFpMul.X86_64.ADX.ScheduledExecution (calleeBase true base) a env tick s segment t)
      (tail : LinkedSchedule accelerated base a env (tick + segment.length) t rest out) :
      LinkedSchedule accelerated base a env tick s (segment ++ rest) out

theorem Native.scheduled {accelerated : Bool} {base : Val} {a : Authority} {s t : Cpu} {events : List Event}
    (run : Native accelerated base a s events t) {scope : BorrowScope} (env : Environment scope)
    (rights : ScopedAuthority scope a)
    (wrapperCode : ∀ j < byteLength (instructions accelerated), scope.protected (base + BitVec.ofNat 64 j))
    (baselineCode : accelerated = false → ∀ j < byteLength Crypto.BlsFpMul.Standard.x86Instructions,
      scope.protected (calleeBase false base + BitVec.ofNat 64 j))
    (adxCode : accelerated = true → ∀ j < byteLength Crypto.BlsFpMul.Standard.x86ADXInstructions,
      scope.protected (calleeBase true base + BitVec.ofNat 64 j))
    (tick : Nat) (m : Mem) (same : KeepsBorrowed scope s.mem.read m.read) :
    ∃ out, LinkedSchedule accelerated base a env tick {s with mem := m} events {t with mem := out} ∧
      KeepsBorrowed scope t.mem.read out.read := by
  induction run generalizing tick m with
  | done => exact ⟨m, .done _ _, same⟩
  | @wrapper accelerated base a s t out segment rest steps tail ih =>
    obtain ⟨middle, walked, held⟩ := steps.scheduled env rights wrapperCode tick m same
    obtain ⟨last, finishing, final⟩ := ih rights wrapperCode baselineCode adxCode (tick + segment.length) middle held
    exact ⟨last, .wrapper walked finishing, final⟩
  | @baseline base a s t out segment rest steps tail ih =>
    obtain ⟨middle, walked, held⟩ := steps.scheduled env rights (baselineCode rfl) tick m same
    obtain ⟨last, finishing, final⟩ := ih rights wrapperCode baselineCode adxCode (tick + segment.length) middle held
    exact ⟨last, .baseline rfl walked finishing, final⟩
  | @accelerated base a s t out segment rest steps tail ih =>
    obtain ⟨middle, walked, held⟩ := steps.scheduled env rights (adxCode rfl) tick m same
    obtain ⟨last, finishing, final⟩ := ih rights wrapperCode baselineCode adxCode (tick + segment.length) middle held
    exact ⟨last, .accelerated rfl walked finishing, final⟩

theorem call_replay {accelerated : Bool} {base : Val} {a : Authority} {s : Cpu} (site : Site)
    (pc : s.rip = callAddress base site) (active : s.ms = none) (target : canonical (calleeBase accelerated base) = true)
    (code : Crypto.X86_64.FieldReplay.loaded (instructions accelerated) base s)
    (grants : Crypto.HMACSHA256.X86_64.PermittedAccesses a s (call accelerated site)
      [⟨true, innerStack s, 8⟩]) :
    WrapperReplay accelerated base a s [callEvents accelerated site s] (entryState accelerated base site s) := by
  have access : Crypto.BlsFpPow.X86_64.accesses s (call accelerated site) = some [⟨true, innerStack s, 8⟩] := rfl
  have run : WrapperReplay accelerated base a s [callEvents accelerated site s] (X86.step (call accelerated site) s) :=
    .step active (fetch_call accelerated site pc code) (.ordinary (call_form accelerated site)) access grants (.nil _)
  simpa only [call_effect accelerated site pc active target] using run

end Crypto.BlsFpPow.X86_64.Standard
