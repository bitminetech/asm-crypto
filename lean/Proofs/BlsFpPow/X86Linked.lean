import Proofs.BlsFpPow.X86Wrapper

namespace Crypto.BlsFpPow.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Environment Event ReportedAccess)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority)
open Crypto.ARM64.Imported (address_delta)
open Crypto.X86_64.FieldReplay (fetch loaded)
open Crypto.Keccak256 (byteLength)

inductive Native (base : Val) (a : Authority) : Cpu → List Event → Cpu → Prop where
  | done (s : Cpu) : Native base a s [] s
  | wrapper {s t out : Cpu} {segment rest : List Event}
      (steps : WrapperReplay base a s segment t) (tail : Native base a t rest out) :
      Native base a s (segment ++ rest) out
  | product {s t out : Cpu} {segment rest : List Event}
      (steps : Crypto.BlsFpMul.X86_64.Replay (calleeBase base) a s Crypto.BlsFpMul.X86_64.code segment t)
      (tail : Native base a t rest out) : Native base a s (segment ++ rest) out

theorem Native.append {base : Val} {a : Authority} {s t out : Cpu} {head tail : List Event}
    (before : Native base a s head t) (after : Native base a t tail out) :
    Native base a s (head ++ tail) out := by
  induction before with
  | done => exact after
  | wrapper steps _ ih => rw [List.append_assoc]; exact .wrapper steps (ih after)
  | product steps _ ih => rw [List.append_assoc]; exact .product steps (ih after)

theorem Native.borrowed {base : Val} {a : Authority} {s t : Cpu} {events : List Event}
    (run : Native base a s events t) {scope : BorrowScope} (rights : ScopedAuthority scope a) :
    ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction run with
  | done => simp
  | wrapper steps _ ih =>
    intro e found
    rcases List.mem_append.mp found with here | later
    · exact steps.borrowed rights e here
    · exact ih e later
  | product steps _ ih =>
    intro e found
    rcases List.mem_append.mp found with here | later
    · exact steps.borrowed_accesses rights e here
    · exact ih e later

inductive LinkedSchedule (base : Val) (a : Authority) {scope : BorrowScope} (env : Environment scope) :
    Nat → Cpu → List Event → Cpu → Prop where
  | done (tick : Nat) (s : Cpu) : LinkedSchedule base a env tick s [] s
  | wrapper {tick : Nat} {s t out : Cpu} {segment rest : List Event}
      (steps : WrapperSchedule base a env tick s segment t)
      (tail : LinkedSchedule base a env (tick + segment.length) t rest out) :
      LinkedSchedule base a env tick s (segment ++ rest) out
  | product {tick : Nat} {s t out : Cpu} {segment rest : List Event}
      (steps : Crypto.BlsFpMul.X86_64.ScheduledExecution (calleeBase base) a env tick s segment t)
      (tail : LinkedSchedule base a env (tick + segment.length) t rest out) :
      LinkedSchedule base a env tick s (segment ++ rest) out

theorem Native.scheduled {base : Val} {a : Authority} {s t : Cpu} {events : List Event}
    (run : Native base a s events t) {scope : BorrowScope} (env : Environment scope)
    (rights : ScopedAuthority scope a)
    (wrapperCode : ∀ j < byteLength x86Instructions, scope.protected (base + BitVec.ofNat 64 j))
    (childCode : ∀ j < byteLength Crypto.BlsFpMul.x86Instructions,
      scope.protected (calleeBase base + BitVec.ofNat 64 j))
    (tick : Nat) (m : Mem) (same : KeepsBorrowed scope s.mem.read m.read) :
    ∃ out, LinkedSchedule base a env tick {s with mem := m} events {t with mem := out} ∧
      KeepsBorrowed scope t.mem.read out.read := by
  induction run generalizing tick m with
  | done => exact ⟨m, .done _ _, same⟩
  | @wrapper s t out segment rest steps tail ih =>
    obtain ⟨middle, walked, held⟩ := steps.scheduled env rights wrapperCode tick m same
    obtain ⟨last, finishing, final⟩ := ih (tick + segment.length) middle held
    exact ⟨last, .wrapper walked finishing, final⟩
  | @product s t out segment rest steps tail ih =>
    obtain ⟨middle, walked, held⟩ := steps.scheduled env rights childCode tick m same
    obtain ⟨last, finishing, final⟩ := ih (tick + segment.length) middle held
    exact ⟨last, .product walked finishing, final⟩

theorem call_replay {base : Val} {a : Authority} {s : Cpu} (site : Site)
    (pc : s.rip = callAddress base site) (active : s.ms = none) (target : canonical (calleeBase base) = true)
    (code : loaded x86Instructions base s)
    (grants : PermittedAccesses a s (call site) [⟨true, innerStack s, 8⟩]) :
    WrapperReplay base a s [callEvents site s] (entryState base site s) := by
  have access : accesses s (call site) = some [⟨true, innerStack s, 8⟩] := rfl
  have run : WrapperReplay base a s [callEvents site s] (X86.step (call site) s) :=
    .step active (fetch_call site pc code) (.ordinary (call_form site)) access grants (.nil _)
  simpa only [call_effect site pc active target] using run

end Crypto.BlsFpPow.X86_64
